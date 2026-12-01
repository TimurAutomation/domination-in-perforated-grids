# /// script
# requires-python = ">=3.11"
# dependencies = []
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Generate indexed local Lean certificates for fixed-width ordinary or independent strips"
# side_effects = "own-state"
# expires = ""
# ///
"""Use the accepted bucket generator's literal recurrence. Grouping is
untrusted: Lean proves the grouped input a permutation of the actual table,
verifies every group mask, checks every output chunk, and proves all-future
stabilization. No native_decide, no imported computed equality axiom."""
import argparse
from pathlib import Path
from collections import defaultdict
from StripBucketGenerate import options,literal,opt_literal,score

def compact(groups,row,nex,norm,o,ind):
    c,weight=o;d={}
    for u,gs in sorted(groups.items()):
        if u&c!=u:continue
        for (p,_),(v,n) in gs:
            if ind and p&c:continue
            new=row&~(p|c|(c<<1)|(c>>1))
            if new&nex!=new:continue
            cost=v+weight-norm
            if new not in d or cost<d[new][0]:d[new]=(cost,n)
            elif cost==d[new][0]:d[new]=(cost,d[new][1]+n)
    return [((c,u),value) for u,value in d.items()]
def write(path,text):
    if not path.exists() or path.read_text(encoding='utf8')!=text:
        path.write_text(text,encoding='utf8')
def generate(base,group,w=3,ind=False,hmax=10):
    label=f"StripIndexed{w}{'I' if ind else 'O'}";ns=f"M11{label}"
    W=3*w;f=(1<<W)-1;m=sum(1<<x for x in range(W) if x%3!=1);b=str(ind).lower()
    header=f"namespace {ns}\nopen M11StripTable M11StripEnum M11StripTrie M11StripBuckets M11StripPrecompute M11StripIndexed M11StripResults M11Geometry\nset_option maxRecDepth 32768\nset_option maxHeartbeats 18000000\n"
    t=[((0,0),(0,1))]
    def data(i,t):
        write(base/f"{label}Data{i}.lean","import StripIndexed\n"+header+f"def s{i} : Plain := "+literal(t)+f"\nend {ns}\n")
    data(0,t)
    imports=[]
    for i in range(3*hmax):
        row,nex,norm=((f,m,0),(m,f,0),(f,f,2*w))[i%3]
        groups=defaultdict(list)
        for a in t:groups[a[0][1]].append(a)
        group_source="["+",".join(f"({u},{literal(g)})" for u,g in sorted(groups.items()))+"]"
        os=options(W,row,ind)
        chunks=[os[j:j+group] for j in range(0,len(os),group)]
        outs=[[a for o in ch for a in compact(groups,row,nex,norm,o,ind)] for ch in chunks]
        nxt=[a for out in outs for a in out]
        data(i+1,nxt)
        lines=[f"import {label}Data{i}\nimport {label}Data{i+1}\n",header,
               f"def gs{i} : Groups := {group_source}",
               f"theorem groupsGood{i} : good gs{i}=true := by decide +kernel",
               f"theorem groupsPerm{i} : pack {W} (flattenGroups gs{i})=pack {W} s{i} := by decide +kernel"]
        for j,(ch,out) in enumerate(zip(chunks,outs)):
            lines.extend([f"def opts{i}_{j} : List (Nat × Nat) := {opt_literal(ch)}",
                          f"def out{i}_{j} : Plain := {literal(out)}",
                          f"theorem part{i}_{j} : opts{i}_{j}.flatMap (compactBucket {row} {nex} {b} {norm} gs{i}) = out{i}_{j} := by decide +kernel"])
        allopts=" ++ ".join(f"opts{i}_{j}" for j in range(len(chunks)))
        allout=" ++ ".join(f"out{i}_{j}" for j in range(len(chunks)))
        lines.extend([f"theorem opt{i} : opts {W} {row} {b} = {allopts} := by decide +kernel",
                      f"theorem out_eq{i} : {allout}=s{i+1} := by decide +kernel",
                      f"theorem local{i} : compactStep {W} {row} {nex} {b} {norm} gs{i}=s{i+1} := by\n  unfold compactStep\n  rw [opt{i}]\n  simp only [List.flatMap_append, "+", ".join(f"part{i}_{j}" for j in range(len(chunks)))+"]\n  exact out_eq"+str(i),
                      f"theorem step{i} (q:M11StripRows.Key) : get (step {W} {row} {nex} {b} {norm} s{i}) q=get s{i+1} q := by\n  have h:=compact_exact_pack {W} {row} {nex} {b} {norm} gs{i} s{i} groupsGood{i} groupsPerm{i} q\n  rw [local{i}] at h\n  exact h.symm",
                      f"#print axioms step{i}\nend {ns}"])
        write(base/f"{label}Step{i}.lean","\n".join(lines)+"\n")
        imports.append(f"import {label}Step{i}")
        valid_pairs=sum(sum(sum(1 for (p,_),_ in g if not ind or not p&c) for u,g in groups.items() if u&c==u) for c,_ in os)
        print(f"row {i}: {len(t)} predecessors, {len(groups)} pending groups, {valid_pairs}/{len(t)*len(os)} eligible pairs",flush=True)
        t=nxt
        if i%3==2:print(label,(i+1)//3,len(t),score(t),flush=True)
    lines=imports+[header,f"theorem run0 (q:M11StripRows.Key) : get (run {w} {b} 0) q=get s0 q := rfl"]
    for h in range(1,hmax+1):
        i=3*h-3
        lines.append(f"theorem run{h} : ∀ q:M11StripRows.Key,get (run {w} {b} {h}) q=get s{3*h} q := by\n  rw [run]\n  change ∀ q:M11StripRows.Key,get (step {W} {f} {f} {b} {2*w} (step {W} {m} {f} {b} 0 (step {W} {f} {m} {b} 0 (run {w} {b} {h-1})))) q=get s{3*h} q\n  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run{h-1} step{i}) step{i+1}) step{i+2}")
    fixed=hmax-1;c,n=score(t)
    assert c==2
    lines.extend([f"theorem same : pack {W} s{3*fixed}=pack {W} s{3*hmax} := by decide +kernel",
                  f"theorem fixed (q:M11StripRows.Key) : get (run {w} {b} {fixed}) q=get (run {w} {b} {hmax}) q := by\n  rw [run{fixed} q,run{hmax} q]\n  exact pack_eq_get {W} _ _ same q",
                  f"theorem value : observe (run {w} {b} {fixed})=some (2,{n}) := (observe_get_eq _ _ run{fixed}).trans (by decide +kernel)",
                  f"theorem all (h:Nat) (hh:{fixed}≤h) : observe (run {w} {b} h)=some (2,{n}) := future_get {w} {b} {fixed} fixed _ value h hh"])
    bound=fixed;cert="all"
    if (w,ind,hmax)==(4,True,9):
        assert n==4608
        lines.extend(["theorem seven : observe (run 4 true 7)=some (2,4608) := (observe_get_eq _ _ run7).trans (by decide +kernel)",
                      "theorem all7 (h:Nat) (hh:7≤h) : observe (run 4 true h)=some (2,4608) := by\n  by_cases e:h=7\n  · subst h; exact seven\n  · exact all h (by omega)"])
        bound=7;cert="all7"
    lines.extend([f"theorem original (H : Finset Cell) (h : Nat) (hh: {bound}≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<{w} ∧ 0≤y ∧ y<(h:Int)) : exactResult H {b} ({2*w}*h+2) {n} := by\n  simpa using transfer H {w} h {b} (by omega) full {n} ({cert} h hh)",
                  f"theorem wrong : observe (run {w} {b} {fixed}) ≠ some (2,{n+1}) := by rw [value]; decide",
                  "#print axioms original\n#print axioms wrong\nend "+ns])
    write(base/f"{label}.lean","\n".join(lines)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--group",type=int,default=8);p.add_argument("--out",type=Path,required=True);p.add_argument("--width",type=int,default=3);p.add_argument("--mode",choices=["I","O"],default="O");p.add_argument("--height",type=int,default=10);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);generate(a.out,a.group,a.width,a.mode=="I",a.height)
