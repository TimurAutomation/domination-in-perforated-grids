# /// script
# requires-python = ">=3.11"
# dependencies = []
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Generate literal per-row certificates for the verified Lean bucket evaluator"
# side_effects = "own-state"
# expires = ""
# ///
"""Generate certificates, not proof oracles. Lean checks each transition
against the proved groupedStep semantics; the generator is untrusted.
Every intermediate table is literal and grouped by selected mask.
"""
from pathlib import Path
import argparse
def rev(n,W):return int(f"{n:0{W}b}"[::-1],2)
def options(W,row,ind):
    return [(c,c.bit_count()) for c in range(1<<W) if c&row==c and (not ind or not c&(c<<1))]
def bucket(W,row,nex,ind,norm,t,o):
    c,weight=o;d={}
    for (p,u),(v,n) in t:
        if u&c!=u or (ind and p&c):continue
        new=row&~(p|c|(c<<1)|(c>>1))
        if new&nex!=new:continue
        cost=v+weight-norm
        if new not in d or cost<d[new][0]:d[new]=(cost,n)
        elif cost==d[new][0]:d[new]=(cost,d[new][1]+n)
    return [((c,u),d[u]) for u in sorted(d,key=lambda n:rev(n,W))]
def literal(t):
    return "["+",".join(f"(({p},{u}),({v},{n}))" for (p,u),(v,n) in t)+"]"
def opt_literal(t):return "["+",".join(f"({c},{n})" for c,n in t)+"]"
def score(t):
    c=min(v for (p,u),(v,n) in t if u==0)
    return c,sum(n for (p,u),(v,n) in t if u==0 and v==c)
def generate(base,w,ind,heights,group):
    label=f"StripCert{w}{'I' if ind else 'O'}"; ns=f"M11{label}"
    W=3*w; f=(1<<W)-1;m=sum(1<<x for x in range(W) if x%3!=1)
    t=[((0,0),(0,1))]
    header=f"namespace {ns}\nopen M11StripBuckets M11StripPrecompute M11StripEnum M11StripResults M11Geometry\nset_option maxRecDepth 32768\nset_option maxHeartbeats 12000000\n"
    data=["import StripBuckets\n",header,"def s0 : Plain := "+literal(t)]
    proofs=[]
    for i in range(3*heights):
        row,nex,norm=((f,m,0),(m,f,0),(f,f,2*w))[i%3]
        os=options(W,row,ind); b=str(ind).lower()
        chunks=[os[j:j+group] for j in range(0,len(os),group)]
        outs=[[a for o in ch for a in bucket(W,row,nex,ind,norm,t,o)] for ch in chunks]
        nxt=[a for out in outs for a in out]
        data.append(f"def s{i+1} : Plain := "+literal(nxt))
        lines=[f"import {label}Data\n",header]
        for j,(ch,out) in enumerate(zip(chunks,outs)):
            lines.append(f"def opts{i}_{j} : List (Nat × Nat) := "+opt_literal(ch))
            lines.append(f"def out{i}_{j} : Plain := "+literal(out))
            lines.append(f"theorem part{i}_{j} : opts{i}_{j}.flatMap (bucket {W} {row} {nex} {b} {norm} s{i}) = out{i}_{j} := by decide +kernel")
        allopts=" ++ ".join(f"opts{i}_{j}" for j in range(len(chunks)))
        allout=" ++ ".join(f"out{i}_{j}" for j in range(len(chunks)))
        lines.append(f"theorem opt{i} : opts {W} {row} {b} = {allopts} := by decide +kernel")
        lines.append(f"theorem out_eq{i} : {allout} = s{i+1} := by decide +kernel")
        lines.append(f"theorem step{i} : groupedStep {W} {row} {nex} {b} {norm} s{i} = s{i+1} := by\n  unfold groupedStep\n  rw [opt{i}]\n  simp only [List.flatMap_append, "+", ".join(f"part{i}_{j}" for j in range(len(chunks)))+"]\n  exact out_eq"+str(i))
        lines.append(f"#print axioms step{i}\nend {ns}")
        (base/f"{label}Step{i}.lean").write_text("\n".join(lines)+"\n",encoding="utf8")
        proofs.append(f"import {label}Step{i}")
        t=nxt
        if i%3==2:print(label,(i+1)//3,len(t),score(t),flush=True)
    data.append(f"end {ns}")
    (base/f"{label}Data.lean").write_text("\n".join(data)+"\n",encoding="utf8")
    lines=proofs+[header,f"theorem run0 : groupedRun {w} {b} 0 = s0 := rfl"]
    for h in range(1,heights+1):
        i=3*h-3
        lines.append(f"theorem run{h} : groupedRun {w} {b} {h} = s{3*h} := by\n  rw [groupedRun, run{h-1}]\n  change groupedStep {W} {f} {f} {b} {2*w} (groupedStep {W} {m} {f} {b} 0 (groupedStep {W} {f} {m} {b} 0 s{i})) = s{3*h}\n  rw [step{i},step{i+1},step{i+2}]")
    h=heights-1;c,n=score(t)
    lines.append(f"theorem fixed : groupedRun {w} {b} {h} = groupedRun {w} {b} {h+1} := by rw [run{h},run{h+1}]; decide +kernel")
    lines.append(f"theorem value : observe (groupedRun {w} {b} {h}) = some ({c},{n}) := by rw [run{h}]; decide +kernel")
    lines.append(f"theorem all (h : Nat) (hh : {heights-1}≤h) : observe (run {w} {b} h)=some ({c},{n}) := groupedFuture {w} {b} {heights-1} fixed _ value h hh")
    if w==3 and ind:
        lines.append("theorem six : observe (run 3 true 6)=some (2,1152) := by rw [←groupedRun_exact,run6]; decide +kernel")
        lines.append("theorem all6 (h : Nat) (hh : 6≤h) : observe (run 3 true h)=some (2,1152) := by\n  by_cases e:h=6\n  · subst h; exact six\n  · exact all h (by omega)")
        bound=6;cert="all6"
    else:bound=heights-1;cert="all"
    lines.append(f"theorem original (H : Finset Cell) (h : Nat) (hh : {bound}≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<{w} ∧ 0≤y ∧ y<(h:Int)) : exactResult H {b} ({2*w}*h+2) {n} := by\n  simpa using transfer H {w} h {b} (by omega) full {n} ({cert} h hh)")
    lines.append(f"theorem wrong : observe (groupedRun {w} {b} {heights-1}) ≠ some ({c},{n+1}) := by rw [value]; decide\n#print axioms original\n#print axioms wrong\nend {ns}")
    (base/f"{label}.lean").write_text("\n".join(lines)+"\n",encoding="utf8")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--width",type=int,required=True);p.add_argument("--mode",choices=["I","O"],required=True);p.add_argument("--height",type=int,required=True);p.add_argument("--group",type=int,default=8);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);generate(a.out,a.width,a.mode=="I",a.height,a.group)
