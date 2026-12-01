# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat"]
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Proof-producing small port budget CNF and independent pure-Python DRUP verifier"
# side_effects = "none"
# expires = ""
# ///
"""Proof generation and independent replay for the F 9x9 residual.
The CNF uses an explicit unary threshold counter, not an opaque cardinality
encoder. A dominating original assignment of size <= 2B+d extends by
assigning each auxiliary variable its actual threshold truth value.
"""
from itertools import combinations,product
import base64,hashlib,json,sys,zlib
from collections import defaultdict

OFF=[(a,b) for a,b in product(range(3),repeat=2) if (a,b)!=(1,1)]
def geometry(H):
    V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF)
    S=set(V)
    N={p:{(p[0]+dx,p[1]+dy) for dx,dy in ((0,0),(0,1),(0,-1),(1,0),(-1,0))}&S for p in V}
    P={p for p in V if (p[0]%3==1)!=(p[1]%3==1)}
    assert len(P)==4*len(H) and all(1<=len(N[q]&P)<=2 for q in V)
    return V,N,P

def counter(terms,limit,top):
    """Forward threshold implications: c[i,j] means >=j of first i.
    We prohibit c[i,limit+1]; the true threshold assignment witnesses
    extension whenever the input count is <=limit."""
    out=[]; prev={}
    for i,x in enumerate(terms,1):
        cur={}
        for j in range(1,min(i,limit+1)+1):
            top+=1;cur[j]=top
            if j==1:out.append([-x,cur[j]])
            if j in prev:out.append([-prev[j],cur[j]])
            if j>1 and j-1 in prev:out.append([-x,-prev[j-1],cur[j]])
        if limit+1 in cur:out.append([-cur[limit+1]])
        prev=cur
    return out,top

def formula(H,d,ind=False,relaxed=()):
    V,N,P=geometry(H);idx={p:i+1 for i,p in enumerate(V)}
    R=set(relaxed);assert R<=set(V)
    C=[sorted(idx[q] for q in N[p]) for p in V if p not in R]
    if ind:C.extend([-idx[p],-idx[q]] for p in V for q in sorted(N[p]) if p<q)
    top=len(V);terms=[idx[q] for q in V if len(N[q]&P)==1]
    for p in sorted(P):
        hits=sorted(idx[q] for q in N[p])
        for k in range(1 if p in R else 2,len(hits)+1):
            top+=1;terms.append(top)
            C.extend([-q for q in s]+[top] for s in combinations(hits,k))
    # Relaxed ports need zero rather than one cover incidence. Thus
    # 2|D| = 4|H|-|P intersect R| + defect + surplus.
    tail,top=counter(terms,2*d+len(P&R),top)
    return V,N,P,C+tail,top

def dimacs(C,n):
    return ("p cnf %d %d\n"%(n,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode("ascii")

class Rup:
    """Independent watched-literal unit propagation. No SAT library.
    Deletions are ignored, which only strengthens the premise of each RUP
    implication. A proof containing any non-RUP addition is rejected."""
    def __init__(self,C,n):
        self.n=n;self.C=[];self.watch=defaultdict(list);self.units=[];self.empty=False
        for c in C:self.add(c)
    def add(self,c):
        c=list(dict.fromkeys(c))
        if not c:self.empty=True;return
        assert all(0<abs(x)<=self.n for x in c)
        if any(-x in c for x in c):return
        if len(c)==1:self.units.append(c[0]);return
        i=len(self.C);self.C.append(c);self.watch[c[0]].append(i);self.watch[c[1]].append(i)
    def contradiction(self,assumptions):
        if self.empty:return True
        val=[0]*(self.n+1);trail=[]
        def get(x):return val[abs(x)] if x>0 else -val[abs(x)]
        def put(x):
            v=get(x)
            if v==-1:return False
            if not v:val[abs(x)]=1 if x>0 else -1;trail.append(x)
            return True
        for x in self.units:
            if not put(x):return True
        for x in assumptions:
            if not put(x):return True
        pos=0
        while pos<len(trail):
            false=-trail[pos];pos+=1
            w=self.watch[false];i=0
            while i<len(w):
                c=self.C[w[i]]
                if c[0]==false:c[0],c[1]=c[1],c[0]
                assert c[1]==false
                other=c[0]
                if get(other)==1:i+=1;continue
                k=next((k for k in range(2,len(c)) if get(c[k])!=-1),None)
                if k is not None:
                    c[1],c[k]=c[k],c[1]
                    self.watch[c[1]].append(w[i]);w[i]=w[-1];w.pop()
                    continue
                if not put(other):return True
                i+=1
        return False
    def verify(self,proof):
        count=0;ended=False
        for line in proof.splitlines():
            f=line.split()
            if not f or f[0] in ("c","d"):continue
            if f[-1]!="0":raise ValueError("bad proof terminator")
            c=[int(x) for x in f[:-1]]
            if not all(0<abs(x)<=self.n for x in c):raise ValueError("proof variable out of range")
            if not self.contradiction([-x for x in c]):raise ValueError("non-RUP addition %d"%count)
            self.add(c);count+=1
            if not c:ended=True;break
        if not ended:raise ValueError("no derived empty clause")
        return count

def control():
    # A false unit addition to satisfiable CNF must fail.
    try:Rup([[1]],2).verify("2 0\n0\n")
    except ValueError:pass
    else:raise AssertionError("false proof accepted")
    assert Rup([[1],[-1]],1).verify("0\n")==1
    # All original C8 assignments agree, including changed cap and modes.
    from pysat.solvers import Glucose4
    for d in (0,1,2):
        for ind in (False,True):
            V,N,P,C,n=formula({(0,0)},d,ind)
            with Glucose4(bootstrap_with=C) as s:
                for mask in range(256):
                    D={p for i,p in enumerate(V) if mask>>i&1}
                    good=all(N[p]&D for p in V) and len(D)<=2+d and (not ind or all(N[p]&D=={p} for p in D))
                    assert s.solve(assumptions=[i+1 if p in D else -i-1 for i,p in enumerate(V)])==good
    print("RUP_CONTROL_PASS 1536 assignments; false addition rejected",flush=True)

def leaf():
    return set(product(range(9),repeat=2))-{(6,1),(5,2),(7,2)}

def solve_and_verify():
    from pysat.solvers import Glucose4
    control()
    V,N,P,C,n=formula(leaf(),2,False)
    raw=dimacs(C,n)
    print("FORMULA_SHA256",hashlib.sha256(raw).hexdigest(),n,len(C),flush=True)
    # Ordinary UNSAT implies independent UNSAT; no duplicate proof required.
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(120000)
        ans=s.solve_limited()
        print("PROOF_SOLVER",ans,json.dumps(s.accum_stats()),flush=True)
        if ans is not False:raise RuntimeError("No UNSAT proof")
        proof="\n".join(s.get_proof())+"\n"
    print("PROOF_SHA256",hashlib.sha256(proof.encode()).hexdigest(),flush=True)
    print("PROOF_ZLIB_BASE64",base64.b64encode(zlib.compress(proof.encode(),9)).decode(),flush=True)
    count=Rup(C,n).verify(proof)
    print("INDEPENDENT_RUP_PASS",count,flush=True)
    # Reject truncated proof without final empty clause.
    lines=proof.splitlines()
    truncated="\n".join(x for x in lines if x.strip()!="0")+"\n"
    try:Rup(C,n).verify(truncated)
    except ValueError:print("TRUNCATED_PROOF_REJECTED",flush=True)
    else:raise AssertionError("truncated proof accepted")

def replay(path):
    lines=open(path,encoding="utf8").read().splitlines()
    v,N,P,C,n=formula(leaf(),2,False)
    expected=next(x.split()[1] for x in lines if x.startswith("FORMULA_SHA256 "))
    assert hashlib.sha256(dimacs(C,n)).hexdigest()==expected
    packed=next(x.split()[1] for x in lines if x.startswith("PROOF_ZLIB_BASE64 "))
    proof=zlib.decompress(base64.b64decode(packed)).decode()
    ph=next(x.split()[1] for x in lines if x.startswith("PROOF_SHA256 "))
    assert hashlib.sha256(proof.encode()).hexdigest()==ph
    print("REPLAY_RUP_PASS",Rup(C,n).verify(proof),flush=True)

def residual_census(w,h):
    """Close actual connected framed residuals, not surrogate misses.
    Quotient only by explicit rectangle automorphisms. Each UNSAT is RUP
    checked and every SAT upper is checked on original vertices."""
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from check import packed_component_bounds,coarse_components,diagonal_witness
    from pysat.solvers import Glucose4
    G=set(product(range(w),range(h)))
    F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
    I=sorted(G-F)
    def orbit(H):
        variants=[]
        for swap in range(2 if w==h else 1):
            for rx,ry in product((False,True),repeat=2):
                Q={(y,x) if swap else (x,y) for x,y in H}
                variants.append(tuple(sorted((w-1-x if rx else x,h-1-y if ry else y) for x,y in Q)))
        return set(variants)
    # Previously certified exact witnesses; exclude their whole symmetry orbits.
    old_holes={ (4,5):[[(1,2),(2,1),(2,2),(2,3)],[(1,1),(1,2),(1,3),(2,2)]],
                (5,5):[[(1,3),(2,1),(2,2),(2,3),(3,2)]] }
    known={min(orbit(G-set(holes))) for holes in old_holes.get((w,h),[])}
    todo={}; already=0; total=0
    for bits in range(1<<len(I)):
        H=F|{p for j,p in enumerate(I) if bits>>j&1}
        if len(coarse_components(H))!=1:continue
        images=orbit(H);k=min(images)
        # For the 5x5 census classify canonical masks once. Every image
        # has exactly the same original domination numbers; no inference
        # that the greedy packing algorithm itself is symmetry invariant.
        if w==5 and tuple(sorted(H))!=k:continue
        lo,hi,_=packed_component_bounds(H,w,h)
        if lo==hi:continue
        multiplicity=len(images) if w==5 else 1
        total+=multiplicity
        if k in known:already+=multiplicity;continue
        if k not in todo:todo[k]=(lo,hi,0)
        a,b,n=todo[k];assert (a,b)==(lo,hi)
        todo[k]=(a,b,n+multiplicity)
    assert sum(n for _,_,n in todo.values())+already==total
    print("RESIDUAL_SCOPE",json.dumps(dict(w=w,h=h,total=total,previous_exact=already,orbits=len(todo),policy="canonical" if w==5 else "all")),flush=True)
    closed=gap=unknown=0
    def decide_case(H,cap,ind):
        V,N,P,C,n=formula(H,cap-2*len(H),ind)
        with Glucose4(bootstrap_with=C,with_proof=True) as s:
            s.conf_budget(30000); ans=s.solve_limited()
            if ans is None:return None,None
            if ans:
                pos=set(s.get_model()); D={p for j,p in enumerate(V,1) if j in pos}
                assert len(D)<=cap and all(N[p]&D for p in V)
                if ind:assert all(N[p]&D=={p} for p in D)
                return True,sorted(D)
            proof="\n".join(s.get_proof())+"\n"
        count=Rup(C,n).verify(proof)
        return False,dict(cnf=hashlib.sha256(dimacs(C,n)).hexdigest(),steps=count,proof=base64.b64encode(zlib.compress(proof.encode(),9)).decode())
    for k,(lo,hi,multiplicity) in sorted(todo.items()):
        H=set(k); result=dict(holes=sorted(G-H),lower=lo,upper=hi,orbit_count=multiplicity,checks=[])
        exact=[]
        for ind in (True,False):
            if not ind and exact and exact[0]==lo:
                exact.append(lo);break
            lower=lo;upper=hi; D=min((diagonal_witness(H,f) for f in (False,True)),key=len)
            assert len(D)>=upper
            # A packed upper may beat the explicit diagonal. In that case verify
            # it by SAT rather than silently treating a bound as a witness.
            if len(D)!=upper:
                ans,cert=decide_case(H,upper,ind)
                result["checks"].append(dict(ind=ind,cap=upper,ans=ans,certificate=cert))
                if ans is not True:break
                D=set(map(tuple,cert));upper=len(D)
            while lower<upper:
                ans,cert=decide_case(H,lower,ind)
                result["checks"].append(dict(ind=ind,cap=lower,ans=ans,certificate=cert))
                if ans is None:break
                if ans:
                    D=set(map(tuple,cert));upper=len(D);assert upper==lower
                else:lower+=1
            if lower!=upper:break
            V,N,P=geometry(H)
            assert len(D)==lower and D<=set(V) and all(N[p]&D for p in V)
            if ind:assert all(N[p]&D=={p} for p in D)
            result["checks"].append(dict(ind=ind,cap=lower,ans=True,certificate=sorted(D)))
            exact.append(lower)
        if len(exact)==2:
            assert exact[1]<=exact[0];closed+=multiplicity
            if exact[1]<exact[0]:gap+=multiplicity
            result["i"],result["gamma"]=exact
        else:unknown+=multiplicity
        print("RESIDUAL_CASE",json.dumps(result,separators=(",",":")),flush=True)
    assert closed+unknown+already==total
    print("RESIDUAL_CENSUS",json.dumps(dict(w=w,h=h,total=total,previous_exact=already,new_exact=closed,gap=gap,unknown=unknown)),flush=True)

def replay_residual(path):
    """No solver dependency: independently replay all exact cases and orbits."""
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from check import packed_component_bounds,coarse_components
    lines=Path(path).read_text(encoding="utf8").splitlines()
    scope=json.loads(next(x.split(" ",1)[1] for x in lines if x.startswith("RESIDUAL_SCOPE ")))
    summary=json.loads(next(x.split(" ",1)[1] for x in lines if x.startswith("RESIDUAL_CENSUS ")))
    w,h=scope["w"],scope["h"];G=set(product(range(w),range(h)))
    F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
    I=sorted(G-F)
    def images(H):
        return {frozenset((w-1-x if rx else x,h-1-y if ry else y)
             for x,y in ({(b,a) for a,b in H} if swap else H))
             for swap in range(2 if w==h else 1)
             for rx,ry in product((False,True),repeat=2)}
    old_holes={ (4,5):[[(1,2),(2,1),(2,2),(2,3)],[(1,1),(1,2),(1,3),(2,2)]],
                (5,5):[[(1,3),(2,1),(2,2),(2,3),(3,2)]] }
    previously=set().union(*(images(G-set(holes)) for holes in old_holes.get((w,h),[])))
    target=set()
    for bits in range(1<<len(I)):
        H=F|{p for j,p in enumerate(I) if bits>>j&1}
        if len(coarse_components(H))==1:
            orb=images(H)
            canonical=scope.get("policy")=="canonical"
            if canonical and tuple(sorted(H))!=min(tuple(sorted(Q)) for Q in orb):continue
            lo,hi,_=packed_component_bounds(H,w,h)
            if lo<hi:
                if canonical:target.update(orb)
                else:target.add(frozenset(H))
    seen=set();closed=gap=unknown=steps=0;negative=False
    for line in lines:
        if not line.startswith("RESIDUAL_CASE "):continue
        r=json.loads(line.split(" ",1)[1]);H=G-set(map(tuple,r["holes"]));orb=images(H)
        assert orb<=target and not orb&(seen|previously) and len(orb)==r["orbit_count"]
        seen|=orb
        lo,hi,_=packed_component_bounds(H,w,h)
        assert (lo,hi)==(r["lower"],r["upper"])
        bounds={False:[lo,hi],True:[lo,hi]}
        V={(3*x+a,3*y+b) for x,y in H for a,b in OFF}
        for c in r["checks"]:
            ind,cap,ans,cert=c["ind"],c["cap"],c["ans"],c["certificate"]
            if ans is None:continue
            if ans:
                D=set(map(tuple,cert));assert len(D)==len(cert) and len(D)<=cap and D<=V
                assert all(any(abs(x-a)+abs(y-b)<=1 for a,b in D) for x,y in V)
                if ind:
                    assert all(abs(x-a)+abs(y-b)>1 for (x,y),(a,b) in combinations(D,2))
                    bounds[False][1]=min(bounds[False][1],len(D))
                bounds[ind][1]=min(bounds[ind][1],len(D))
            else:
                _,_,_,C,n=formula(H,cap-2*len(H),ind)
                assert hashlib.sha256(dimacs(C,n)).hexdigest()==cert["cnf"]
                proof=zlib.decompress(base64.b64decode(cert["proof"])).decode()
                k=Rup(C,n).verify(proof);assert k==cert["steps"];steps+=k
                if not negative:
                    try:Rup(C,n).verify("\n".join(x for x in proof.splitlines() if x.strip()!="0"))
                    except ValueError:negative=True
                    else:raise AssertionError("truncated proof accepted")
                bounds[ind][0]=max(bounds[ind][0],cap+1)
                if not ind:bounds[True][0]=max(bounds[True][0],cap+1)
        if "gamma" in r:
            assert bounds[False]==[r["gamma"]]*2 and bounds[True]==[r["i"]]*2
            closed+=len(orb);gap+=len(orb)*(r["gamma"]<r["i"])
        else:unknown+=len(orb)
    old=len(target&previously)
    assert seen==target-previously
    assert (closed,gap,unknown,old,len(target))==(summary["new_exact"],summary["gap"],summary["unknown"],summary["previous_exact"],summary["total"])
    assert negative or steps==0
    print("RESIDUAL_SOLVER_FREE_PASS",json.dumps(dict(new_exact=closed,previous_exact=old,unknown=unknown,gap=gap,rup_steps=steps,truncated_rejected=negative)),flush=True)

def free_polyominoes(n):
    """All connected n-cell masks modulo translation and D4."""
    def canon(H):
        return min(tuple(sorted((x-min(a for a,b in Q),y-min(b for a,b in Q)) for x,y in Q))
                   for swap in (False,True) for sx,sy in product((-1,1),repeat=2)
                   for Q in [{(sx*(y if swap else x),sy*(x if swap else y)) for x,y in H}])
    level={((0,0),)}
    for size in range(1,n+1):
        yield size,sorted(level)
        if size<n:
            level={canon(set(H)|{(x+a,y+b)}) for H in level for x,y in H
                   for a,b in ((1,0),(-1,0),(0,1),(0,-1)) if (x+a,y+b) not in H}

def equality_attack(maxn,framed=False):
    """Search original gamma < i beyond the framed-mask hypotheses.
    A positive witness and independent-mode RUP refutation at the same
    budget suffice to disprove universal equality. No solver miss is proof."""
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from check import diagonal_witness,packed_component_bounds,coarse_components
    from pysat.solvers import Glucose4
    def ask(H,k,ind,prove=False):
        V,N,P,C,n=formula(H,k-2*len(H),ind)
        with Glucose4(bootstrap_with=C,with_proof=prove) as s:
            s.conf_budget(25000)
            a=s.solve_limited()
            if a is True:
                M=set(s.get_model());D={p for j,p in enumerate(V,1) if j in M}
                assert len(D)<=k and all(N[p]&D for p in V)
                assert not ind or all(N[p]&D=={p} for p in D)
                return a,sorted(D),None
            if a is False and prove:
                proof="\n".join(s.get_proof())+"\n"
                count=Rup(C,n).verify(proof)
                return a,None,dict(cnf=hashlib.sha256(dimacs(C,n)).hexdigest(),steps=count,
                    proof=base64.b64encode(zlib.compress(proof.encode(),9)).decode())
            return a,None,None
    def framed_shapes():
        # Attach the known obstruction to a full outer frame through a single
        # coarse edge. Vary which exposed gadget edge meets the frame.
        base={(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)}
        out=set()
        for w,h in ((7,6),(7,7),(8,7),(8,8)):
            F={(x,y) for x,y in product(range(w),range(h)) if x in (0,w-1) or y in (0,h-1)}
            for swap,sx,sy in product((False,True),(-1,1),(-1,1)):
                Q={(sx*(y if swap else x),sy*(x if swap else y)) for x,y in base}
                Q={(x-min(a for a,b in Q),y-min(b for a,b in Q)) for x,y in Q}
                for a,b in product(range(1,w-1),range(1,h-1)):
                    T={(x+a,y+b) for x,y in Q}
                    if not all(0<x<w-1 and 0<y<h-1 for x,y in T):continue
                    touch=sum((x+dx,y+dy) in F for x,y in T for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)))
                    if touch==1:
                        out.add(tuple(sorted(F|T)))
        # Fixed deterministic, diverse small cases; limit is explicit.
        shapes=sorted(out,key=lambda H:(len(H),H))[:maxn]
        for H in shapes:
            assert len(coarse_components(set(H)))==1
            yield len(H),[H]
    def corridor_shapes():
        # A single-edge attachment can remove the obstruction. Move the
        # gadget away from the boundary and vary the intervening chain.
        # Canonicalize whole masks, not just the gadget, under D4.
        base={(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)}
        def norm(Q):
            a=min(x for x,y in Q);b=min(y for x,y in Q)
            return tuple(sorted((x-a,y-b) for x,y in Q))
        def transforms(Q):
            return {norm({(sx*(y if sw else x),sy*(x if sw else y))
                     for x,y in Q}) for sw,sx,sy in product((False,True),(-1,1),(-1,1))}
        seen=set();levels={}
        for d in range(1,5):
            out=set()
            for T in transforms(base):
                W=max(x for x,y in T)+1;L=max(y for x,y in T)+1
                for _,root in (p for p in T if p[0]==0):
                    w=d+W+3;h=L+4
                    F={(x,y) for x,y in product(range(w),range(h))
                       if x in (0,w-1) or y in (0,h-1)}
                    Q={(x+d+1,y+2) for x,y in T}
                    C={(x,root+2) for x in range(1,d+1)}
                    H=F|C|Q
                    assert len(H)==len(F)+d+8 and len(coarse_components(H))==1
                    # Exactly one interface at either end of the corridor.
                    for S in (F,Q):
                        assert sum((x+a,y+b) in S for x,y in C for a,b in
                           ((1,0),(-1,0),(0,1),(0,-1)))==1
                    can=min(transforms(H))
                    if can not in seen:
                        seen.add(can);out.add(can)
            levels[d]=sorted(out)
        emitted=0
        for d in sorted(levels):
            for H in levels[d]:
                if emitted>=maxn:return
                emitted+=1
                yield len(H),[H]
    total=equal=unknown=0
    cases=corridor_shapes() if framed=='corridor' else framed_shapes() if framed else free_polyominoes(maxn)
    for size,shapes in cases:
        e=u=0
        for pts in shapes:
            H=set(pts);V,N,P=geometry(H)
            D=min((diagonal_witness(H,False),diagonal_witness(H,True)),key=len)
            assert D<=set(V) and all(N[p]&D for p in V) and all(N[p]&D=={p} for p in D)
            lo=2*size+1;hi=len(D);total+=1
            if framed:
                w=1+max(x for x,y in H);h=1+max(y for x,y in H)
                lo,upper,_=packed_component_bounds(H,w,h)
                hi=min(hi,upper)
            # Component lower bound from exposed-run theorem; upper is direct.
            while lo<hi:
                k=(lo+hi)//2
                a,d,_=ask(H,k,True)
                if a is None:break
                if a:hi=len(d)
                else:lo=k+1
            if lo<hi:
                u+=1;continue
            if hi==2*size+1:
                e+=1;continue
            a,d,_=ask(H,hi-1,False)
            if a is None:u+=1;continue
            if a is False:
                e+=1;continue
            b,_,cert=ask(H,hi-1,True,True)
            if b is not False:
                u+=1;continue
            print("EQUALITY_COUNTEREXAMPLE",json.dumps(dict(H=pts,cap=hi-1,D=d,cert=cert),sort_keys=True),flush=True)
            return
        equal+=e;unknown+=u
        print("EQUALITY_LEVEL",json.dumps(dict(size=size,shapes=len(shapes),screened_equal=e,unknown=u)),flush=True)
    print("EQUALITY_SCREEN",json.dumps(dict(total=total,screened_equal=equal,unknown=unknown,gap=0,
          caveat="solver UNSAT screens are not independent certificates")),flush=True)

def replay_equality_gap(path):
    line=next(x for x in open(path,encoding="utf8") if x.startswith("EQUALITY_COUNTEREXAMPLE "))
    r=json.loads(line.split(" ",1)[1]);H=set(map(tuple,r["H"]));D=set(map(tuple,r["D"]));k=r["cap"]
    V,N,P,C,n=formula(H,k-2*len(H),True)
    # Reconstruct original closed neighborhoods independently, not from solver.
    S={(3*x+a,3*y+b) for x,y in H for a,b in product(range(3),repeat=2) if (a,b)!=(1,1)}
    assert D<=S and len(D)<=k and all(any(abs(x-a)+abs(y-b)<=1 for a,b in D) for x,y in S)
    cert=r["cert"];assert hashlib.sha256(dimacs(C,n)).hexdigest()==cert["cnf"]
    proof=zlib.decompress(base64.b64decode(cert["proof"])).decode()
    assert Rup(C,n).verify(proof)==cert["steps"]
    try:Rup(C,n).verify("\n".join(x for x in proof.splitlines() if x.strip()!="0"))
    except ValueError:pass
    else:raise AssertionError("truncated proof accepted")
    print("EQUALITY_GAP_REPLAY_PASS",len(H),len(D),k,cert["steps"],flush=True)

def exact_gap_counts(path):
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from check import row_frontier_count
    r=json.loads(next(x.split(" ",1)[1] for x in open(path,encoding="utf8") if x.startswith("EQUALITY_COUNTEREXAMPLE ")))
    H=set(map(tuple,r["H"]));H={(y,x) for x,y in H}
    rows=[0]*(3*(1+max(y for x,y in H)))
    for x,y in H:
        for a,b in OFF:rows[3*y+b]|=1<<(3*x+a)
    results=[row_frontier_count(rows,ind) for ind in (False,True)]
    assert results[0][0]<=r["cap"]<results[1][0]
    print("GAP_EXACT_COUNTS",json.dumps(dict(rows=rows,ordinary=results[0],independent=results[1])),flush=True)

def exact_gap_census(maxn):
    """Exact finite minimality of strict gap, independent of SAT statuses.
    Enumerate all free connected polyominoes by growing one adjacent cell.
    D4 and translation preserve original Manhattan graph and both objectives.
    """
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from check import row_frontier_count,coarse_components
    def eval_mask(H):
        H=set(H);x0=min(x for x,y in H);y0=min(y for x,y in H)
        H={(x-x0,y-y0) for x,y in H}
        if max(x for x,y in H)>max(y for x,y in H):
            H={(y,x) for x,y in H}
        rows=[0]*(3*(1+max(y for x,y in H)))
        for x,y in H:
            for a,b in OFF:rows[3*y+b]|=1<<(3*x+a)
        assert sum(r.bit_count() for r in rows)==8*len(H)
        return tuple(row_frontier_count(rows,ind)[:2] for ind in (False,True))
    # Established free-polyomino census counts through 8; generator is exhaustive
    # because a spanning-tree leaf can be deleted from each connected mask.
    expected=(1,1,2,5,12,35,108,369)
    total=0;gaps=[]
    for size,shapes in free_polyominoes(maxn):
        if size<=len(expected):assert len(shapes)==expected[size-1]
        here=[]
        for H in shapes:
            assert len(coarse_components(set(H)))==1
            g,i=eval_mask(H)
            assert g[0]<=i[0]
            if g[0]<i[0]:
                r=dict(H=H,ordinary=g,independent=i)
                here.append(r);gaps.append(r)
        total+=len(shapes)
        print("EXACT_GAP_LEVEL",json.dumps(dict(size=size,shapes=len(shapes),gaps=here)),flush=True)
    # Verify original known counterexample in every symmetry, and explicit
    # additive count product for two separated copies of the same gadget.
    H={(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)}
    for swap,sx,sy in product((False,True),(-1,1),(-1,1)):
        Q={(sx*(y if swap else x),sy*(x if swap else y)) for x,y in H}
        assert eval_mask(Q)==((19,147),(20,3834))
    # Stack along the long axis to avoid increasing transfer width.
    J=H|{(x+5,y) for x,y in H}
    assert len(coarse_components(J))==2
    assert eval_mask(J)==((38,147**2),(40,3834**2))
    print("EXACT_GAP_CENSUS",json.dumps(dict(total=total,gaps=len(gaps),
          first_size=min((len(r["H"]) for r in gaps),default=None),
          symmetry_controls=8,component_product=True)),flush=True)

def gap_brackets(path):
    """Certify both exact optima of a discovered gap by adding a checked
    ordinary lower refutation and explicit independent upper witness."""
    from pysat.solvers import Glucose4
    r=json.loads(next(x.split(" ",1)[1] for x in open(path,encoding="utf8") if x.startswith("EQUALITY_COUNTEREXAMPLE ")))
    H=set(map(tuple,r["H"]));k=r["cap"]
    V,N,P,C,n=formula(H,k-1-2*len(H),False)
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(180000);ans=s.solve_limited()
        if ans is not False:
            print("ORDINARY_LOWER_UNRESOLVED",ans,flush=True);return
        proof="\n".join(s.get_proof())+"\n"
    cert=dict(cnf=hashlib.sha256(dimacs(C,n)).hexdigest(),
              steps=Rup(C,n).verify(proof),proof=base64.b64encode(zlib.compress(proof.encode(),9)).decode())
    print("GAP_ORDINARY_LOWER",json.dumps(dict(H=r["H"],cap=k-1,cert=cert)),flush=True)
    V,N,P,C,n=formula(H,k+1-2*len(H),True)
    with Glucose4(bootstrap_with=C) as s:
        s.conf_budget(180000);ans=s.solve_limited()
        if ans is not True:
            print("INDEPENDENT_UPPER_UNRESOLVED",ans,flush=True);return
        M=set(s.get_model());D={p for j,p in enumerate(V,1) if j in M}
    assert len(D)==k+1 and all(N[p]&D for p in V) and all(N[p]&D=={p} for p in D)
    print("GAP_INDEPENDENT_UPPER",json.dumps(dict(H=r["H"],D=sorted(D),cap=k+1)),flush=True)

def replay_gap_brackets(gap_path,bracket_path):
    """Solver-free, validate the original graph and exact bracket proofs.
    Does not rely on the candidate-generation code or SAT return status."""
    r=json.loads(next(x.split(" ",1)[1] for x in open(gap_path,encoding="utf8") if x.startswith("EQUALITY_COUNTEREXAMPLE ")))
    lines=open(bracket_path,encoding="utf8").readlines()
    lower=json.loads(next(x.split(" ",1)[1] for x in lines if x.startswith("GAP_ORDINARY_LOWER ")))
    upper=json.loads(next(x.split(" ",1)[1] for x in lines if x.startswith("GAP_INDEPENDENT_UPPER ")))
    H=set(map(tuple,r["H"]));k=r["cap"];B=len(H)
    assert H==set(map(tuple,lower["H"]))==set(map(tuple,upper["H"]))
    assert lower["cap"]==k-1 and upper["cap"]==k+1
    V={(3*x+a,3*y+b) for x,y in H for a,b in product(range(3),repeat=2) if (a,b)!=(1,1)}
    assert len(V)==8*B
    w=max(x for x,y in H)+1;h=max(y for x,y in H)+1
    frame={(x,y) for x,y in product(range(w),range(h)) if x in (0,w-1) or y in (0,h-1)}
    seen={min(H)};q=list(seen)
    for x,y in q:
        for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
            p=(x+a,y+b)
            if p in H and p not in seen:seen.add(p);q.append(p)
    for r0,ind,cap in ((r,False,k),(upper,True,k+1)):
        D=set(map(tuple,r0["D"]))
        assert len(D)==cap and D<=V
        assert all(any(abs(x-a)+abs(y-b)<=1 for a,b in D) for x,y in V)
        if ind:
            assert all(abs(x-a)+abs(y-b)>1 for (x,y),(a,b) in combinations(D,2))
    steps=[]
    for r0,ind,cap in ((lower,False,k-1),(r,True,k)):
        _,_,_,C,n=formula(H,cap-2*B,ind)
        c=r0["cert"];assert hashlib.sha256(dimacs(C,n)).hexdigest()==c["cnf"]
        proof=zlib.decompress(base64.b64decode(c["proof"])).decode()
        v=Rup(C,n).verify(proof);assert v==c["steps"];steps.append(v)
        try:Rup(C,n).verify("\n".join(x for x in proof.splitlines() if x.strip()!="0"))
        except ValueError:pass
        else:raise AssertionError("truncated proof accepted")
    print("GAP_BRACKETS_REPLAY_PASS",json.dumps(dict(blocks=B,vertices=len(V),w=w,h=h,
        full_frame=frame<=H,connected=seen==H,gamma=k,i=k+1,ordinary_rup=steps[0],independent_rup=steps[1])),flush=True)

def frame_add(path,out=None,relational=False,relaxed=False):
    """Independent original-vertex min-sum elimination, not port-CNF.
    Emit optional untrusted Lean grouped decision-diagram certificates.
    Every original factor is used exactly once, checked by kernel leaf accounting.
    """
    from pathlib import Path
    from functools import lru_cache
    import collections
    r=json.loads(next(l.split(' ',1)[1] for l in open(path,encoding='utf8') if l.startswith('EQUALITY_COUNTEREXAMPLE ')))
    H=set(map(tuple,r['H']));V,N,P=geometry(H)
    A={v:set() for v in V}
    for S in N.values():
        for u,v in combinations(S,2):A[u].add(v);A[v].add(u)
    order=[];width=[]
    while A:
        v=min(A,key=lambda v:(sum(y not in A[x] for x,y in combinations(A[v],2)),len(A[v]),v))
        Q=A.pop(v);order.append(v);width.append(len(Q))
        for u in Q:A[u].remove(v);A[u].update(Q-{u})
    rank={v:i for i,v in enumerate(order)}
    M=281
    assert len(V)==280
    root=Path(out) if out is not None else None
    if root:root.mkdir(parents=True,exist_ok=True)
    def write(name,s):
        if root:(root/(name+'.lean')).write_text(s,encoding='utf8')
    def coords(S):return '['+','.join(f'({x},{y})' for x,y in S)+']'
    def arr(S):return '['+','.join(map(str,S))+']'
    prefix='open M11Geometry M11General M11DecisionElim\nset_option maxRecDepth 32768\nset_option maxHeartbeats 18000000\nset_option linter.unusedSimpArgs false\n'
    s='import DecisionElimGraph\nnamespace M11FrameADD\n'+prefix
    s+='def coarse : List Cell := '+coords(sorted(H))+'\n'
    s+='def H : Finset Cell := coarse.toFinset\n'
    s+='def vs : List Cell := '+coords(order)+'\n'
    s+='def off : List Cell := '+coords(OFF)+'\n'
    s+='''def original : List Cell := coarse.flatMap (fun b=>off.map (fun o=>refineCell (b,o)))
theorem vertexPerm : vs.Perm original := by decide +kernel
theorem nd : vs.Nodup := by decide +kernel
theorem offEq : off.toFinset=offsets := by decide +kernel
theorem graphEq : vs.toFinset=block H := by
  ext p
  rw [List.mem_toFinset,vertexPerm.mem_iff]
  constructor
  · intro hm
    obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp hm
    obtain ⟨o,ho,he⟩:=List.mem_map.mp h
    exact Finset.mem_image.mpr ⟨(b,o),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hb,by rw [←offEq]; exact List.mem_toFinset.mpr ho⟩,he⟩
  · intro hm
    obtain ⟨⟨b,o⟩,h,he⟩:=Finset.mem_image.mp hm
    obtain ⟨hb,ho⟩:=Finset.mem_product.mp h
    exact List.mem_flatMap.mpr ⟨b,List.mem_toFinset.mp hb,List.mem_map.mpr ⟨o,by rw [←offEq] at ho; exact List.mem_toFinset.mp ho,he⟩⟩
#print axioms graphEq
end M11FrameADD
'''
    if not relaxed:write('FrameADDBase',s)
    if relaxed:assert relational and root is not None and (root/'FrameADDBase.olean').is_file()
    result=[]
    for ind in ((True,) if relaxed else (False,True)):
        tag='R' if relaxed else ('I' if ind else 'O'); ns='M11FrameADD'+tag; mode='true' if ind else 'false'
        nodes=[];intern={}
        def node(t):
            if t not in intern:intern[t]=len(nodes);nodes.append(t)
            return intern[t]
        def leaf(k):return node((-1,k,k))
        def branch(v,l,h):return l if l==h else node((v,l,h))
        reuse_trees={};reuse_rels={};reuse_outputs={}
        if relaxed:
            import re
            old={}
            mods=sorted(root.glob('FrameRelI*.lean'),key=lambda x:int(x.stem[9:]) if x.stem[9:].isdigit() else 99999)
            mods=[x for x in mods if x.stem[9:].isdigit()]
            assert len(mods)==61
            for mod in mods:
                assert mod.with_suffix('.olean').is_file(),mod
                for line in mod.read_text(encoding='utf-8').splitlines():
                    m=re.match(r'^def (tr[0-9]+) : Tree := \.leaf ([0-9]+)$',line)
                    if m:
                        v=leaf(int(m[2]));old[m[1]]=v;reuse_trees[v]='M11FrameADDI.'+m[1];continue
                    m=re.match(r'^def (tr[0-9]+) : Tree := \.node ([0-9]+) (tr[0-9]+) (tr[0-9]+)$',line)
                    if m:
                        v=node((int(m[2]),old[m[3]],old[m[4]]));old[m[1]]=v;reuse_trees[v]='M11FrameADDI.'+m[1];continue
                    m=re.match(r'^theorem (rrel[0-9]+) : Rel (true|false) (tr[0-9]+) (tr[0-9]+) (tr[0-9]+) :=',line)
                    if m:
                        key=('min' if m[2]=='true' else 'plus',old[m[3]],old[m[4]])
                        reuse_rels[key]='M11FrameADDI.'+m[1];reuse_outputs[key]=old[m[5]]
            assert len(reuse_trees)>1000 and len(reuse_rels)>1000
            print('REUSE_INPUT',len(reuse_trees),len(reuse_rels),flush=True)
        zero=leaf(0);inf=leaf(M)
        @lru_cache(None)
        def comb(op,a,b):
            if a>b:return comb(op,b,a)
            v,x,y=nodes[a];w,z,t=nodes[b]
            if v==w==-1:return leaf(min(x,z) if op=='min' else min(M,x+z))
            if v==-1 or w!=-1 and w<v:return branch(w,comb(op,a,z),comb(op,a,t))
            if w==-1 or v<w:return branch(v,comb(op,x,b),comb(op,y,b))
            return branch(v,comb(op,x,z),comb(op,y,t))
        @lru_cache(None)
        def size(n):
            v,l,h=nodes[n]
            return 1 if v<0 else 1+size(l)+size(h)
        def clause(S):
            t=inf
            for v in sorted(S,reverse=True):t=branch(v,t,zero)
            return t
        cs=[];F=[]
        def add_input(t):
            i=len(F);F.append((f'input {i}',t,[i]))
        for i in range(len(V)):add_input(branch(i,zero,leaf(1)))
        for v in V:
            if relaxed and v in FRAME_INTERFACE:continue
            js=sorted(rank[q] for q in N[v]);cs.append(f'.cover {rank[v]} {arr(js)}')
            add_input(clause(js))
        if ind:
            for v in V:
                for q in sorted(N[v]):
                    if v<q:
                        a,b=sorted([rank[v],rank[q]])
                        cs.append(f'.avoid {a} {b}');add_input(branch(a,zero,branch(b,zero,inf)))
        initial=len(F);mx=0;total=0
        bs='import FrameADDBase\nnamespace '+ns+'\n'+prefix+'open M11FrameADD\n'
        chunks=[cs[i:i+10] for i in range(0,len(cs),10)]
        for j,c in enumerate(chunks):
            bs+=f'def cs{j} : List Constraint := ['+','.join(c)+']\n'
            bs+=f'theorem valid{j} : ∀ c∈cs{j},validConstraint vs {mode} c := by decide +kernel\n'
        bs+='def cs : List Constraint := '+' ++ '.join(f'cs{j}' for j in range(len(chunks)))+'\n'
        bs+=f'''theorem joinValid (xs ys : List Constraint)
    (a : ∀ c∈xs,validConstraint vs {mode} c) (b : ∀ c∈ys,validConstraint vs {mode} c) :
    ∀ c∈xs++ys,validConstraint vs {mode} c := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact a c h
  · exact b c h
theorem valid : ∀ c∈cs,validConstraint vs {mode} c := by
  unfold cs
  exact '''
        chain='valid0'
        for j in range(1,len(chunks)):chain=f'(joinValid _ _ {chain} valid{j})'
        bs+=chain+'\n'
        bs+='def input (i : Nat) : Cert (base vs cs) := Cert.input _ i\n#print axioms valid\nend '+ns+'\n'
        if relaxed:
            bs=bs.replace('import FrameADDBase\n','import FrameADDBase\nimport DecisionElimRelaxed\n').replace('open M11FrameADD\n','open M11FrameADD\ndef R : Finset Cell := {(0,3),(0,4),(0,5)}\n').replace('validConstraint vs true','validRelaxed vs true R')
        write('FrameADD'+tag+'Base',bs)
        seen=set();block=[];nmodule=0;prev='FrameADD'+tag+'Base';used=0
        def emit_tree(n):
            if n in reuse_trees:return reuse_trees[n]
            if n in seen:return f'tr{n}'
            v,l,h=nodes[n]
            if v<0:block.append(f'def tr{n} : Tree := .leaf {l}')
            else:
                ln=emit_tree(l);hn=emit_tree(h)
                block.append(f'def tr{n} : Tree := .node {v} {ln} {hn}')
            seen.add(n);return f'tr{n}'
        # Optional relational replay: preserve the prior accepted ordinary
        # prefix and replace expensive tree reduction by local semantic proofs.
        rel_start=0
        rels={}
        if relational and not ind:
            import re
            rel_start=210
            for i in range(21):
                f=root/f"FrameADDO{i}.lean"
                assert f.is_file() and f.with_suffix(".olean").is_file(),f
                seen.update(map(int,re.findall(r"^def tr([0-9]+) :",f.read_text(encoding="utf-8"),re.M)))
            prev="FrameADDO20"
        if relational:
            block.append("def relZero : Cert (base vs cs) := Cert.zero _")
        def emit_rel(op,a,b):
            key=(op,a,b)
            if key in reuse_rels:
                assert comb(op,a,b)==reuse_outputs[key]
                return reuse_rels[key]
            if key in rels:return rels[key]
            u=comb(op,a,b);x,y,z=map(emit_tree,(a,b,u))
            flag="true" if op=="min" else "false"
            v,l,h=nodes[a];w,p,q=nodes[b]
            if v==w==-1:
                term=f"relLeaf {flag} {l} {p}"
            elif v==w:
                lo,hi=comb(op,l,p),comb(op,h,q)
                h1,h2=emit_rel(op,l,p),emit_rel(op,h,q)
                args=" ".join(map(emit_tree,(l,h,p,q)))
                outs=emit_tree(lo)
                if lo!=hi:outs+=" "+emit_tree(hi)
                name="relBothSame" if lo==hi else "relBoth"
                term=f"{name} {flag} {v} {args} {outs} {h1} {h2}"
            else:
                swap=v==-1 or w!=-1 and w<v
                c,d=(b,a) if swap else (a,b)
                k,L,R=nodes[c]
                lo,hi=comb(op,L,d),comb(op,R,d)
                h1,h2=emit_rel(op,L,d),emit_rel(op,R,d)
                args=" ".join(map(emit_tree,(L,R,d)))
                outs=emit_tree(lo)
                if lo!=hi:outs+=" "+emit_tree(hi)
                name="relLeftSame" if lo==hi else "relLeft"
                term=f"{name} {flag} {k} {args} {outs} {h1} {h2}"
                if swap:term=f"relComm {flag} {y} {x} {z} ({term})"
            name=f"rrel{len(rels)}"
            block.append(f"theorem {name} : Rel {flag} {x} {y} {z} := {term}")
            rels[key]=name
            return name
        for v in range(len(V)+1):
            sel=[f for f in F if nodes[f[1]][0]==v] if v<len(V) else F
            F=[f for f in F if nodes[f[1]][0]!=v] if v<len(V) else []
            t=zero
            emitting=relational and v>=rel_start
            cur="relZero"
            for j,(name,f,L) in enumerate(sel):
                u=comb('plus',t,f)
                if emitting:
                    rel=emit_rel("plus",t,f)
                    nn=f"relSum{v}_{j}"
                    block.append(f"def {nn} : Cert (base vs cs) := Cert.plusRel {cur} ({name}) {emit_tree(u)} {rel}")
                    cur=nn
                t=u
            if nodes[t][0]==v:
                _,l,h=nodes[t];u=comb('min',l,h)
                if emitting:
                    rel=emit_rel("min",l,h)
                    block.append(f"def g{v} : Cert (base vs cs) := Cert.minRel {v} {cur} {emit_tree(l)} {emit_tree(h)} {emit_tree(u)} (by rfl) {rel}")
                t=u
            elif emitting:block.append(f"def g{v} := {cur}")
            ids=[j for _,_,L in sel for j in L]
            F.append((f'g{v}',t,ids));mx=max(mx,size(t));total+=size(t)
            if relational:
                if not emitting:continue
                if v%5==4 or len(block)>2500 or v==len(V):
                    name='FrameRel'+tag+str(nmodule)
                    extra='import DecisionElimRel\n' if nmodule==0 else ''
                    if relaxed and nmodule==0:extra+='import FrameRelI60\n'
                    write(name,'import '+prev+'\n'+extra+'namespace '+ns+'\n'+prefix+'open M11FrameADD\n'+'\n'.join(block)+'\nend '+ns+'\n')
                    prev=name;nmodule+=1;block=[]
            else:
                tr=emit_tree(t)
                args='['+','.join(name for name,_,_ in sel)+']'
                block.append(f'def g{v} : Cert (base vs cs) := Cert.group {v} {args} {tr} (by decide +kernel)')
                if v%10==9 or v==len(V):
                    name='FrameADD'+tag+str(nmodule)
                    write(name,'import '+prev+'\nnamespace '+ns+'\n'+prefix+'open M11FrameADD\n'+'\n'.join(block)+'\nend '+ns+'\n')
                    prev=name;nmodule+=1;block=[]
        t=F[0][1];k=75 if ind else 74
        assert nodes[t]==(-1,k,k) and sorted(F[0][2])==list(range(initial))
        fs='import '+prev+'\nnamespace '+ns+'\n'+prefix+'open M11FrameADD\n'
        fs+=f'''theorem numeric : g280.tree=.leaf {k} := by decide +kernel
theorem accounting : g280.leaves.Perm (List.range (baseList vs cs).length) := by decide +kernel
theorem lower : ∀ D : Finset Cell,D⊆block H → dominatesMask H D →
    ({mode}=true → independent D) → {k}≤D.card :=
  graph_lower vs H {mode} nd graphEq cs valid g280 {k} numeric accounting
#print axioms lower
end {ns}
'''
        if relational and tag in ('I','R'):
            fs = fs.replace('theorem accounting : g280.leaves.Perm (List.range (baseList vs cs).length) := by decide +kernel\n', 'def partitionSort : Nat → Nat → List Nat → List Nat\n  | 0, _, xs => xs\n  | n+1, start, xs =>\n    let cut := start + 2^n\n    let p : Nat → Bool := fun x => x < cut\n    partitionSort n start (xs.filter p) ++\n      partitionSort n cut (xs.filter (fun x => !p x))\n\ntheorem partitionSort_perm (n start : Nat) (xs : List Nat) :\n    (partitionSort n start xs).Perm xs := by\n  induction n generalizing start xs with\n  | zero => exact List.Perm.refl _\n  | succ n ih =>\n    let p : Nat → Bool := fun x => x < start + 2^n\n    change (partitionSort n start (xs.filter p) ++\n      partitionSort n (start+2^n) (xs.filter (fun x => !p x))).Perm xs\n    exact ((ih start _).append (ih _ _)).trans (List.filter_append_perm p xs)\n\ntheorem accounting : g280.leaves.Perm (List.range (baseList vs cs).length) := by\n  have eq : partitionSort 10 0 g280.leaves = List.range (baseList vs cs).length := by decide +kernel\n  rw [←eq]\n  exact (partitionSort_perm 10 0 g280.leaves).symm\n')
        if relaxed:
            fs=fs.replace('dominatesMask H D','dominatesExcept H D R').replace('graph_lower vs H true','relaxed_lower vs H R true')
            print('RELAXED_NEW_RELATIONS',len(rels),'MODULES',nmodule,flush=True)
        write(('FrameRel' if relational else 'FrameADD')+tag+'Final',fs)
        result.append(dict(independent=ind,min=k,initial_factors=initial,dag_nodes=len(nodes),
             certificate_nodes=len(seen),max_expanded_tree=mx,total_expanded=total,modules=nmodule,
             leaf_accounting=True))
    print("FRAME_ADD_PASS",json.dumps(dict(vertices=len(V),max_factor_width=max(width),modes=result)),flush=True)

# The west noncorner interface of this connected full-frame module remains
# expensive for independent domination even when all three boundary vertices
# are allowed to be dominated for free from outside the module.
FRAME_INTERFACE={(0,3),(0,4),(0,5)}
FRAME_ORDINARY_WITNESS={
    (0,1),(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),
    (2,0),(2,3),(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),
    (3,2),(3,8),(3,23),(5,0),(5,6),(5,21),
    (6,2),(6,8),(6,14),(6,23),(7,12),(8,0),(8,6),(8,14),(8,21),
    (9,2),(9,8),(9,11),(9,12),(9,17),(9,23),(10,15),
    (11,0),(11,6),(11,9),(11,13),(11,17),(11,21),
    (12,2),(12,11),(12,23),(13,14),(14,0),(14,9),(14,12),(14,21),
    (15,2),(15,23),(17,0),(17,21),
    (18,2),(18,5),(18,8),(18,11),(18,14),(18,17),(18,20),(18,23),
    (19,20),(20,0),(20,3),(20,6),(20,9),(20,12),(20,15),(20,18),(20,22)
}
def connected_frame_module():
    return {(x,y) for x in range(7) for y in range(8)
            if x in (0,6) or y in (0,7)}|{
        (1,2),(2,2),(2,4),(3,2),(3,3),(3,4),(3,5),(4,3),(4,4)}
def connected_frame_formula():
    H=connected_frame_module()
    assert len(H)==35
    V,N,P,C,n=formula(H,4,True,FRAME_INTERFACE)
    assert len(FRAME_INTERFACE&P)==1
    assert len(FRAME_ORDINARY_WITNESS)==74
    assert FRAME_ORDINARY_WITNESS<=set(V) and (0,5) in FRAME_ORDINARY_WITNESS
    assert all(N[p]&FRAME_ORDINARY_WITNESS for p in V)
    return C,n

def connected_frame_controls():
    """Finite mutation and construction controls, not the general induction.
    The general lower/upper argument is the partition/port argument in the
    accompanying theorem note."""
    H=connected_frame_module()
    for n in (1,2,3,5,8,12):
        w,h=11,10*n+2
        F={(x,y) for x in range(w) for y in range(h)
           if x in (0,w-1) or y in (0,h-1)}
        S=set(F);W={(3*x+2,3*y) for x,y in F}|{(3*x,3*y+2) for x,y in F}|{(0,0),(3*w-1,3*h-1)}
        modules=[]
        for j in range(n):
            y=2+10*j
            M={(x+2,yy+y) for x,yy in H};modules.append(M)
            S|=M|{(1,y+1)}
            W|={(x+6,yy+3*y) for x,yy in FRAME_ORDINARY_WITNESS}|{(5,3*(y+1)),(3,3*(y+1)+2)}
        V,N,P=geometry(S)
        assert len(S)==56*n+22 and len(F)==20*n+22
        assert W<=set(V) and all(N[p]&W for p in V)
        assert len(W)==116*n+46
        assert F<=S
        todo=[next(iter(S))];seen=set(todo)
        while todo:
            x,y=todo.pop()
            for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
                q=(x+a,y+b)
                if q in S and q not in seen:seen.add(q);todo.append(q)
        assert seen==S
        for j,M in enumerate(modules):
            cut=[((x,y),(x+a,y+b)) for x,y in M
                 for a,b in ((1,0),(-1,0),(0,1),(0,-1))
                 if (x+a,y+b) in S-M]
            assert cut==[((2,3+10*j),(1,3+10*j))]
        lower=75*n+2*(len(F)+n)-n//2
        assert lower-len(W)==n-n//2-2
        print("CONNECTED_FRAME_CONTROL",json.dumps(dict(n=n,blocks=len(S),ordinary_upper=len(W),
            independent_lower=lower,gap_lower=lower-len(W))),flush=True)

def connected_frame_prove():
    from pysat.solvers import Glucose4
    C,n=connected_frame_formula()
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(300000)
        ans=s.solve_limited()
        if ans is not False:raise RuntimeError("interface lower proof unresolved: "+str(ans))
        proof="\n".join(s.get_proof())+"\n"
    cert=dict(cnf=hashlib.sha256(dimacs(C,n)).hexdigest(),steps=Rup(C,n).verify(proof),
              proof=base64.b64encode(zlib.compress(proof.encode(),9)).decode())
    print("CONNECTED_FRAME_INTERFACE_PROOF",json.dumps(cert),flush=True)

def connected_frame_replay(path):
    C,n=connected_frame_formula()
    cert=json.loads(next(l.split(" ",1)[1] for l in open(path,encoding="utf8")
                         if l.startswith("CONNECTED_FRAME_INTERFACE_PROOF ")))
    assert hashlib.sha256(dimacs(C,n)).hexdigest()==cert["cnf"]
    proof=zlib.decompress(base64.b64decode(cert["proof"])).decode()
    steps=Rup(C,n).verify(proof);assert steps==cert["steps"]
    try:Rup(C,n).verify("\n".join(l for l in proof.splitlines() if l.strip()!="0"))
    except ValueError:pass
    else:raise AssertionError("truncated proof accepted")
    print("CONNECTED_FRAME_RELAXED_INDEPENDENT_75_LOWER_RUP",steps,flush=True)
    connected_frame_controls()
    print("CONNECTED_FRAME_FAMILY_CERTIFICATE_PASS",flush=True)

def frame_add_relaxed_sources(path,out):
    """Reuse the accepted independent relation DAG and batch only new terms."""
    from pathlib import Path
    import re
    frame_add(path,out,relational=True,relaxed=True)
    root=Path(out)
    mods=sorted((f for f in root.glob("FrameRelR*.lean")
                 if re.fullmatch(r"FrameRelR[0-9]+[.]lean",f.name)),
                key=lambda f:int(f.stem[9:]))
    assert [f.stem for f in mods]==["FrameRelR"+str(i) for i in range(len(mods))]
    prev="FrameADDRBase"
    for i in range(0,len(mods),8):
        chunks=[]
        for f in mods[i:i+8]:
            t=f.read_text(encoding="utf-8")
            chunks.append(t[t.index("namespace M11FrameADDR"):])
        name=f"FrameRelaxedBatch{i//8}"
        imports="import "+prev+"\n"
        if i==0:imports+="import DecisionElimRel\nimport FrameRelI60\n"
        (root/(name+".lean")).write_text(imports+"\n".join(chunks),encoding="utf-8")
        prev=name
    f=root/"FrameRelRFinal.lean"
    t=f.read_text(encoding="utf-8")
    expected="import "+mods[-1].stem+"\n"
    assert t.startswith(expected)
    (root/"FrameRelaxedFinal.lean").write_text(t.replace(expected,"import "+prev+"\n",1),encoding="utf-8")

def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__,
        epilog="No arguments preserve the original solve-and-verify route. Help and invalid arguments never run the solver.",
        allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--replay", metavar="LOG")
    modes.add_argument("--replay-residual", metavar="LOG")
    modes.add_argument("--residual", nargs=2, type=int, metavar=("WIDTH", "HEIGHT"))
    modes.add_argument("--equality-attack", type=int)
    modes.add_argument("--framed-gap-attack", type=int)
    modes.add_argument("--corridor-gap-attack", type=int)
    modes.add_argument("--replay-equality-gap", metavar="LOG")
    modes.add_argument("--gap-exact-counts", metavar="LOG")
    modes.add_argument("--exact-gap-census", type=int)
    modes.add_argument("--gap-exact-brackets", metavar="LOG")
    modes.add_argument("--replay-gap-brackets", nargs=2, metavar=("LOG", "SOURCE"))
    modes.add_argument("--frame-add", metavar="LOG")
    modes.add_argument("--frame-add-sources", nargs=2, metavar=("LOG", "SOURCE"))
    modes.add_argument("--frame-add-rel-sources", nargs=2, metavar=("LOG", "SOURCE"))
    modes.add_argument("--frame-add-relaxed-sources", nargs=2, metavar=("LOG", "SOURCE"))
    modes.add_argument("--connected-frame-prove", action="store_true")
    modes.add_argument("--connected-frame-replay", metavar="LOG")
    modes.add_argument("--connected-frame-controls", action="store_true")
    a = parser.parse_args()
    if a.replay is not None:replay(a.replay)
    elif a.replay_residual is not None:replay_residual(a.replay_residual)
    elif a.residual is not None:residual_census(*a.residual)
    elif a.equality_attack is not None:equality_attack(a.equality_attack)
    elif a.framed_gap_attack is not None:equality_attack(a.framed_gap_attack,True)
    elif a.corridor_gap_attack is not None:equality_attack(a.corridor_gap_attack,"corridor")
    elif a.replay_equality_gap is not None:replay_equality_gap(a.replay_equality_gap)
    elif a.gap_exact_counts is not None:exact_gap_counts(a.gap_exact_counts)
    elif a.exact_gap_census is not None:exact_gap_census(a.exact_gap_census)
    elif a.gap_exact_brackets is not None:gap_brackets(a.gap_exact_brackets)
    elif a.replay_gap_brackets is not None:replay_gap_brackets(*a.replay_gap_brackets)
    elif a.frame_add is not None:frame_add(a.frame_add)
    elif a.frame_add_sources is not None:frame_add(*a.frame_add_sources)
    elif a.frame_add_rel_sources is not None:frame_add(*a.frame_add_rel_sources,relational=True)
    elif a.frame_add_relaxed_sources is not None:frame_add_relaxed_sources(*a.frame_add_relaxed_sources)
    elif a.connected_frame_prove:connected_frame_prove()
    elif a.connected_frame_replay is not None:connected_frame_replay(a.connected_frame_replay)
    elif a.connected_frame_controls:connected_frame_controls()
    else:solve_and_verify()

if __name__=="__main__":
    main()
