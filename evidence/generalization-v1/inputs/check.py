"""Finite geometry and local proof checks for M11; all-n proof is in README.md."""
from itertools import product
import argparse
DIRS=((0,0),(1,0),(-1,0),(0,1),(0,-1))
OFF=tuple((a,b) for a,b in product(range(3),repeat=2) if (a,b)!=(1,1))
def cells(n):
    v={(0,0)}
    for _ in range(n):
        v={(3*x+a,3*y+b) for x,y in v for a,b in OFF}
    return v
def port(v): return (v[0]%3==1) != (v[1]%3==1)
def nb(v,V): return {(v[0]+a,v[1]+b) for a,b in DIRS}&V
def check(n):
    L=3**(n-1);S=3*L;V=cells(n);C=cells(n-1);P={v for v in V if port(v)}
    assert len(V)==8**n and len(P)==4*8**(n-1)
    A={v for v in P if len(nb(v,V)&P)==1}
    for v in V: assert len(nb(v,V)&P)==(1 if v in A else 2)
    # Construct the top witness sets and rotate; check max memberships.
    topA={(3*a+1,0) for a in range(L)}|{(0,1),(S-1,1)}
    topE={(3*a+1,0) for a in range(L)}|{(x,1) for a in range(L-1) for x in (3*a+2,3*a+3)}
    def rot(X):return {(S-1-y,x) for x,y in X}
    AA=[];EE=[]
    for _ in range(4):
        assert topA<=A and topE<=P
        AA.append(topA);EE.append(topE)
        topA=rot(topA);topE=rot(topE)
    assert all(sum(v in x for x in EE)<=1 for v in P)
    double={v for v in A if sum(v in x for x in AA)==2}
    assert double=={(x,y) for x in (0,S-1) for y in (1,S-2)}|{(x,y) for x in (1,S-2) for y in (0,S-1)}
    assert all(sum(v in x for x in AA)<=2 for v in A)
    pairs=[(a,b) for a in double for b in double if a<b and all(a in X or b in X for X in AA)]
    assert len(pairs)==8
    for a,b in pairs:
        assert {a[0]//3,a[1]//3}<={0,L-1} and {b[0]//3,b[1]//3}<={0,L-1}
        assert (a[0]//3+b[0]//3,a[1]//3+b[1]//3)==(L-1,L-1)
    assert (0,1) in C and (1,1) not in C and (-1,1) not in C
    for a,b in C:
        assert (a,b)==(0,0) or (a-1,b) in C or (a,b-1) in C
        assert (a,b)==(L-1,L-1) or (a+1,b) in C or (a,b+1) in C
    D={v for v in V if sum(v)%3==2}|{(0,0),(S-1,S-1)}
    assert len(D)==2*8**(n-1)+2 and D<=V
    assert all(nb(v,V)&D for v in V)
    assert all(nb(v,V)&D=={v} for v in D)
    assert any(not nb(v,V)&(D-{(0,0)}) for v in V) # negative mutation
    print(f"n={n} vertices={len(V)} target={len(D)} geometry+upper+side-membership PASS")
def local():
    # Enumerate possible port z in corner and neighboring block; z_N,z_E,z_S,z_W.
    Z=list(product((0,1),repeat=4))
    bal=lambda z:z[0]+z[2]==z[1]+z[3]
    corner=[z for z in Z if z[3]==1 and z[0]==0 and bal(z)]
    assert corner==[(0,0,1,1)]
    adjacent=[z for z in Z if z[0]==corner[0][2] and z[1]==z[3]==0]
    assert adjacent and not any(map(bal,adjacent))
    # Mutation: allowing the previously absent east connection removes contradiction.
    assert any(bal(z) for z in Z if z[0]==1 and z[3]==0)
    # Enumerate the exact port equations with four corner indicators; derive balance.
    count=0
    for a,b,c,d in Z:
        for z in Z:
            if (a+b+z[0],b+c+z[1],c+d+z[2],d+a+z[3])==(1,1,1,1):
                assert bal(z);count+=1
    assert count>0
    # Boundary orientation lemma all patterns for lengths 2..9.
    for L in range(2,10):
        for row in product((0,1),repeat=L):
            if row[0]==0 and row[-1]==1:assert any(a==0 and b==1 for a,b in zip(row,row[1:]))
    print(f"local balance cases={count}; negative control and boundary transition PASS")

def adversarial():
    """Alternative digit/array graph, direct covering constraints, exact LP certificate,
    local exhaustive truth table, and mutation controls. No imported Lean proof."""
    import numpy as np
    import scipy
    from scipy.optimize import linprog, milp, Bounds, LinearConstraint
    from scipy.sparse import csr_matrix
    from fractions import Fraction
    from collections import Counter
    import random, json
    print("NUMPY",np.__version__,"SCIPY",scipy.__version__,"SEED",291775)
    def mask(n):
        # Independent definition: reject simultaneous ternary 1 digits.
        z=np.arange(3**n,dtype=np.int32)
        g=np.ones((len(z),len(z)),dtype=bool)
        for _ in range(n):
            mid=z%3==1
            g &= ~(mid[:,None]&mid[None,:])
            z=z//3
        return g
    def hits(a):
        a=a.astype(np.int8)
        h=a.copy()
        h[1:,:]+=a[:-1,:];h[:-1,:]+=a[1:,:]
        h[:,1:]+=a[:,:-1];h[:,:-1]+=a[:,1:]
        return h
    counts=Counter()
    recursive=np.ones((1,1),dtype=bool)
    for n in range(1,8):
        recursive=np.kron(recursive,np.array([[1,1,1],[1,0,1],[1,1,1]],dtype=bool))
        G=mask(n)
        assert np.array_equal(G,recursive)
        S=len(G);z=np.arange(S)
        r=z%3
        P=G&((r[:,None]==1)^(r[None,:]==1))
        assert G.sum()==8**n and P.sum()==4*8**(n-1)
        H=hits(P)
        assert np.all((H[G]>=1)&(H[G]<=2))
        assert np.all(H[G&~P]==2)
        D=G&((r[:,None]+r[None,:])%3==2)
        D[0,0]=D[-1,-1]=True
        assert D.sum()==2*8**(n-1)+2
        assert np.all(hits(D)[G]>=1) and np.all(hits(D)[D]==1)
        # Every selected point has a private vertex. Removing any one is detected.
        private=G&(hits(D)==1)
        assert np.all(hits(private)[D]>=1)
        counts["vertices_across_levels"]+=int(G.sum())
        counts["single_deletion_mutations"]+=int(D.sum())
        for i in range(4):
            for reflect in (False,True):
                Q=np.rot90(np.fliplr(D) if reflect else D,i)
                assert np.all(Q<=G) and Q.sum()==D.sum()
                assert np.all(hits(Q)[G]>=1) and np.all(hits(Q)[Q]==1)
                counts["symmetry_witnesses"]+=1
        if n>=2:
            y,x=np.ogrid[:S,:S]
            A=((y==0)&(x%3==1))|((y==1)&((x==0)|(x==S-1)))
            E=((y==0)&(x%3==1))|((y==1)&(x>=2)&(x<=S-3)&(x%3!=1))
            aa=sum(np.rot90(A.astype(np.int8),i) for i in range(4))
            ee=sum(np.rot90(E.astype(np.int8),i) for i in range(4))
            assert aa.max()==2 and ee.max()==1
            assert np.all((aa>0)<=G) and np.all(H[aa>0]==1)
            assert np.all((ee>0)<=P)
            assert (aa==2).sum()==8
        print("ARRAY",n,"vertices",int(G.sum()),"witness",int(D.sum()),"PASS",flush=True)
    # n=0/1 are real counterexamples to unqualified extension; n=1 C8 brute force.
    assert mask(0).sum()==1
    G=mask(1);V=list(map(tuple,np.argwhere(G)))
    best=9;num=0
    for b in range(1<<len(V)):
        Q=np.zeros_like(G)
        for i,v in enumerate(V):Q[v]=bool(b>>i&1)
        if np.all(hits(Q)[G]>=1):best=min(best,int(Q.sum()));num+=1
        counts["exhaustive_c8_assignments"]+=1
    assert best==3 and num>0
    print("C8 exhaustive minimum",best,"dominating assignments",num,"wrong n>=1 extension rejected",flush=True)
    # Random arbitrary subsets and greedy dominating subsets. For arbitrary subsets
    # use SIGNED surplus; this catches incorrectly assuming domination.
    rng=np.random.default_rng(291775);prng=random.Random(291775)
    for n,trial in ((2,2000),(3,1000),(4,300)):
        G=mask(n);S=len(G);z=np.arange(S)%3
        P=G&((z[:,None]==1)^(z[None,:]==1))
        deg=hits(P)
        y,x=np.ogrid[:S,:S]
        topA=((y==0)&(x%3==1))|((y==1)&((x==0)|(x==S-1)))
        topE=((y==0)&(x%3==1))|((y==1)&(x>=2)&(x<=S-3)&(x%3!=1))
        A=[np.rot90(topA,i) for i in range(4)]
        E=[np.rot90(topE,i) for i in range(4)]
        vs=list(map(tuple,np.argwhere(G)))
        for j in range(trial):
            if j%4==0:
                Q=G.copy();h=hits(Q);order=vs.copy();prng.shuffle(order)
                for a,b in order:
                    N=[(u,v) for u,v in ((a,b),(a-1,b),(a+1,b),(a,b-1),(a,b+1)) if 0<=u<S and 0<=v<S and G[u,v]]
                    if all(h[u,v]>1 for u,v in N):
                        Q[a,b]=False
                        for u,v in N:h[u,v]-=1
            else:
                Q=G&(rng.random(G.shape)<(.05+.9*(j%17)/16))
            h=hits(Q)
            defect=int((2-deg[Q]).sum())
            excess=int((h[P]-1).sum())
            assert 2*int(Q.sum())-int(P.sum())==defect+excess
            counts["arbitrary_incidence_samples"]+=1
            if np.all(h[G]>=1):
                assert Q.sum()>=2*8**(n-1)+2
                assert excess>=0 and 4<=2*defect+excess
                assert all(np.any(Q&a) or np.any((h>1)&e&P) for a,e in zip(A,E))
                counts["dominating_samples"]+=1
        print("RANDOM",n,"samples",trial,"PASS",flush=True)
    # Direct integer optimization uses the original graph, not ports or proof constraints.
    # LP dual solutions reconstructed as rational numbers and checked exactly.
    for n in (2,3):
        G=mask(n);V=list(map(tuple,np.argwhere(G)));idx={p:i for i,p in enumerate(V)}
        neigh=[[idx[q] for q in ((a,b),(a-1,b),(a+1,b),(a,b-1),(a,b+1)) if q in idx] for a,b in V]
        N=len(V);row=[i for i,v in enumerate(neigh) for _ in v];col=[j for v in neigh for j in v]
        M=csr_matrix((np.ones(len(row)),(row,col)),shape=(N,N))
        lp=linprog(-np.ones(N),A_ub=M.T,b_ub=np.ones(N),bounds=(0,None),method="highs",options={"time_limit":10})
        assert lp.success
        w=[Fraction(float(v)).limit_denominator(100000) for v in lp.x]
        assert min(w)>=0 and all(sum(w[j] for j in v)<=1 for v in neigh)
        total=sum(w);target=2*8**(n-1)+2
        assert target-1<total<=target
        # A certificate that violates one inequality must fail exact checking.
        bad=w.copy();bad[0]+=2
        assert any(sum(bad[j] for j in v)>1 for v in neigh)
        print("EXACT_DUAL",n,"weight",str(total),"ceil",target,"constraints",N,"rational_weights",json.dumps([str(t) for t in w]),flush=True)
        counts["rational_dual_constraints"]+=N
        if n==2:
            for independent in (False,True):
                mat=M;lo=np.ones(N);up=np.full(N,np.inf)
                if independent:
                    from scipy.sparse import vstack
                    edges=[(i,j) for i,v in enumerate(neigh) for j in v if i<j]
                    edge=csr_matrix((np.ones(2*len(edges)),([i for i in range(len(edges)) for _ in range(2)],[j for e in edges for j in e])),shape=(len(edges),N))
                    mat=vstack([M,edge]);lo=np.r_[lo,np.zeros(len(edges))];up=np.r_[up,np.ones(len(edges))]
                result=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,up),options={"time_limit":10})
                assert result.success and round(result.fun)==target
                bits=np.rint(result.x).astype(int)
                assert (M@bits>=1).all() and bits.sum()==target
                if independent:assert (edge@bits<=1).all()
                counts["direct_integer_optimizations"]+=1
                print("MILP",n,"independent",independent,"minimum",int(bits.sum()),flush=True)
    # Direct local original-coordinate neighborhood equations, no balance equation.
    # Enumerate all possible binary assignments to relevant vertices exactly.
    G=mask(2);V=set(map(tuple,np.argwhere(G)))
    ports=[(0,1),(1,0),(2,1),(1,2),(1,3),(0,4),(2,4),(1,5)]
    # Coordinates are (x,y); carpet invariant under swap.
    N=lambda p,W: {q for q in ((p[0],p[1]),(p[0]-1,p[1]),(p[0]+1,p[1]),(p[0],p[1]-1),(p[0],p[1]+1)) if q in W}
    def local_assignments(W,force,unique=True):
        neighborhoods=[N(p,W) for p in ports]
        variables=sorted(set.union(*neighborhoods)|set(force));ind={p:i for i,p in enumerate(variables)}
        masks=[sum(1<<ind[v] for v in ns) for ns in neighborhoods]
        req=sum(1<<ind[p] for p,k in force.items() if k)
        forb=sum(1<<ind[p] for p,k in force.items() if not k)
        free=[i for i in range(len(variables)) if not ((req|forb)>>i&1)]
        good=0
        for b in range(1<<len(free)):
            val=req|sum(((b>>j)&1)<<i for j,i in enumerate(free))
            if all(((val&m).bit_count()==1 if unique else bool(val&m)) for m in masks):good+=1
        return 1<<len(free),good
    force={(0,1):1,(1,0):0,(0,4):0,(2,4):0}
    for name,W,F,U,want in [
        ("original",V,force,True,False),
        ("remove_forced_west",V,{k:v for k,v in force.items() if k!=(0,1)},True,True),
        ("allow_east_defect",V,{k:v for k,v in force.items() if k!=(2,4)},True,True),
        ("allow_overlap",V,force,False,True),
        ("fill_adjacent_hole",V|{(3,4)},force,True,True),
    ]:
        tried,good=local_assignments(W,F,U)
        assert bool(good)==want,(name,tried,good)
        counts["local_exhaustive_assignments"]+=tried
        print("LOCAL",name,"assignments",tried,"satisfying",good,flush=True)

    # Independent exact row-frontier dynamic programming. The state stores the
    # previous selected row and the previous row's still undominated bits.
    # No numerical optimizer, port counting, or expected optimum in the recurrence.
    def submasks(row):
        cur=row
        while True:
            yield cur
            if cur==0:return
            cur=(cur-1)&row
    def rowdp(rows,independent):
        states={(0,0):0}; transitions=0
        for i,row in enumerate(rows):
            nextrow=rows[i+1] if i+1<len(rows) else 0
            candidates=[cur for cur in submasks(row) if not independent or not cur&(cur<<1)]
            nxt={}
            for (prev,need),cost in states.items():
                for cur in candidates:
                    if need&~cur or (independent and prev&cur):continue
                    unmet=row&~(cur|(cur<<1)|(cur>>1)|prev)
                    if unmet&~nextrow:continue
                    key=(cur,unmet);val=cost+cur.bit_count()
                    if val<nxt.get(key,1<<30):nxt[key]=val
                    transitions+=1
            states=nxt
        assert states and all(need==0 for prev,need in states)
        return min(states.values()),transitions
    def brute_small(rows):
        s=len(rows);V={(x,y) for y,row in enumerate(rows) for x in range(s) if row>>x&1}
        V=sorted(V);N=len(V);best=N;best_i=N;tried=0
        neighborhoods=[sum(1<<j for j,(a,b) in enumerate(V) if abs(x-a)+abs(y-b)<=1) for x,y in V]
        for b in range(1<<N):
            tried+=1
            if all(b&h for h in neighborhoods):
                best=min(best,b.bit_count())
                if all((b&h).bit_count()==1 for i,h in enumerate(neighborhoods) if b>>i&1):
                    best_i=min(best_i,b.bit_count())
        return best,best_i,tried
    for shape in range(512):
        rows=[(shape>>(3*i))&7 for i in range(3)]
        b,bi,tried=brute_small(rows)
        assert rowdp(rows,False)[0]==b and rowdp(rows,True)[0]==bi
        counts["dp_oracle_graphs"]+=1
        counts["dp_oracle_subset_assignments"]+=tried
    for n in (1,2):
        G=mask(n)
        rows=[sum(1<<x for x in range(len(G)) if G[y,x]) for y in range(len(G))]
        for independent in (False,True):
            result,transitions=rowdp(rows,independent)
            assert result==(3 if n==1 else 18)
            counts["exact_dp_transitions"]+=transitions
            print("EXACT_ROW_DP",n,"independent",independent,"minimum",result,"transitions",transitions,flush=True)
    # Empty, single-vertex, disconnected, and complete 3x3 grid are included in
    # the 512-graph oracle. Different edge relation is separately rejected by Comparator.

    print("ADVERSARIAL_PASS",json.dumps(dict(counts),sort_keys=True),flush=True)


def generalization():
    """Finite cross-check of GENERALIZATION.md; theorem is analytic, not a solver extrapolation."""
    import random, json
    from collections import Counter
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import csr_matrix
    cnt=Counter()
    def fine(H):
        return {(3*x+a,3*y+b) for x,y in H for a,b in OFF}
    def frame(w,h):
        return {(x,y) for x in range(w) for y in range(h) if x in (0,w-1) or y in (0,h-1)}
    def expand(H,sign):
        # Work in signed coordinates. Reflection is a bijection even for negative coordinates.
        Hr={(x,sign*y) for x,y in H}
        S={(x,y) for x,y in Hr if (x-1,y) not in Hr and (x,y-1) not in Hr}
        T={(x,y) for x,y in Hr if (x+1,y) not in Hr and (x,y+1) not in Hr}
        Q={(3*x+a,3*y+b) for x,y in Hr for a,b in ((0,2),(2,0))}
        Q|={(3*x,3*y) for x,y in S}|{(3*x+2,3*y+2) for x,y in T}
        # Reflect a whole block back: y -> 2-y when sign=-1.
        R=Q if sign==1 else {(x,2-y) for x,y in Q}
        assert len(R)==2*len(H)+len(S)+len(T)
        return R,len(S),len(T)
    def witness(V,Q,ind=True):
        assert Q<=V and all(nb(v,V)&Q for v in V)
        if ind: assert all(nb(v,V)&Q=={v} for v in Q)
    def check_arbitrary(H):
        V=fine(H);P={v for v in V if port(v)}
        assert len(V)==8*len(H) and len(P)==4*len(H)
        deg={v:len(nb(v,V)&P) for v in V}
        assert all(1<=d<=2 for d in deg.values())
        assert all(d==2 for v,d in deg.items() if v not in P)
        for sign in (1,-1):
            Q,s,t=expand(H,sign); witness(V,Q)
            cnt["general_independent_constructions"]+=1
        cnt["arbitrary_masks"]+=1
        return V,P,deg
    def sides(w,h):
        X,Y=3*w,3*h
        def top(w):
            A={(3*j+1,0) for j in range(w)}|{(0,1),(3*w-1,1)}
            E={(3*j+1,0) for j in range(w)}|{(x,1) for j in range(w-1) for x in (3*j+2,3*j+3)}
            return A,E
        a,e=top(w);c,d=top(h)
        return [a,{(x,Y-1-y) for x,y in a},{(y,x) for x,y in c},{(X-1-y,x) for x,y in c}], [e,{(x,Y-1-y) for x,y in e},{(y,x) for x,y in d},{(X-1-y,x) for x,y in d}]
    def condition(H,w,h):
        bad=[p not in H for p in ((1,1),(w-2,1),(w-2,h-2),(1,h-2))]
        return (bad[0] or bad[2]) and (bad[1] or bad[3])
    def variants(H,w,h,V):
        X,Y=3*w,3*h
        allq=set();independent=0
        for sign in (1,-1):
            base,s,t=expand(H,sign);assert (s,t)==(1,1)
            ends=((0,0),(X-1,Y-1)) if sign==1 else ((0,Y-1),(X-1,0))
            opts=[sorted(nb(p,V)) for p in ends]; assert all(len(o)==3 for o in opts)
            for a,b in product(*opts):
                Q=(base-set(ends))|{a,b}
                assert len(Q)==2*len(H)+2
                witness(V,Q,False)
                isind=all(nb(v,V)&Q=={v} for v in Q)
                assert isind==((a,b)==ends)
                independent+=isind
                allq.add(frozenset(Q))
        assert len(allq)==18 and independent==2
        cnt["distinct_optimal_witnesses_checked"]+=18
    def check_frame(H,w,h):
        V,P,deg=check_arbitrary(H);AA,EE=sides(w,h)
        assert all(A<=P and all(deg[v]==1 for v in A) for A in AA)
        assert all(E<=P for E in EE)
        assert all(sum(v in E for E in EE)<=1 for v in P)
        multi={v for v in P if sum(v in A for A in AA)==2}
        assert len(multi)==8 and all(sum(v in A for A in AA)<=2 for v in P)
        pairs=[(a,b) for a,b in product(multi,multi) if a<b and all(a in A or b in A for A in AA)]
        assert len(pairs)==8
        for a,b in pairs:
            ca=(a[0]//3,a[1]//3);cb=(b[0]//3,b[1]//3)
            assert (ca[0]+cb[0],ca[1]+cb[1])==(w-1,h-1)
            if condition(H,w,h):
                blocked=lambda p: ((1 if p[0]==0 else w-2),(1 if p[1]==0 else h-2)) not in H
                assert blocked(ca) or blocked(cb)
        cnt["framed_masks"]+=1
        s1,t1=expand(H,1)[1:];s2,t2=expand(H,-1)[1:]
        if condition(H,w,h):
            cnt["blocked_corner_masks"]+=1
            if min(s1+t1,s2+t2)==2:
                cnt["exact_theorem_masks"]+=1
            if (s1,t1,s2,t2)==(1,1,1,1):
                variants(H,w,h,V);cnt["18_optima_masks"]+=1
        return V
    # Exhaustive arbitrary H, including disconnected/empty and negative coordinates.
    coarse=list(product(range(-1,2),repeat=2))
    for bits in range(1<<len(coarse)):
        check_arbitrary({p for j,p in enumerate(coarse) if bits>>j&1})
    # Every frame pattern in rectangles up to 5x5.
    for w,h in product(range(3,6),repeat=2):
        F=frame(w,h);I=sorted(set(product(range(w),range(h)))-F)
        for bits in range(1<<len(I)):
            H=F|{v for i,v in enumerate(I) if bits>>i&1}
            check_frame(H,w,h)
    rng=random.Random(291775)
    for _ in range(60):
        w=2*rng.randint(2,8)+1;h=2*rng.randint(2,8)+1
        holes={(1,1),(w-2,1)}|{p for p in product(range(1,w-1,2),range(1,h-1,2)) if rng.random()<.4}
        H=set(product(range(w),range(h)))-holes
        assert condition(H,w,h) and all(expand(H,k)[1:]==(1,1) for k in (1,-1))
        check_frame(H,w,h)
        cnt["larger_odd_hole_masks"]+=1
    # All original carpet cases up to level 4, without using recursion as a premise of B.
    for n in range(2,5):
        H=cells(n-1);w=h=3**(n-1)
        assert condition(H,w,h) and all(expand(H,k)[1:]==(1,1) for k in (1,-1))
        check_frame(H,w,h)
    # Explicit adversarial witnesses: first is exact by universal frame lower;
    # second is exact by additivity and ring lower theorem + C8 brute minimum.
    H=set(product(range(3),repeat=2));V=fine(H)
    Q={(0,0),(0,3),(0,6),(1,8),(2,2),(2,5),(3,0),(3,3),(3,7),(4,5),(5,2),(5,8),(6,0),(6,4),(6,6),(7,3),(8,1),(8,5),(8,8)}
    witness(V,Q,False);assert len(Q)==19 and not condition(H,3,3)
    ring=frame(5,5);isolated=ring|{(2,2)}
    assert condition(ring,5,5) and expand(ring,1)[1:]==(1,1)
    assert condition(isolated,5,5) and expand(isolated,1)[1:]==(2,2)
    assert not any(nb(p,fine(isolated))&fine(ring) for p in fine({(2,2)}))
    # Explicit optimum witness on isolated C8 (independent).
    center={(6,6),(8,7),(6,8)}
    witness(fine({(2,2)}),center)
    witness(fine(isolated),expand(ring,1)[0]|center)
    assert len(expand(ring,1)[0]|center)==37
    def solve(H,independent=False):
        V=sorted(fine(H));idx={v:i for i,v in enumerate(V)};N=len(V)
        neigh=[[idx[q] for q in nb(v,set(V))] for v in V]
        rr=[i for i,v in enumerate(neigh) for _ in v];cc=[j for v in neigh for j in v]
        M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N));mat=M
        lo=np.ones(N);hi=np.full(N,np.inf)
        if independent:
            from scipy.sparse import vstack
            edges=[(i,j) for i,v in enumerate(neigh) for j in v if i<j]
            edge=csr_matrix((np.ones(2*len(edges)),([i for i in range(len(edges)) for _ in range(2)],[j for e in edges for j in e])),shape=(len(edges),N))
            mat=vstack([M,edge]);lo=np.r_[lo,np.zeros(len(edges))];hi=np.r_[hi,np.ones(len(edges))]
        res=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={"time_limit":4})
        if res.x is not None:
            Q={v for v,z in zip(V,res.x) if z>.5};witness(set(V),Q,independent)
            assert len(Q)==round(res.fun)
        cnt["milp_calls"]+=1
        if res.status==0:cnt["milp_optimal"]+=1
        else:cnt["milp_limit_or_error"]+=1
        return res.status, None if res.x is None else round(res.fun), getattr(res,"mip_dual_bound",None)
    cases=[("full-3x3",H,19),("ring-3x3",frame(3,3),18),("ring-4x3",frame(4,3),22),("ring-4x4",frame(4,4),26),("ring-5x5",ring,34),("ring-plus-island",isolated,37),("odd-holes-5x5",set(product(range(5),repeat=2))-{(1,1),(3,1),(1,3),(3,3)},44),("two-holes-5x5",set(product(range(5),repeat=2))-{(1,1),(3,1)},48)]
    for name,H,expected in cases:
        for ind in (False,True) if name!="full-3x3" else (False,):
            st,obj,bnd=solve(H,ind)
            if st==0:assert obj==expected,(name,ind,obj,expected)
            # Numerical timeouts are not exact evidence. Any feasible smaller witness falsifies theorem.
            if obj is not None:assert obj>=expected
            print("GENERAL_MILP",name,"independent",ind,"status",st,"primal",obj,"dual",bnd,"analytic",expected,flush=True)
    print("GENERALIZATION_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--max-n",type=int,default=5);p.add_argument("--adversarial",action="store_true",help="independent NumPy/SciPy, exact rational and mutation checks");p.add_argument("--generalization",action="store_true",help="arbitrary block masks, exact family, nonindependent optima, negative cases");a=p.parse_args()
    local()
    for n in range(2,a.max_n+1):check(n)
    if a.adversarial:adversarial()
    if a.generalization:generalization()
