"""Finite geometry and local proof checks for perforated block grids; see the mathematical article for all-order proofs."""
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
    def rowdp(rows,independent):
        minimum,count,transitions=row_frontier_count(rows,independent)
        return minimum,transitions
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


def frontier_extensions():
    """Proof-directed regressions: alternating routes, diagonal walls, +1 witnesses."""
    import random, json
    from collections import Counter, deque
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import csr_matrix, vstack
    count=Counter()
    def grid(w,h):return set(product(range(w),range(h)))
    def frame(w,h):return {(x,y) for x,y in grid(w,h) if x in (0,w-1) or y in (0,h-1)}
    def fine(H):return {(3*x+a,3*y+b) for x,y in H for a,b in OFF}
    def ext(H):
        return tuple(sum((x-d,y) not in H and (x,y-d*s) not in H for x,y in H) for s in (1,-1) for d in (1,-1))
    def reachable(H,a,b,k):
        seen={(a,k)};q=deque(seen)
        while q:
            (x,y),j=q.popleft()
            if (x,y)==b:return True
            for dx,dy in (((1,0),(-1,0)) if j==0 else ((0,1),(0,-1))):
                v=((x+dx,y+dy),1-j)
                if v[0] in H and v not in seen:seen.add(v);q.append(v)
        return False
    def path(H,w,h):
        return any(reachable(H,a,b,k) for a,b in (((0,0),(w-1,h-1)),((w-1,0),(0,h-1))) for k in (0,1))
    def blocked(H,w,h):
        return ((1,1) not in H or (w-2,h-2) not in H) and ((w-2,1) not in H or (1,h-2) not in H)
    def witness(V,D,ind=True):
        assert D<=V and all(nb(v,V)&D for v in V)
        if ind:assert all(nb(v,V)&D=={v} for v in D)
    def base(H):
        D={(3*x+a,3*y+b) for x,y in H for a,b in ((0,2),(2,0))}
        D|={(3*x,3*y) for x,y in H if (x-1,y) not in H and (x,y-1) not in H}
        D|={(3*x+2,3*y+2) for x,y in H if (x+1,y) not in H and (x,y+1) not in H}
        return D
    def protected(w,h):
        return ({(i,i) for i in range(w)}|{(i,i+1) for i in range(h-1)}|
                {(i,i-1) for i in range(1,w)}|{(i-1,i+1) for i in range(1,h-1)}|{(1,0)})
    def staircase(H,w,h):
        assert w>=3 and h in (w,w+1) and frame(w,h)<=H<=grid(w,h)
        assert ext(H)[:2]==(1,1) and protected(w,h)<=H
        D={(3*x+a,3*y+b) for x,y in H for a,b in ((0,2),(2,0))}
        for i in range(w):
            D.remove((3*i,3*i+2));D.add((0,1) if i==0 else (3*i+1,3*i+2))
        for i in range(h-1):
            D.remove((3*i+2,3*i+3));D.add((3*i+2,3*i+4))
        D.add((1,3))
        V=fine(H);witness(V,D)
        assert len(D)==2*len(H)+1
        P={p for p in V if port(p)}
        assert all(len(nb(p,V)&D)==1 for p in P)
        assert sum(2-len(nb(q,V)&P) for q in D)==2
        assert path(H,w,h)
        count["staircase_witnesses"]+=1
        count["staircase_vertices"]+=len(V)
        return D
    rng=random.Random(291775)
    for w in range(3,31):
        for h in (w,w+1):
            H=grid(w,h);staircase(H,w,h)
            choices=sorted({(x,y) for x,y in H-frame(w,h) if x%2==y%2==1}-protected(w,h))
            for _ in range(4):
                mask=H-{v for v in choices if rng.random()<.5}
                staircase(mask,w,h)
    for n in range(4,51):
        H=grid(n,n)-{(i,i) for i in range(1,n-1)}
        assert frame(n,n)<=H and not blocked(H,n,n)
        assert not path(H,n,n) and ext(H)[:2]==(1,1)
        V=fine(H);D=base(H);witness(V,D)
        assert len(D)==2*len(H)+2
        count["diagonal_wall_witnesses"]+=1
        count["wall_vertices"]+=len(V)
    # Direct independent MILP on original fine vertices, not path model.
    def solve(H,ind):
        V=sorted(fine(H));S=set(V);ix={v:i for i,v in enumerate(V)};N=len(V)
        pairs=[(i,ix[q]) for i,v in enumerate(V) for q in nb(v,S)]
        rr,cc=zip(*pairs)
        M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N))
        lo=np.ones(N);hi=np.full(N,np.inf)
        if ind:
            edges=[(i,j) for i,j in pairs if i<j]
            E=csr_matrix((np.ones(2*len(edges)),([i for i in range(len(edges)) for _ in range(2)],[j for e in edges for j in e])),shape=(len(edges),N))
            M=vstack([M,E]);lo=np.r_[lo,np.zeros(len(edges))];hi=np.r_[hi,np.ones(len(edges))]
        res=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(0,1),
                 constraints=LinearConstraint(M,lo,hi),options={"time_limit":3})
        D=None
        if res.x is not None:
            D={v for v,z in zip(V,res.x) if z>.5};witness(S,D,ind)
            assert len(D)==round(res.fun)
        count["milp_calls"]+=1
        count["milp_optimal" if res.status==0 else "milp_limit_or_error"]+=1
        return res.status,D
    # Every 4x4 frame, plus every 3x5 frame: path necessity checked against exact solve.
    for w,h in ((4,4),(3,5)):
        I=sorted(grid(w,h)-frame(w,h));F=frame(w,h)
        for bits in range(1<<len(I)):
            H=F|{p for i,p in enumerate(I) if bits>>i&1}
            route=path(H,w,h)
            if blocked(H,w,h):assert not route
            # Test necessary direction and keep false positives explicit.
            st,D=solve(H,False)
            if D is not None and len(D)<=2*len(H)+1:assert route
            if not route and D is not None:assert len(D)>=2*len(H)+2
            if st==0 and route and len(D)>2*len(H)+1:count["path_not_sufficient"]+=1
            if st==0 and not route and ext(H)[:2]==(1,1):assert len(D)==2*len(H)+2
            count["framed_exact_crosschecks"]+=1
    for w,h in ((3,3),(3,4),(4,4),(4,5),(5,5),(5,6)):
        H=grid(w,h)
        for ind in (False,True):
            st,D=solve(H,ind)
            if st==0:assert len(D)==2*len(H)+1
    for n in (4,5,6):
        H=grid(n,n)-{(i,i) for i in range(1,n-1)}
        for ind in (False,True):
            st,D=solve(H,ind)
            if st==0:assert len(D)==2*len(H)+2
    # A real negative control: route exists in full 3x5 but +1 is not sufficient.
    H=grid(3,5);assert path(H,3,5)
    st,D=solve(H,False)
    assert st==0 and len(D)==32
    print("PATH_NOT_SUFFICIENT full3x5",len(D),flush=True)
    # For each of all 512 coarse 3x3 masks, test local top run certificate.
    for bits in range(512):
        H={p for i,p in enumerate(product(range(3),repeat=2)) if bits>>i&1}
        todo=set(H)
        while todo:
            c={todo.pop()};q=list(c)
            for x,y in q:
                for dx,dy in DIRS[1:]:
                    p=(x+dx,y+dy)
                    if p in todo:todo.remove(p);c.add(p);q.append(p)
            y=min(b for a,b in c);a=min(a for a,b in c if b==y);b=a
            while (b+1,y) in c:b+=1
            assert (a-1,y) not in c and (b+1,y) not in c
            V=fine(c);P={v for v in V if port(v)}
            A={(3*x+1,3*y) for x in range(a,b+1)}|{(3*a,3*y+1),(3*b+2,3*y+1)}
            E={(3*x+1,3*y) for x in range(a,b+1)}|{(u,3*y+1) for x in range(a,b) for u in (3*x+2,3*x+3)}
            assert A<=P and E<=P and all(len(nb(v,V)&P)==1 for v in A)
            count["component_run_certificates"]+=1
    print("FRONTIER_EXTENSIONS_PASS",json.dumps(dict(count),sort_keys=True),flush=True)


def solve_two_sat(n,clauses):
    """Exact implication graph; signed variable literals numbered 1..n."""
    import networkx as nx
    g=nx.DiGraph()
    g.add_nodes_from(k for i in range(1,n+1) for k in (i,-i))
    for clause in clauses:
        if not clause:return None
        a=clause[0];b=clause[-1]
        assert len(clause)<=2 and 0<abs(a)<=n and 0<abs(b)<=n
        g.add_edge(-a,b);g.add_edge(-b,a)
    c=nx.condensation(g)
    m=c.graph["mapping"]
    if any(m[i]==m[-i] for i in range(1,n+1)):return None
    rank={v:i for i,v in enumerate(nx.topological_sort(c))}
    ans={i:rank[m[i]]>rank[m[-i]] for i in range(1,n+1)}
    assert all(any(ans[abs(v)]==(v>0) for v in cl) for cl in clauses)
    return ans

def plus_one_decision(H,w,h,independent=False,node_limit=100000):
    """Complete finite CSP + 2SAT reduction for framed +1. UNKNOWN on budget."""
    H=set(H)
    assert w>=3 and h>=3 and H<={(x,y) for x in range(w) for y in range(h)}
    assert {(x,y) for x in range(w) for y in range(h) if x in (0,w-1) or y in (0,h-1)}<=H
    # directions N,E,S,W; corners NW,NE,SE,SW
    dirs=((0,-1),(1,0),(0,1),(-1,0))
    cs=((0,0),(2,0),(2,2),(0,2))
    ps=((1,0),(2,1),(1,2),(0,1))
    states=(0,1,2,4,8,5,10)
    z=lambda s,d: int(not s&((1<<d)|(1<<((d+1)%4))))
    fine=lambda p,a:(3*p[0]+a[0],3*p[1]+a[1])
    adj={(p,d):(p[0]+dx,p[1]+dy) for p in H for d,(dx,dy) in enumerate(dirs)}
    edges=[(p,d,q,(d+2)%4) for (p,d),q in adj.items() if q in H and p<q]
    neighbors={p:[] for p in H}
    for p,d,q,e in edges:neighbors[p].append((d,q,e));neighbors[q].append((e,p,d))
    def compatible(s,d,t,e):
        if z(s,d)!=z(t,e):return False
        if independent:
            # face corner ordering is reversed across an interface
            if (s>>d&1 and t>>((e+1)%4)&1) or (s>>((d+1)%4)&1 and t>>e&1):return False
        return True
    visited=0;leaves=0;limit=False
    V={fine(p,a) for p in H for a in OFF}
    def orient(assignment,stubs):
        C={fine(p,cs[i]) for p,s in assignment.items() for i in range(4) if s>>i&1}
        chosen={fine(p,ps[d]) for p,d in stubs}
        lit={}
        n=0
        for p,d,q,e in edges:
            if z(assignment[p],d):
                n+=1;lit[p,d]=n;lit[q,e]=-n
        clauses=[]
        for p in H:
            for i,a in enumerate(cs):
                v=fine(p,a)
                if nb(v,V)&C:continue
                ports=((p,i),(p,(i-1)%4))
                if any(k in stubs for k in ports):continue
                clauses.append([lit[k] for k in ports if k in lit])
        ans=solve_two_sat(n,clauses)
        if ans is None:return None
        D=C|chosen|{fine(p,ps[d]) for (p,d),k in lit.items() if ans[abs(k)]==(k>0)}
        assert len(D)==2*len(H)+1 and D<=V and all(nb(v,V)&D for v in V)
        if independent:assert all(nb(v,V)&D=={v} for v in D)
        return D
    def propagate(dom):
        todo=[(p,d,q,e) for p,ns in neighbors.items() for d,q,e in ns]
        while todo:
            p,d,q,e=todo.pop()
            ds={s for s in dom[p] if any(compatible(s,d,t,e) for t in dom[q])}
            if not ds:return False
            if ds!=dom[p]:
                dom[p]=ds
                todo.extend((r,f,p,g) for g,r,f in neighbors[p] if r!=q)
        return True
    def search(dom,stubs):
        nonlocal visited,leaves,limit
        if visited>=node_limit:limit=True;return None
        visited+=1
        if not propagate(dom):return None
        p=min(dom,key=lambda p:(len(dom[p]) if len(dom[p])>1 else 8,p))
        if len(dom[p])==1:
            leaves+=1;return orient({p:next(iter(s)) for p,s in dom.items()},stubs)
        for s in sorted(dom[p]):
            child=dom.copy();child[p]={s}
            D=search(child,stubs)
            if D is not None:return D
            if limit:return None
        return None
    pairs=((((0,0),(0,3)),((w-1,h-1),(1,2))),(((w-1,0),(0,1)),((0,h-1),(2,3))))
    for (p,pdirs),(q,qdirs) in pairs:
        for d,e in product(pdirs,qdirs):
            stubs={(p,d),(q,e)}
            dom={p:{s for s in states if all(adj[p,d] in H or z(s,d)==int((p,d) in stubs) for d in range(4))} for p in H}
            if any(not x for x in dom.values()):continue
            D=search(dom,stubs)
            if D is not None:return "SAT",D,visited,leaves
            if limit:return "UNKNOWN",None,visited,leaves
    return "UNSAT",None,visited,leaves

def reduction_regression():
    import random,json
    from collections import Counter
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import csr_matrix,vstack
    rng=random.Random(291775);cnt=Counter()
    for _ in range(1024):
        n=rng.randint(1,6)
        clauses=[tuple(rng.choice((-1,1))*rng.randint(1,n) for j in range(rng.randint(0,2))) for i in range(rng.randint(0,16))]
        brute=any(all(any(bits[abs(v)-1]==(v>0) for v in c) for c in clauses) for bits in product((False,True),repeat=n))
        assert (solve_two_sat(n,clauses) is not None)==brute
        cnt["2sat_brute_checks"]+=1
    for w,h in ((4,4),(3,5),(3,3),(3,4)):
        grid=set(product(range(w),range(h)))
        F={p for p in grid if p[0] in (0,w-1) or p[1] in (0,h-1)}
        I=sorted(grid-F)
        for b in range(1<<len(I)):
            H=F|{p for i,p in enumerate(I) if b>>i&1}
            V=sorted((3*x+a,3*y+c) for x,y in H for a,c in OFF);S=set(V);ix={v:i for i,v in enumerate(V)}
            N=len(V);pairs=[(i,ix[q]) for i,v in enumerate(V) for q in nb(v,S)]
            rr,cc=zip(*pairs);M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N))
            for ind in (False,True):
                mat=M;lo=np.ones(N);hi=np.full(N,np.inf)
                if ind:
                    E=[(i,j) for i,j in pairs if i<j]
                    edge=csr_matrix((np.ones(2*len(E)),([i for i in range(len(E)) for _ in range(2)],[j for e in E for j in e])),shape=(len(E),N))
                    mat=vstack([mat,edge]);lo=np.r_[lo,np.zeros(len(E))];hi=np.r_[hi,np.ones(len(E))]
                mat=vstack([mat,csr_matrix(np.ones((1,N)))])
                lo=np.r_[lo,0];hi=np.r_[hi,2*len(H)+1]
                res=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={"time_limit":2})
                st,D,n,l=plus_one_decision(H,w,h,ind)
                cnt["nodes"]+=n;cnt["leaves"]+=l;cnt["reduced_"+st]+=1
                if res.status in (0,2) and st!="UNKNOWN":
                    assert (st=="SAT")== (res.status==0),(w,h,b,ind,st,res.status)
                    cnt["exact_comparisons"]+=1
                else:cnt["inconclusive"]+=1
                print("REDUCED",w,h,b,ind,st,"MILP",res.status,"nodes",n,"orientations",l,flush=True)
    assert plus_one_decision(set(product(range(3),repeat=2)),3,3,node_limit=0)[0]=="UNKNOWN"
    print("REDUCTION_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)


def independent_plus_one_paths(H,w,h,materialize=False,*,extrema_policy="both"):
    """Construct staircase +1 witnesses for framed masks with unique extrema in both orientations.
    Nonempty interval is equivalent to +1 feasibility (ordinary or independent) on this domain.
    Count is exact for full rectangles at +1; for masks with holes it counts this family only,
    not necessarily all independent optima. O(B) recognition; optional O(B * count) listing.
    F modes: "raw" returns necessary intervals only (no witnesses); "good" constructs
    only in orientations with unique extrema. Default "both" retains strict C."""
    H=set(H)
    assert w>=3 and h>=3 and all(0<=x<w and 0<=y<h for x,y in H)
    assert ({(x,y) for x in range(w) for y in (0,h-1)}|{(x,y) for x in (0,w-1) for y in range(h)})<=H
    def extrema(H):
        return tuple(sum((x-d,y) not in H and (x,y-d) not in H for x,y in H) for d in (1,-1))
    assert extrema_policy in ("both","raw","good")
    assert extrema_policy!="raw" or not materialize
    if extrema_policy=="both":
        assert extrema(H)==extrema({(w-1-x,y) for x,y in H})==(1,1)
    N,E,S,W=0,1,2,3
    offsets=((1,0),(2,1),(1,2),(0,1))
    dirs=((0,-1),(1,0),(0,1),(-1,0))
    def move(p,d):
        dx,dy=dirs[d];return p[0]+dx,p[1]+dy
    def fine(p,a):return 3*p[0]+a[0],3*p[1]+a[1]
    def transform(D,flip,swap):
        if swap:D={(y,x) for x,y in D}
        if flip:D={(3*w-1-x,y) for x,y in D}
        return D
    result=[];witnesses=[]
    for flip,swap in product((False,True),repeat=2):
        Q={(w-1-x,y) if flip else (x,y) for x,y in H}
        Wd,Hd=w,h
        if swap:Q={(y,x) for x,y in Q};Wd,Hd=h,w
        if extrema_policy=="good" and extrema(Q)!=(1,1):continue
        # Normalize to TL west stub, first move south, then east.
        if Hd not in (Wd,Wd+1):continue
        path=[(0,0)];pred=[W];succ=[];d=S
        while path[-1]!=(Wd-1,Hd-1):
            q=move(path[-1],d)
            if q not in Q:break
            succ.append(d);path.append(q);pred.append((d+2)%4);d=E if d==S else S
        if path[-1]!=(Wd-1,Hd-1):continue
        succ.append(d)
        assert len(path)==Wd+Hd-1
        lo,hi=0,len(path)-1
        for j,p in enumerate(path):
            # A (incoming W, outgoing S): north support for NW, east support for SE.
            # B (incoming N, outgoing E): west support for NW, south support for SE.
            before,after=(N,E) if pred[j]==W else (W,S)
            if move(p,before) not in Q:lo=max(lo,j)
            if move(p,after) not in Q:hi=min(hi,j)
        if lo>hi:continue
        result.append({"flip_x":flip,"swap":swap,"length":len(path),"sink_lo":lo,"sink_hi":hi,"count":hi-lo+1})
        if materialize:
            P=set(path)
            C={fine(p,a) for p in Q-P for a in ((2,0),(0,2))}
            C|={fine(p,(2,0) if pred[j]==W else (0,2)) for j,p in enumerate(path)}
            V={fine(p,a) for p in Q for a in OFF}
            for k in range(lo,hi+1):
                D=C|{fine(p,offsets[pred[j]]) for j,p in enumerate(path) if j<=k}
                D|={fine(p,offsets[succ[j]]) for j,p in enumerate(path) if j>=k}
                assert D<=V and len(D)==2*len(Q)+1
                assert all(nb(v,V)&D for v in V) and all(nb(v,V)&D=={v} for v in D)
                witnesses.append(frozenset(transform(D,flip,swap)))
    count=sum(r["count"] for r in result)
    assert not materialize or len(set(witnesses))==len(witnesses)==count
    return count,result,witnesses

def independent_classification_regression():
    import random,json
    from collections import Counter
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import csr_matrix,vstack
    cnt=Counter()
    def frame(w,h):
        return {(x,y) for x in range(w) for y in range(h) if x in (0,w-1) or y in (0,h-1)}
    def ext(H,w):
        def e(Q):return tuple(sum((x-d,y) not in Q and (x,y-d) not in Q for x,y in Q) for d in (1,-1))
        return e(H)==e({(w-1-x,y) for x,y in H})==(1,1)
    def direct(H,limit=3):
        V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF);S=set(V);ix={p:i for i,p in enumerate(V)};N=len(V)
        pairs=[(i,ix[q]) for i,v in enumerate(V) for q in nb(v,S)];rr,cc=zip(*pairs)
        M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N))
        edges=[(i,j) for i,j in pairs if i<j]
        E=csr_matrix((np.ones(2*len(edges)),([i for i in range(len(edges)) for _ in range(2)],[j for e in edges for j in e])),shape=(len(edges),N))
        k=2*len(H)+1;mat=vstack([M,E,csr_matrix(np.ones((1,N)))])
        lo=np.r_[np.ones(N),np.zeros(len(edges)),k];hi=np.r_[np.full(N,np.inf),np.ones(len(edges)),k]
        found=set()
        while True:
            res=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={"time_limit":limit})
            cnt["enumeration_milp_calls"]+=1
            if res.status!=0:return res.status,found
            D=frozenset(p for p,t in zip(V,res.x) if t>.5)
            assert D not in found and len(D)==k and all(nb(v,S)&D for v in S) and all(nb(v,S)&D=={v} for v in D)
            found.add(D)
            b=np.array([p in D for p in V],float);mat=vstack([mat,csr_matrix(b.reshape(1,-1))]);lo=np.r_[lo,0];hi=np.r_[hi,k-1]
    for w,h in ((3,3),(3,4),(4,3),(4,4),(4,5),(3,5),(4,6)):
        H=set(product(range(w),range(h)));n,paths,ws=independent_plus_one_paths(H,w,h,True)
        expected=(4 if w==h else 2)*(w+h-3) if abs(w-h)<=1 else 0
        assert n==expected
        st,found=direct(H)
        assert found<=set(ws)
        if st==2:
            assert found==set(ws);cnt["exact_full_count_comparisons"]+=1
        else:cnt["enumeration_inconclusive"]+=1
        print("FULL_COUNT",w,h,"formula",n,"enumerated",len(found),"terminal_status",st,flush=True)
    # Every framed mask in small rectangles, for all masks satisfying the stated extrema domain.
    for w,h in ((3,3),(3,4),(3,5),(4,4),(4,5),(5,5)):
        F=frame(w,h);I=sorted(set(product(range(w),range(h)))-F)
        for b in range(1<<len(I)):
            H=F|{p for i,p in enumerate(I) if b>>i&1}
            if not ext(H,w):continue
            n,paths,ws=independent_plus_one_paths(H,w,h,True)
            cnt["eligible_masks"]+=1;cnt["independent_witnesses"]+=n
            # Existing independent exact CSP is an independent decision oracle.
            st,D,nodes,leaves=plus_one_decision(H,w,h,True,node_limit=20000)
            if st!="UNKNOWN":assert (st=="SAT")==bool(n);cnt["exact_csp_comparisons"]+=1
            else:cnt["csp_inconclusive"]+=1
    rng=random.Random(291775)
    for w in range(3,31):
        for h in (w,w+1,w+2):
            for _ in range(4):
                H=set(product(range(w),range(h)))-{(x,y) for x in range(1,w-1,2) for y in range(1,h-1,2) if rng.random()<.20}
                assert ext(H,w)
                n,paths,ws=independent_plus_one_paths(H,w,h,False)
                assert n>=0 and (abs(w-h)<=1 or n==0)
                cnt["large_mask_classifications"]+=1
    # Enumerate all small framed masks 3x3,3x4,4x4 that satisfy extrema.
    # A terminal infeasible direct MILP after blockers checks all exact solutions, not only minima.
    for w,h in ((3,3),(3,4),(4,4)):
        F=frame(w,h);I=sorted(set(product(range(w),range(h)))-F)
        for b in range(1<<len(I)):
            H=F|{p for j,p in enumerate(I) if b>>j&1}
            if not ext(H,w) or len(H)==w*h:continue
            n,paths,ws=independent_plus_one_paths(H,w,h,True)
            st,found=direct(H)
            assert found<=set(ws)
            if st==2:assert found==set(ws);cnt["exact_hole_count_comparisons"]+=1
            else:cnt["enumeration_inconclusive"]+=1
    print("INDEPENDENT_CLASSIFICATION_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)


def framed_optimum(H,w,h):
    """Exact ordinary AND independent optimum for the unique-extrema domain.
    A +1 ordinary cover forces a monotone staircase and feasible sink interval;
    these also suffice for an independent witness. Otherwise base cover has +2.
    The count is the number of constructed staircase witnesses, exact for independent +1 on full rectangles only.
    Counting all ordinary optima, all hole-mask optima and +2 independent optima is not asserted."""
    count,paths,_=independent_plus_one_paths(H,w,h,False)
    return 2*len(H)+(1 if count else 2),count,paths

def ordinary_classification_regression():
    import random,json
    from collections import Counter
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import csr_matrix,vstack
    cnt=Counter()
    # All 12 binary variables in the 2x2 intersection, including the four corners.
    # Negative control: relaxing the edge capacity must admit a three-active pattern.
    counterexample=None
    for a,b,c,d,p,q,r,s,t,u,v,z in product((0,1),repeat=12):
        edge=(p+q,r+s,t+u,v+z)
        if sum(e>0 for e in edge)!=3:continue
        if any(e and (x or y) for e,x,y in zip(edge,(a,b,c,d),(b,c,d,a))):continue
        if not all((a+b+d+p+z,b+a+c+q+r,c+b+d+s+t,d+c+a+u+v)):continue
        assert max(edge)>1
        counterexample=(a,b,c,d,p,q,r,s,t,u,v,z)
        cnt["relaxed_three_edge_counterexamples"]+=1
    assert counterexample is not None
    cnt["local_binary_assignments"]=4096
    def ext(H,w):
        def e(Q):return tuple(sum((x-d,y) not in Q and (x,y-d) not in Q for x,y in Q) for d in (1,-1))
        return e(H)==e({(w-1-x,y) for x,y in H})==(1,1)
    def direct(H):
        V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF);S=set(V);ix={p:i for i,p in enumerate(V)};N=len(V)
        rr,cc=zip(*[(i,ix[q]) for i,v in enumerate(V) for q in nb(v,S)])
        M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N))
        res=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(
            vstack([M,csr_matrix(np.ones((1,N)))]),np.r_[np.ones(N),0],np.r_[np.full(N,np.inf),2*len(H)+1]),options={"time_limit":2})
        if res.x is not None:
            D={p for p,z in zip(V,res.x) if z>.5}
            assert len(D)<=2*len(H)+1 and all(nb(v,S)&D for v in S)
            return True
        return False if res.status==2 else None
    rng=random.Random(291775);cases=[]
    for w,h in ((3,3),(3,4),(3,5),(4,4),(4,5),(5,5),(3,6),(4,6),(5,7)):
        G=set(product(range(w),range(h)))
        F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
        I=sorted(G-F)
        masks=[F|{p for i,p in enumerate(I) if b>>i&1} for b in range(1<<len(I))] if len(I)<=6 else [G]+[G-{p for p in I if rng.random()<.23} for _ in range(48)]
        eligible=list({frozenset(H) for H in masks if ext(H,w)})
        # Small exhaustive set, bounded larger sample, deterministic order.
        eligible=sorted(eligible,key=lambda Q:sorted(Q))
        if len(I)>6:eligible=eligible[:16]
        for H in eligible:cases.append((set(H),w,h))
    for H,w,h in cases:
        optimum,n,_=framed_optimum(H,w,h)
        assert optimum in (2*len(H)+1,2*len(H)+2)
        result=direct(H)
        if result is not None:
            assert result==bool(n),(w,h,H,optimum,result)
            cnt["ordinary_milp_comparisons"]+=1
        else:cnt["ordinary_milp_unknown"]+=1
        cnt["predicted_plus_one" if n else "predicted_plus_two"]+=1
    print("ORDINARY_CLASSIFICATION_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)


def row_frontier_count(rows,independent=False):
    """Exact (minimum, multiplicity, transitions) for a finite induced grid.
    State (selected last row, still undominated last-row bits). For identical
    states, higher costs are dominated; equal costs add multiplicities.
    Uses original fine graph, no port assumptions, no solver status."""
    def submasks(row):
        cur=row
        while True:
            yield cur
            if cur==0:return
            cur=(cur-1)&row
    states={(0,0):(0,1)};transitions=0
    for i,row in enumerate(rows):
        nextrow=rows[i+1] if i+1<len(rows) else 0
        candidates=[(cur,cur.bit_count(),cur|(cur<<1)|(cur>>1)) for cur in submasks(row) if not independent or not cur&(cur<<1)]
        nxt={}
        for (prev,need),(cost,ways) in states.items():
            for cur,size,local in candidates:
                if need&~cur or (independent and prev&cur):continue
                unmet=row&~(local|prev)
                if unmet&~nextrow:continue
                key=(cur,unmet);val=cost+size
                old=nxt.get(key)
                if old is None or val<old[0]:nxt[key]=(val,ways)
                elif val==old[0]:nxt[key]=(val,old[1]+ways)
                transitions+=1
        states=nxt
    assert states and all(need==0 for prev,need in states)
    best=min(v[0] for v in states.values())
    return best,sum(c for k,c in states.values() if k==best),transitions

def exact_count_regression():
    """Finite state + independent exhaustive oracle;
    equal-key merging must preserve ALL multiplicities."""
    import json
    from collections import Counter
    cnt=Counter()
    for shape in range(512):
        rows=[(shape>>(3*i))&7 for i in range(3)]
        V=[(x,y) for y,row in enumerate(rows) for x in range(3) if row>>x&1]
        N=len(V)
        hood=[sum(1<<j for j,(u,v) in enumerate(V) if abs(x-u)+abs(y-v)<=1) for x,y in V]
        best=[N+1,N+1];ways=[0,0]
        for mask in range(1<<N):
            cnt["brute_subsets"]+=1
            if not all(mask&n for n in hood):continue
            k=mask.bit_count()
            for ind in (0,1):
                if ind and any((mask&n).bit_count()!=1 for j,n in enumerate(hood) if mask>>j&1):continue
                if k<best[ind]:best[ind]=k;ways[ind]=1
                elif k==best[ind]:ways[ind]+=1
        for ind in (0,1):
            m,c,t=row_frontier_count(rows,bool(ind))
            assert (m,c)==(best[ind],ways[ind]),(shape,ind,m,c,best,ways)
            cnt["oracle_comparisons"]+=1
    def rows_for(H,w,h):
        rows=[0]*(3*h)
        for x,y in H:
            for a,b in OFF:rows[3*y+b]|=1<<(3*x+a)
        return rows
    for w,h in ((1,1),(2,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8)):
        H=set(product(range(w),range(h)))
        for ind in (False,True):
            m,c,t=row_frontier_count(rows_for(H,w,h),ind)
            if w>=3:assert m==2*w*h+(1 if abs(w-h)<=1 else 2)
            if ind and (w,h) in ((3,3),(3,4)):assert c=={(3,3):12,(3,4):8}[w,h]
            if w==h==1:assert (m,c)==(3,8)
            if (w,h) in ((2,2),(3,3)):
                q,d,_=row_frontier_count(rows_for({(y,x) for x,y in H},h,w),ind)
                assert (q,d)==(m,c)
                cnt["transpose_comparisons"]+=1
            print("EXACT_COUNT",w,h,"independent",ind,"minimum",m,"count",c,"transitions",t,flush=True)
            cnt["rectangle_counts"]+=1
    for w,h in ((3,3),(3,4),(3,5)):
        full=set(product(range(w),range(h)))
        inner=[(1,y) for y in range(1,h-1)]
        for mask in range(1,1<<len(inner)):
            H=full-{p for j,p in enumerate(inner) if mask>>j&1}
            for ind in (False,True):
                m,c,t=row_frontier_count(rows_for(H,w,h),ind)
                opt,n,_=framed_optimum(H,w,h)
                assert m==opt
                if ind and m==2*len(H)+1:assert c>=n
                print("HOLE_COUNT",w,h,mask,"independent",ind,"minimum",m,"count",c,flush=True)
                cnt["hole_counts"]+=1
    print("EXACT_COUNT_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)


def strip_count_regression():
    """Periodic strip DP, exact integers, complete frontier not just terminal value.
    A repeat of normalized cost AND multiplicity vector proves indefinite repetition.
    A repeat of costs alone only establishes a fixed linear count transfer."""
    import json
    width=9;full=(1<<width)-1
    mid=full ^ sum(1<<x for x in range(1,width,3))
    def candidates(row,ind):
        return [(m,m.bit_count(),m|(m<<1)|(m>>1)) for m in range(1<<width)
                if m&~row==0 and (not ind or not m&(m<<1))]
    for ind in (True,False):
        states={(0,0):(0,1)}
        phase=[(full,mid),(mid,full),(full,full)]
        choices=[candidates(row,ind) for row,_ in phase]
        hist={};costhist={};last=None;repeat=None;costrepeat=None
        for height in range(1,33 if ind else 17):
            for (row,nextrow),opts in zip(phase,choices):
                nxt={}
                for (prev,need),(cost,ways) in states.items():
                    for cur,size,local in opts:
                        if need&~cur or (ind and prev&cur):continue
                        unmet=row&~(local|prev)
                        if unmet&~nextrow:continue
                        key=(cur,unmet);val=cost+size
                        old=nxt.get(key)
                        if old is None or val<old[0]:nxt[key]=(val,ways)
                        elif val==old[0]:nxt[key]=(val,old[1]+ways)
                states=nxt
            terminal=[(k,c) for (p,n),(k,c) in states.items() if n==0]
            best=min(k for k,c in terminal);count=sum(c for k,c in terminal if k==best)
            if height>=3:assert best==6*height+(1 if height<=4 else 2)
            if height in (3,4,5,6,7,8):
                assert count==({3:12,4:8,5:1060,6:1152,7:1152,8:1152} if ind else
                    {3:12,4:8,5:5774,6:7036,7:7226,8:7130})[height]
            key=tuple(sorted((p,n,k-6*height,c) for (p,n),(k,c) in states.items()))
            costkey=tuple((p,n,k) for p,n,k,c in key)
            if costrepeat is None and costkey in costhist:costrepeat=(costhist[costkey],height)
            if key in hist:
                repeat=(hist[key],height)
            print("STRIP",ind,height,best,count,len(states),"cost_repeat",costrepeat,"full_repeat",repeat,flush=True)
            if repeat:break
            hist[key]=height;costhist[costkey]=height
        expected=(7,8) if ind else (9,10)
        assert repeat==expected, (ind,repeat,expected)
        # Terminal optimum can be checked without the normalized fixed-point rule.
        for height in (expected[0],expected[1],expected[1]+1):
            rows=[full,mid,full]*height
            k,c,_=row_frontier_count(rows,ind)
            assert (k,c)==(6*height+2,1152 if ind else 7098),(ind,height,k,c)
        # One missing vertex changes the transition system; the rectangle theorem
        # must not be used as a universal theorem for arbitrary periodic masks.
        print("STRIP_RESULT",json.dumps({"independent":ind,"cost_repeat":costrepeat,"full_repeat":repeat,"direct_terminal_checks":3},sort_keys=True),flush=True)


def strip_certificate_regression(coarse_width=3):
    """Independent two-pass verification of E: shortest costs then tight-edge path counts.
    Explicit row-cell neighborhoods; no calls to the simultaneous min/count DP.
    Full integer vector equality is checked, and certificate vectors are emitted."""
    import json
    from itertools import combinations
    width=3*coarse_width
    allcols=tuple(range(width))
    mids=tuple(x for x in allcols if x%3!=1)
    phase=(allcols,mids,allcols)
    def mask(xs):return sum(2**x for x in xs)
    cases={
        1:((True,4,5,18,10),(False,4,5,98,13)),
        2:((True,5,6,128,55),(False,7,8,992,139)),
        3:((True,7,8,1152,325),(False,9,10,7098,1490)),
    }[coarse_width]
    for ind,first,last,expected,expected_states in cases:
        options=[]
        for cols in phase:
            opts=[]
            for size in range(len(cols)+1):
                for xs in combinations(cols,size):
                    if ind and any(b-a==1 for a,b in zip(xs,xs[1:])):continue
                    selected=mask(xs)
                    missed=mask(x for x in cols if not any(abs(x-y)<=1 for y in xs))
                    opts.append((selected,missed,size))
            options.append(opts)
        cost={(0,0):0};count={(0,0):1};history={}
        for height in range(1,last+1):
            for i,opts in enumerate(options):
                nextrow=mask(phase[(i+1)%3])
                def edges():
                    for (prev,need),oldcost in cost.items():
                        for cur,missed,size in opts:
                            if need&cur!=need:continue
                            if ind and prev&cur:continue
                            missing=missed&~prev
                            if missing&~nextrow:continue
                            yield (prev,need),(cur,missing),oldcost+size
                newcost={}
                for source,target,c in edges():
                    if target not in newcost or c<newcost[target]:
                        newcost[target]=c
                newcount=dict.fromkeys(newcost,0)
                for source,target,c in edges():
                    if c==newcost[target]:newcount[target]+=count[source]
                assert set(newcount)==set(newcost) and min(newcount.values())>0
                cost,count=newcost,newcount
            best=min(c for (p,n),c in cost.items() if n==0)
            total=sum(count[s] for s,c in cost.items() if s[1]==0 and c==best)
            vector=tuple(sorted((p,n,c-2*coarse_width*height,count[p,n]) for (p,n),c in cost.items()))
            history[height]=vector
            print("TWO_PASS",coarse_width,ind,height,best,total,len(vector),flush=True)
            if height>=first:assert (best,total)==(2*coarse_width*height+2,expected)
            if coarse_width==3 and ind and height==6:assert (best,total)==(38,1152)
            if coarse_width==1:
                assert best==({1:3,2:6}.get(height,2*height+2))
            if coarse_width==2:
                assert best==({1:6,2:9,3:13}.get(height,4*height+2))
        assert history[first]==history[last]
        vector=history[last]
        assert len(vector)==expected_states
        # Negative control: costs alone do not certify the count vector.
        mutated=((vector[0][0],vector[0][1],vector[0][2],vector[0][3]+1),)+vector[1:]
        assert mutated!=history[first]
        assert tuple(v[:3] for v in mutated)==tuple(v[:3] for v in history[first])
        print("FIXED_VECTOR",json.dumps({"width":coarse_width,"independent":ind,"first":first,"last":last,
              "count":expected,"state":vector},separators=(",",":")),flush=True)
    print("STRIP_CERTIFICATE_PASS independent two-pass exact vectors; two mutation controls",flush=True)


def framed_residual_bounds(H,w,h):
    """F: proved bounds, with strict C domain preserved. Never claim equality
    when a raw threshold succeeds only in an orientation with extra extrema."""
    H=set(H)
    def extrema(Q):
        return sum((x-d,y) not in Q and (x,y-d) not in Q for x,y in Q for d in (1,-1))
    ext=(extrema(H),extrema({(w-1-x,y) for x,y in H}))
    raw,raw_paths,_=independent_plus_one_paths(H,w,h,False,extrema_policy="raw")
    good,good_paths,_=independent_plus_one_paths(H,w,h,False,extrema_policy="good")
    lower=2*len(H)+(1 if raw else 2)
    upper=2*len(H)+(1 if good else min(ext))
    assert lower<=upper
    return lower,upper,ext,raw_paths,good_paths

def residual_classification_regression():
    """Admit only inputs outside C; first apply proved F bounds.
    Search actual unresolved +1 feasibility via existing exact reduced solver."""
    from collections import Counter
    import json
    totals=Counter();unresolved=[];examples={}
    for w,h in ((4,4),(4,5),(5,5),(5,6),(5,7),(6,6)):
        G=set(product(range(w),range(h)))
        F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
        I=sorted(G-F)
        cnt=Counter()
        for bits in range(1<<len(I)):
            H=F|{p for j,p in enumerate(I) if bits>>j&1}
            lo,hi,ext,raw,good=framed_residual_bounds(H,w,h)
            cnt["all_masks"]+=1
            if ext==(2,2):
                assert lo==hi
                cnt["old_C"]+=1
                continue
            cnt["outside_C"]+=1
            if lo==hi:
                cnt["new_exact"]+=1
                typ="plus_one" if good else "plus_two"
                cnt[typ]+=1
                if typ not in examples:
                    examples[typ]=(w,h,sorted(G-H),lo,ext)
                    if good:
                        n,_,ws=independent_plus_one_paths(H,w,h,True,extrema_policy="good")
                        assert n==len(ws) and n>0
            else:
                cnt["remaining"]+=1
                if raw:
                    cnt["remaining_raw_plus_one"]+=1
                    # Test smallest distinct residual shapes; no false inference from a timeout.
                    if len(unresolved)<12:unresolved.append((w,h,H,lo,hi,ext))
        totals.update(cnt)
        print("F_MASKS",w,h,json.dumps(dict(cnt),sort_keys=True),flush=True)
    assert totals["new_exact"]>0
    for w,h,H,lo,hi,ext in unresolved:
        assert ext!=(2,2) and lo<hi
        for ind in (True,False):
            st,D,visited,leaves=plus_one_decision(H,w,h,ind,node_limit=5000)
            totals["residual_"+str(ind)+"_"+st]+=1
            if st=="SAT":
                V={(3*x+a,3*y+b) for x,y in H for a,b in OFF}
                assert D<=V and len(D)==2*len(H)+1 and all(nb(v,V)&D for v in V)
                if ind:assert all(nb(v,V)&D=={v} for v in D)
            print("F_RESIDUAL",w,h,"holes",sorted(set(product(range(w),range(h)))-H),"ext",ext,
                  "bounds",lo,hi,"independent",ind,st,"nodes",visited,flush=True)
    print("F_EXAMPLES",json.dumps(examples,sort_keys=True),flush=True)
    print("F_RESIDUAL_PASS",json.dumps(dict(totals),sort_keys=True),flush=True)


def leaf_control():
    """Connected framed counterexample to sufficiency of raw staircase criterion."""
    w=h=9
    H=set(product(range(w),range(h)))-{(6,1),(5,2),(7,2)}
    lo,hi,ext,raw,good=framed_residual_bounds(H,w,h)
    assert raw and not good and lo==2*len(H)+1
    # Prove the premise of the Lean leaf obstruction on the original mask.
    x,y=6,2
    assert (x,y) in H and 0<x<w-1 and 0<y<h-1
    assert all(p not in H for p in ((x,y-1),(x-1,y),(x+1,y)))
    assert (x,y+1) in H
    seen={(0,0)};stack=[(0,0)]
    while stack:
        a,b=stack.pop()
        for q in ((a-1,b),(a+1,b),(a,b-1),(a,b+1)):
            if q in H and q not in seen:seen.add(q);stack.append(q)
    assert seen==H
    assert 2*len(H)+2<=hi
    print("LEAF_COUNTEREXAMPLE_PASS","connected",len(H),"raw_thresholds",len(raw),
          "extrema",ext,"old_lower",lo,"formal_leaf_lower",2*len(H)+2,"upper",hi,flush=True)


def coarse_components(H):
    remaining=set(H);out=[]
    while remaining:
        seed=min(remaining);remaining.remove(seed);Q={seed};stack=[seed]
        while stack:
            x,y=stack.pop()
            for q in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
                if q in remaining:remaining.remove(q);Q.add(q);stack.append(q)
        out.append(Q)
    return out

def exposed_runs(H):
    """Exact port supports of every fully exposed maximal coarse run.
    A witness is a chosen deficient port OR surplus at one of E's ports."""
    H=set(H);runs=[]
    def add(p,d):return p[0]+d[0],p[1]+d[1]
    def neg(d):return -d[0],-d[1]
    def fine(p,d):return 3*p[0]+1+d[0],3*p[1]+1+d[1]
    for t,n in (((1,0),(0,-1)),((0,1),(1,0)),((-1,0),(0,1)),((0,-1),(-1,0))):
        for p in sorted(H):
            if add(p,neg(t)) in H:continue
            run=[p]
            while add(run[-1],t) in H:run.append(add(run[-1],t))
            if any(add(q,n) in H for q in run):continue
            top={fine(q,n) for q in run}
            A=top|{fine(run[0],neg(t)),fine(run[-1],t)}
            E=top|{fine(q,t) for q in run[:-1]}|{fine(q,neg(t)) for q in run[1:]}
            runs.append((tuple(run),n,A,E))
    return runs

def run_packing_bound(H,verify=False):
    """Half-integral witness packing, exact capacity check, no LP rounding.
    Sum lambda <= A+E, 2|D|-4B=A+E, so lower 2B+ceil(sum lambda/2).
    Use componentwise rounding. Certificate is a list of (run,weight numerator)."""
    from collections import Counter
    H=set(H);runs=exposed_runs(H)
    if not H:return 0,[]
    best=(-1,None)
    bysmall=sorted(range(len(runs)),key=lambda i:(len(runs[i][2])+len(runs[i][3]),i))
    # Boundary runs are witnesses too. Allocate half to each full outer side first
    # as an alternate seed, preserving all unit port capacities.
    xs=[x for x,y in H];ys=[y for x,y in H]
    outer=[]
    for i,(rr,n,A,E) in enumerate(runs):
        side= min(ys) if n==(0,-1) else max(ys) if n==(0,1) else min(xs) if n==(-1,0) else max(xs)
        axis=1 if n[0]==0 else 0
        length=max(xs)-min(xs)+1 if axis==1 else max(ys)-min(ys)+1
        if len(rr)==length and all(p[axis]==side for p in rr):outer.append(i)
    for seed,order in (([],bysmall),([],list(reversed(bysmall))),(outer,bysmall)):
        a=Counter();e=Counter();weights=Counter()
        def put(i,w):
            _,_,A,E=runs[i]
            assert all(a[p]+w<=2 for p in A) and all(e[p]+w<=2 for p in E)
            weights[i]+=w
            for p in A:a[p]+=w
            for p in E:e[p]+=w
        for i in seed:
            _,_,A,E=runs[i]
            if all(a[p]<2 for p in A) and all(e[p]<2 for p in E):put(i,1)
        for i in order:
            _,_,A,E=runs[i]
            w=min([2-a[p] for p in A]+[2-e[p] for p in E])
            if w:put(i,w)
        total=sum(weights.values())
        if total>best[0]:best=(total,weights)
    weight,weights=best
    # Verify independently of the greedy allocation order.
    aa=Counter();ee=Counter()
    for i,w in weights.items():
        assert 0<w<=2
        for p in runs[i][2]:aa[p]+=w
        for p in runs[i][3]:ee[p]+=w
    assert max(aa.values(),default=0)<=2 and max(ee.values(),default=0)<=2
    if verify:
        V={(3*x+a,3*y+b) for x,y in H for a,b in OFF};P={p for p in V if port(p)}
        for rr,n,A,E in runs:
            assert A<=P and E<=P and all(len(nb(p,V)&P)==1 for p in A)
    return 2*len(H)+(weight+3)//4,[(runs[i][0],runs[i][1],w) for i,w in sorted(weights.items())]

def diagonal_witness(H,flip=False):
    Q={(-x,y) if flip else (x,y) for x,y in H}
    D={(3*x+a,3*y+b) for x,y in Q for a,b in ((2,0),(0,2))}
    D|={(3*x,3*y) for x,y in Q if (x-1,y) not in Q and (x,y-1) not in Q}
    D|={(3*x+2,3*y+2) for x,y in Q if (x+1,y) not in Q and (x,y+1) not in Q}
    return {(-x+2,y) for x,y in D} if flip else D

def packed_component_bounds(H,w,h,verify=False):
    """Independent component summation and exact exposed-run packing.
    All old F bounds remain active; no assertion of equality for open intervals."""
    oldlo,oldhi,ext,raw,good=framed_residual_bounds(H,w,h)
    outer={(x,y) for x,y in H if x in (0,w-1) or y in (0,h-1)}
    low=up=0;certs=[]
    for Q in coarse_components(H):
        l,certificate=run_packing_bound(Q,verify);l=max(l,2*len(Q)+1)
        u=min(len(diagonal_witness(Q,False)),len(diagonal_witness(Q,True)))
        if outer<=Q:
            a,b,_,_,_=framed_residual_bounds(Q,w,h);l=max(l,a);u=min(u,b)
        elif len(Q)==1:
            # C8: lower 3 by closed-neighborhood capacity; explicit independent 3-cover.
            x,y=next(iter(Q));V={(3*x+a,3*y+b) for a,b in OFF}
            D={(3*x,3*y),(3*x+2,3*y+1),(3*x,3*y+2)}
            assert D<=V and all(nb(v,V)&D for v in V) and all(nb(v,V)&D=={v} for v in D)
            l=max(l,3);u=min(u,3)
        else:
            # Exact narrow-component transfer, not a solver status.
            x0=min(x for x,y in Q);y0=min(y for x,y in Q)
            R={(x-x0,y-y0) for x,y in Q}
            W=max(x for x,y in R)+1;T=max(y for x,y in R)+1
            if T<W:R={(y,x) for x,y in R};W,T=T,W
            if W<=2:
                rows=[0]*(3*T)
                for x,y in R:
                    for a,b in OFF:rows[3*y+b]|=1<<(3*x+a)
                ordmin,_,_=row_frontier_count(rows,False)
                indmin,_,_=row_frontier_count(rows,True)
                l=max(l,ordmin);u=min(u,indmin)
        low+=l;up+=u
        certs.append((len(Q),l,u,certificate))
    lo=max(oldlo,low);hi=min(oldhi,up)
    assert lo<=hi
    return lo,hi,certs

def packing_regression():
    """Use only genuinely open old intervals for new exact classifications."""
    from collections import Counter
    import json
    totals=Counter();examples={}
    for w,h in ((4,4),(4,5),(5,5),(5,6),(6,6)):
        G=set(product(range(w),range(h)));F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
        I=sorted(G-F);cnt=Counter()
        # All masks through 5x6; deterministic stratified residual sample at 6x6.
        masks=range(1<<len(I)) if len(I)<=12 else range(0,1<<len(I),17)
        for bits in masks:
            H=F|{p for j,p in enumerate(I) if bits>>j&1}
            oldlo,oldhi,_,_,_=framed_residual_bounds(H,w,h)
            cnt["tested"]+=1
            if oldlo==oldhi:cnt["already_exact"]+=1;continue
            cnt["actual_residual"]+=1
            lo,hi,certs=packed_component_bounds(H,w,h,verify=True)
            if lo>oldlo:cnt["lower_improved"]+=1
            if hi<oldhi:cnt["upper_improved"]+=1
            if lo==hi:
                cnt["new_exact"]+=1
                typ="connected" if len(certs)==1 else "disconnected"
                cnt["new_exact_"+typ]+=1
                if typ not in examples:examples[typ]=(w,h,sorted(G-H),oldlo,oldhi,lo,certs)
            else:cnt["still_open"]+=1
        totals.update(cnt);print("PACKING",w,h,json.dumps(dict(cnt),sort_keys=True),flush=True)
    H=set(product(range(9),repeat=2))-{(6,1),(5,2),(7,2)}
    lo,hi,c=packed_component_bounds(H,9,9,verify=True)
    assert lo>=158
    print("PACKING_LEAF",lo,hi,flush=True)
    # Negative capacity control: doubling all selected weights on a single-block
    # component would overcharge at least one shared port.
    _,cert=run_packing_bound({(0,0)},True)
    rr=exposed_runs({(0,0)})
    from collections import Counter
    a=Counter()
    for run,n,w in cert:
        A=next(A for r,d,A,E in rr if r==run and d==n)
        for p in A:a[p]+=2*w
    assert max(a.values())>2
    print("PACKING_EXAMPLES",json.dumps(examples,sort_keys=True),flush=True)
    print("PACKING_PASS",json.dumps(dict(totals),sort_keys=True),flush=True)


def residual_witness_regression():
    """Try exact lower-budget independent witnesses on actual connected residuals.
    A found witness closes the analytic lower bound. Misses/timeouts prove nothing."""
    import json
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import csr_matrix,vstack
    from collections import Counter
    def witness(H,cap,seconds,fixed=None):
        V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF)
        S=set(V);idx={p:i for i,p in enumerate(V)};N=len(V)
        pairs=[(i,idx[q]) for i,p in enumerate(V) for q in nb(p,S)]
        rr,cc=zip(*pairs)
        M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(N,N))
        edges=[(i,j) for i,j in pairs if i<j]
        E=csr_matrix((np.ones(2*len(edges)),([i for i in range(len(edges)) for _ in range(2)],
                    [j for e in edges for j in e])),shape=(len(edges),N))
        mat=vstack([M,E,csr_matrix(np.ones((1,N)))])
        lb=np.zeros(N);ub=np.ones(N)
        if fixed:
            for p,z in fixed.items():lb[idx[p]]=ub[idx[p]]=z
        res=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(lb,ub),
            constraints=LinearConstraint(mat,np.r_[np.ones(N),np.zeros(len(edges)),0],
                np.r_[np.full(N,np.inf),np.ones(len(edges)),cap]),options={"time_limit":seconds})
        if res.x is None:return None,int(res.status)
        D={p for p,z in zip(V,res.x) if z>.5}
        assert D<=S and len(D)<=cap and all(nb(v,S)&D for v in S)
        assert all(nb(v,S)&D=={v} for v in D)
        if fixed:assert all((p in D)==bool(z) for p,z in fixed.items())
        return D,int(res.status)
    cnt=Counter();cases=[]
    for w,h in ((4,5),(5,5)):
        G=set(product(range(w),range(h)));F={p for p in G if p[0] in (0,w-1) or p[1] in (0,h-1)}
        I=sorted(G-F)
        local=[]
        for bits in range(1<<len(I)):
            H=F|{p for j,p in enumerate(I) if bits>>j&1}
            if len(coarse_components(H))!=1:continue
            lo,hi,_=packed_component_bounds(H,w,h)
            if lo<hi:local.append((w,h,H,lo,hi))
        # Keep all 4x5 residuals; for 5x5 choose the first eight distinct residuals
        # spread across the deterministic order. This is a pilot, not a census.
        if w==5 and len(local)>8:local=[local[i*(len(local)-1)//7] for i in range(8)]
        cases+=local
    for w,h,H,lo,hi in cases:
        D,status=witness(H,lo,1.5)
        cnt["attempted"]+=1
        if D is not None:
            assert len(D)==lo
            cnt["connected_exact"]+=1
            print("EXACT_WITNESS",json.dumps({"w":w,"h":h,"holes":sorted(set(product(range(w),range(h)))-H),
              "lower":lo,"previous_upper":hi,"D":sorted(D)}),flush=True)
        else:cnt["no_witness_status_"+str(status)]+=1
    H=set(product(range(9),repeat=2))-{(6,1),(5,2),(7,2)}
    lo,hi,_=packed_component_bounds(H,9,9)
    V={(3*x+a,3*y+b) for x,y in H for a,b in OFF}
    # Search an exact local replacement, preserving the rest of the explicit
    # diagonal construction. Even an infeasible patch does not exclude other covers.
    best=hi
    for flip in (False,True):
        D0=diagonal_witness(H,flip)
        assert len(D0)>=lo and D0<=V and all(nb(v,V)&D0 for v in V)
        assert all(nb(v,V)&D0=={v} for v in D0)
        fixed={p:int(p in D0) for p in V if not (3<=p[0]//3<=8 and 0<=p[1]//3<=5)}
        while best>lo:
            D,status=witness(H,best-1,3.0,fixed)
            if D is None:
                print("LEAF_PATCH_MISS",flip,best-1,status,flush=True)
                break
            best=len(D)
            print("LEAF_PATCH_WITNESS",json.dumps({"flip":flip,"lower":lo,"upper":best,"D":sorted(D)}),flush=True)
    print("LEAF_PATCH_INTERVAL",lo,best,flush=True)
    print("RESIDUAL_WITNESS_PASS",json.dumps(dict(cnt),sort_keys=True),flush=True)


def king_strip_regression():
    """H fixed scope: king adjacency on 3 by 3h with centers (1,3j+1) deleted.
    Direct original graph brute force plus exact independent row transfer.
    Analytic all-height proof in the mathematical article; not inferred from a prefix."""
    from itertools import combinations
    def vertices(h):
        return {(x,y) for x in range(3) for y in range(3*h) if not (x==1 and y%3==1)}
    def expected(h):
        if h==1:return {frozenset(((1,0),(1,2))),frozenset(((0,1),(2,1)))}
        return {frozenset((1,3*j-(j>k)) for j in range(h+1)) for k in range(h)}
    def check_set(V,D,ind=True):
        return D<=V and all(any(max(abs(x-a),abs(y-b))<=1 for a,b in D) for x,y in V) and (
            not ind or all(max(abs(x-a),abs(y-b))>1 for (x,y),(a,b) in combinations(D,2)))
    for h in range(1,5):
        V=vertices(h);vs=sorted(V);full=(1<<len(vs))-1
        masks=[sum(1<<j for j,q in enumerate(vs) if max(abs(p[0]-q[0]),abs(p[1]-q[1]))<=1) for p in vs]
        found=set()
        for size in range(h+2):
            for ix in combinations(range(len(vs)),size):
                hit=0
                for i in ix:hit|=masks[i]
                if hit==full:
                    assert size==h+1
                    D=frozenset(vs[i] for i in ix)
                    assert check_set(V,D)
                    found.add(D)
        assert found==expected(h)
        print("KING_DIRECT",h,len(V),h+1,len(found),flush=True)
    for ind in (False,True):
        t={(0,0):(0,1)}
        def around(a):return a|(a<<1)|(a>>1)
        for y in range(300):
            row=5 if y%3==1 else 7
            nxt=5 if (y+1)%3==1 else 7
            o={}
            for (prev,need),(cost,count) in t.items():
                for cur in range(8):
                    if cur&row!=cur or (ind and cur&(cur<<1)):continue
                    cover=around(cur)
                    if need&cover!=need or (ind and cur&around(prev)):continue
                    unmet=row&~(cover|around(prev))
                    if unmet&~around(nxt):continue
                    key=(cur,unmet);v=cost+cur.bit_count()
                    if key not in o or v<o[key][0]:o[key]=(v,count)
                    elif v==o[key][0]:o[key]=(v,o[key][1]+count)
            t=o
            if y%3==2:
                h=(y+1)//3
                m=min(c for (a,z),(c,n) in t.items() if not z)
                n=sum(n for (a,z),(c,n) in t.items() if not z and c==m)
                assert (m,n)==(h+1,max(2,h))
                if h<=10 or h==100:print("KING_TRANSFER",ind,h,m,n,len(t),flush=True)
    for h in range(1,21):
        V=vertices(h);E=expected(h)
        assert len(E)==max(2,h) and all(len(D)==h+1 and check_set(V,D) for D in E)
    # Removing the diagonal edges breaks the claimed size-two h=1 witness.
    V=vertices(1)
    assert all(any(not any(abs(x-a)+abs(y-b)<=1 for a,b in D) for x,y in V) for D in expected(1))
    print("KING_H_PASS four original-graph brute cases; 200 transfer cases; 20 witness families; adjacency mutation rejected",flush=True)


def leaf_sat_regression():
    """Bounded exact CNF feasibility on the original leaf counterexample.
    A SAT model is independently checked geometrically. UNSAT without a
    separately verified certificate is deliberately not a mathematical result."""
    import json
    from pysat.card import CardEnc,EncType
    from pysat.solvers import Cadical195
    def solve(H,cap,ind,budget):
        V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF)
        S=set(V);idx={p:i+1 for i,p in enumerate(V)}
        clauses=[sorted(idx[q] for q in nb(p,S)) for p in V]
        if ind:
            clauses += [[-idx[p],-idx[q]] for p in V for q in nb(p,S) if p<q]
        # Full, original graph cardinality encoding; no guessed local pattern.
        clauses += CardEnc.atmost(lits=list(idx.values()),bound=cap,encoding=EncType.kmtotalizer).clauses
        phase=diagonal_witness(H,False)
        with Cadical195(bootstrap_with=clauses) as s:
            s.set_phases([idx[p] if p in phase else -idx[p] for p in V])
            s.conf_budget(budget)
            ans=s.solve_limited()
            stats=s.accum_stats()
            if ans is True:
                pos=set(s.get_model())
                D={p for p in V if idx[p] in pos}
                assert D<=S and len(D)<=cap and all(nb(p,S)&D for p in S)
                if ind:assert all(nb(p,S)&D=={p} for p in D)
                return "SAT",D,stats,len(clauses)
            return ("UNVERIFIED_UNSAT" if ans is False else "UNKNOWN"),None,stats,len(clauses)
    # Positive and negative encoding controls on the original C8.
    for cap,expect in ((2,"UNVERIFIED_UNSAT"),(3,"SAT")):
        st,D,stats,m=solve({(0,0)},cap,True,5000)
        assert st==expect
        print("LEAF_SAT_CONTROL",cap,st,m,flush=True)
    H=set(product(range(9),repeat=2))-{(6,1),(5,2),(7,2)}
    for ind in (True,False):
        st,D,stats,m=solve(H,158,ind,120000)
        print("LEAF_SAT_RESULT",json.dumps({"independent":ind,"status":st,"clauses":m,"stats":stats,
               "witness":sorted(D) if D is not None else None},sort_keys=True),flush=True)
        if D is not None:
            assert len(D)==158
            if ind:
                print("LEAF_EXACT_BOTH_158",flush=True)
                break
            print("LEAF_EXACT_ORDINARY_158",flush=True)
    print("LEAF_SAT_PROTOCOL_PASS",flush=True)

def counterexample_campaign():
    """Direct original-graph attempts to refute A-D and F on actual domains.
    Exhaust all 3x3 coarse masks (including empty/disconnected), plus full
    framed width-three strips with arbitrary interior holes through height 6.
    The fixed strip and king claims are attacked by their separate consumers.
    """
    import json
    from collections import Counter
    stats=Counter();gap=[]
    def evaluate(H,w,h):
        rows=[0]*(3*h)
        for x,y in H:
            for a,b in OFF:rows[3*y+b]|=1<<(3*x+a)
        return [row_frontier_count(rows,ind)[:2] for ind in (False,True)]
    def inspect(H,w,h):
        H=set(H);B=len(H)
        (g,n),(i,j)=evaluate(H,w,h)
        V={(3*x+a,3*y+b) for x,y in H for a,b in OFF}
        assert len(V)==8*B
        upper=[]
        for flip in (False,True):
            D=diagonal_witness(H,flip)
            assert D<=V and all(nb(p,V)&D for p in V)
            assert all(nb(p,V)&D=={p} for p in D)
            upper.append(len(D))
        assert 2*B<=g<=i<=min(upper),(H,g,i,upper)
        assert 2*B+len(coarse_components(H))<=g
        stats["A_masks"]+=1
        if g<i:gap.append(dict(H=sorted(H),ordinary=g,independent=i))
        if not H:return
        F={(x,y) for x,y in product(range(w),range(h)) if x in (0,w-1) or y in (0,h-1)}
        if w>=3 and h>=3 and F<=H:
            assert g>=2*B+1
            blocked=((1,1) not in H,(w-2,1) not in H,(1,h-2) not in H,(w-2,h-2) not in H)
            if (blocked[0] or blocked[3]) and (blocked[1] or blocked[2]):
                assert g>=2*B+2;stats["A_blocked"]+=1
            lo,hi,ext,raw,good=framed_residual_bounds(H,w,h)
            assert lo<=g<=i<=hi
            stats["F_frames"]+=1
            if good or (not raw and min(ext)==2):
                assert lo==hi==g==i
                stats["F_scoped"]+=1
            if ext==(2,2):
                k,_,_=framed_optimum(H,w,h)
                assert k==g==i
                stats["C_domain"]+=1
            if B==w*h:
                assert g==i==2*B+(1 if abs(w-h)<=1 else 2)
                expected=4*(w+h-3) if w==h else 2*(w+h-3) if abs(w-h)==1 else 0
                assert (j if i==2*B+1 else 0)==expected
                stats["B_D_rectangles"]+=1
    for mask in range(512):
        inspect({(x,y) for y in range(3) for x in range(3) if mask>>(3*y+x)&1},3,3)
    for h in range(4,7):
        F={(x,y) for x,y in product(range(3),range(h)) if x in (0,2) or y in (0,h-1)}
        I=[(1,y) for y in range(1,h-1)]
        for mask in range(1<<len(I)):
            inspect(F|{p for k,p in enumerate(I) if mask>>k&1},3,h)
    # Deliberately include the new in-domain counterexample (transpose for width 3).
    Q={(0,0),(1,0),(1,1),(2,1),(0,2),(1,2),(2,2),(1,3)}
    assert evaluate(Q,3,4)==[(19,147),(20,3834)]
    inspect(Q,3,4)
    stats["strict_gaps"]=len(gap)
    print("COUNTEREXAMPLE_CAMPAIGN",json.dumps(dict(stats),sort_keys=True),flush=True)
    print("STRICT_GAPS",json.dumps(gap,sort_keys=True),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--max-n",type=int,default=5);p.add_argument("--adversarial",action="store_true",help="independent NumPy/SciPy, exact rational and mutation checks");p.add_argument("--generalization",action="store_true",help="arbitrary block masks, exact family, nonindependent optima, negative cases");p.add_argument("--frontier-extensions",action="store_true",help="staircase +1 and diagonal wall +2 families, alternating-path criterion");p.add_argument("--reduction",action="store_true",help="exact seven-state and 2SAT reduction cross-check");p.add_argument("--independent-classification",action="store_true",help="exact linear independent +1 counting and exhaustive direct comparisons");p.add_argument("--ordinary-classification",action="store_true",help="forced staircase ordinary optimum and local mutation checks");p.add_argument("--exact-count",action="store_true",help="integer exact row-frontier optimum and count");p.add_argument("--strip-count",action="store_true",help="exact normalized periodic strip frontier recurrence");p.add_argument("--strip-certificate",action="store_true",help="independent shortest-cost then tight-edge count certificate");p.add_argument("--residual-classification",action="store_true",help="F broader framed bounds and actual residual controls");p.add_argument("--leaf-control",action="store_true",help="connected counterexample to raw threshold sufficiency");p.add_argument("--packing",action="store_true",help="componentwise exact run packing on actual residual masks");p.add_argument("--narrow-strips",action="store_true",help="G exact fixed-point certificates for widths 1 and 2");p.add_argument("--residual-witness",action="store_true",help="actual connected residual lower-budget witness pilot");p.add_argument("--king-strip",action="store_true",help="H exact perforated king strip theorem controls");p.add_argument("--leaf-sat",action="store_true",help="bounded original-graph SAT feasibility for the F leaf");p.add_argument("--counterexample-campaign",action="store_true",help="Direct original-graph falsification search across A-D and F");a=p.parse_args()
    local()
    for n in range(2,a.max_n+1):check(n)
    if a.adversarial:adversarial()
    if a.generalization:generalization()
    if a.frontier_extensions:frontier_extensions()
    if a.reduction:reduction_regression()
    if a.independent_classification:independent_classification_regression()
    if a.ordinary_classification:ordinary_classification_regression()
    if a.exact_count:exact_count_regression()
    if a.strip_count:strip_count_regression()
    if a.strip_certificate:strip_certificate_regression()
    if a.residual_classification:residual_classification_regression()
    if a.leaf_control:leaf_control()
    if a.packing:packing_regression()
    if a.narrow_strips:
        for w in (1,2):strip_certificate_regression(w)
    if a.residual_witness:residual_witness_regression()
    if a.king_strip:king_strip_regression()
    if a.leaf_sat:leaf_sat_regression()
    if a.counterexample_campaign:counterexample_campaign()
