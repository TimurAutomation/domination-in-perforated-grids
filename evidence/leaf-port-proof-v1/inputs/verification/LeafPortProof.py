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

def formula(H,d,ind=False):
    V,N,P=geometry(H);idx={p:i+1 for i,p in enumerate(V)}
    C=[sorted(idx[q] for q in N[p]) for p in V]
    if ind:C.extend([-idx[p],-idx[q]] for p in V for q in sorted(N[p]) if p<q)
    top=len(V);terms=[idx[q] for q in V if len(N[q]&P)==1]
    for p in sorted(P):
        hits=sorted(idx[q] for q in N[p])
        for k in range(2,len(hits)+1):
            top+=1;terms.append(top)
            C.extend([-q for q in s]+[top] for s in combinations(hits,k))
    tail,top=counter(terms,2*d,top)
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

if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--replay":replay(sys.argv[2])
    else:solve_and_verify()
