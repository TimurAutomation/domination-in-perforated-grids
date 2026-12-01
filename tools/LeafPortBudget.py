# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat"]
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Exact original-graph port-defect budget reduction and independent SAT witness check"
# side_effects = "none"
# expires = ""
# ///
"""At most 2B+d chosen vertices iff the total port-defect and surplus
budget is at most 2d, under domination. Only small threshold counters
are needed (each closed port neighborhood contains at most four vertices).
A solver UNSAT without a verified proof is not mathematical closure.
"""
if __name__=="__main__":
    import argparse
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product,combinations
import json
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195
OFF=[(a,b) for a,b in product(range(3),repeat=2) if (a,b)!=(1,1)]
def geom(H):
    V=sorted((3*x+a,3*y+b) for x,y in H for a,b in OFF)
    S=set(V)
    N={p:{(p[0]+dx,p[1]+dy) for dx,dy in ((0,0),(0,1),(0,-1),(1,0),(-1,0))}&S for p in V}
    ports={p for p in V if (p[0]%3==1) != (p[1]%3==1)}
    assert len(ports)==4*len(H) and all(1<=len(N[p]&ports)<=2 for p in V)
    return V,N,ports
def budget_of(D,N,ports):
    a=sum(2-len(N[q]&ports) for q in D)
    e=sum(len(N[p]&D)-1 for p in ports)
    assert a+e==2*len(D)-len(ports)
    return a,e
def encode(H,d,ind):
    V,N,ports=geom(H);idx={p:i+1 for i,p in enumerate(V)}
    clauses=[sorted(idx[q] for q in N[p]) for p in V]
    if ind:
        clauses += [[-idx[p],-idx[q]] for p in V for q in sorted(N[p]) if p<q]
    aux=len(V);terms=[]
    for p in V:
        defect=2-len(N[p]&ports)
        assert defect in (0,1)
        if defect: terms.append(idx[p])
    for p in sorted(ports):
        hits=sorted(idx[q] for q in N[p])
        for k in range(2,len(hits)+1):
            aux+=1;terms.append(aux)
            # All k selected => at least k-1 units of surplus.
            clauses.extend([[-q for q in comb]+[aux] for comb in combinations(hits,k)])
    clauses+=CardEnc.atmost(lits=terms,bound=2*d,top_id=aux,encoding=EncType.seqcounter).clauses
    return V,N,ports,idx,clauses,terms
def solve(H,d,ind,limit):
    V,N,ports,idx,clauses,terms=encode(H,d,ind)
    with Cadical195(bootstrap_with=clauses) as solver:
        solver.conf_budget(limit)
        ans=solver.solve_limited()
        stats=solver.accum_stats()
        if ans is True:
            pos=set(solver.get_model())
            D={p for p in V if idx[p] in pos}
            assert all(N[p]&D for p in V)
            if ind: assert all(N[p]&D=={p} for p in D)
            a,e=budget_of(D,N,ports)
            assert a>=0 and e>=0 and a+e<=2*d and len(D)<=2*len(H)+d
            return {"status":"SAT","witness":sorted(D),"size":len(D),"defect":a,"surplus":e,"stats":stats,"clauses":len(clauses),"budget_terms":len(terms)}
        return {"status":"UNVERIFIED_UNSAT" if ans is False else "UNKNOWN","stats":stats,"clauses":len(clauses),"budget_terms":len(terms)}
def controls():
    # Exhaustive C8 original subsets, checking the identity and the exact
    # feasibility of the encoding with every original variable fixed.
    H={(0,0)}
    for d in (0,1,2):
        for ind in (False,True):
            V,N,ports,idx,clauses,_=encode(H,d,ind)
            with Cadical195(bootstrap_with=clauses) as s:
                for mask in range(256):
                    D={p for i,p in enumerate(V) if mask>>i&1}
                    dom=all(N[p]&D for p in V)
                    independent=all(N[p]&D=={p} for p in D)
                    good=dom and (independent or not ind) and len(D)<=2+d
                    if dom: budget_of(D,N,ports)
                    assert s.solve(assumptions=[idx[p] if p in D else -idx[p] for p in V])==good
    print("PORT_BUDGET_CONTROLS_PASS 1536 fixed original assignments",flush=True)
def main():
    controls()
    H=set(product(range(9),repeat=2))-{(6,1),(5,2),(7,2)}
    for ind in (True,False):
        ans=solve(H,2,ind,120000)
        print("LEAF_PORT_BUDGET",json.dumps({"independent":ind,**ans},sort_keys=True),flush=True)
        if ans["status"]=="SAT":
            assert ans["size"]==158
            if ind:
                print("LEAF_EXACT_BOTH_158",flush=True)
                break
            print("LEAF_EXACT_ORDINARY_158",flush=True)
    print("PORT_BUDGET_PROTOCOL_PASS",flush=True)
if __name__=="__main__": main()
