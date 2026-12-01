# /// script
# requires-python = ">=3.11"
# dependencies = []
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Exact width-four independent fixed-vector certificate and ordinary pumping witness"
# side_effects = "none"
# expires = ""
# ///
"""Independent exact integer recurrence and direct graph witness controls.
No solver, floating point, or Lean native_decide. The infinite proof uses a
fixed vector in independent mode, and explicitly repeatable words in ordinary mode.
"""
from itertools import product
from hashlib import sha256
import json

P=(585,2048,292,1097,256,2084,649,0,2404,777,32,2180,529,64,2316,801,0,2124)
A=(801,0,2124)
B=(777,32,2180,529,64,2316,801,0,2124)
Q=(777,32,2180,529,68,2321)

def masks(w):
    return (1<<(3*w))-1, sum(1<<i for i in range(3*w) if i%3!=1)

def walk(seq, state=(0,0)):
    """Separate set-based local domination semantics, not the bitwise DP."""
    full=set(range(12)); middle={x for x in full if x%3!=1}
    prev,need=({x for x in full if m>>x&1} for m in state)
    total=0
    for i,mask in enumerate(seq):
        cur={x for x in full if mask>>x&1}
        assert 0<=mask<4096
        row=middle if i%3==1 else full
        nex=middle if i%3==0 else full
        assert cur<=row and need<=cur
        need={x for x in row if x not in prev and not ({x-1,x,x+1}&cur)}
        assert need<=nex
        prev=cur
        total+=len(cur)
    return tuple(sum(1<<x for x in s) for s in (prev,need)), total

def direct(seq):
    h=len(seq)//3
    assert len(seq)==3*h
    V={(x,y) for x in range(12) for y in range(3*h) if not(x%3==1 and y%3==1)}
    D=frozenset((x,y) for y,c in enumerate(seq) for x in range(12) if c>>x&1)
    assert D<=V and len(D)==8*h+2
    assert all(any((x+dx,y+dy) in D for dx,dy in ((0,0),(0,1),(0,-1),(1,0),(-1,0))) for x,y in V)
    return D

def pumping():
    s,c=walk(P)
    assert (s,c)==((2124,769),49)
    assert walk(A,s)==(s,8)
    assert walk(B,s)==(s,24)
    assert walk(Q,s)==((2321,0),17)
    assert A[0]!=B[0] and len(A)*3==len(B)
    tested=0
    for k in range(8):
        for r in range(3):
            seen=set()
            for word in product((0,1),repeat=k):
                seq=P+sum((B if b else A*3 for b in word),())+A*r+Q
                D=direct(seq)
                assert D not in seen
                seen.add(D)
                tested+=1
            assert len(seen)==2**k
    assert tested==765
    # Mutate a loop to a row that fails prior pending domination.
    bad=(0,)+A[1:]
    rejected=False
    try: walk(bad,s)
    except AssertionError: rejected=True
    assert rejected
    print("PUMP_PASS",json.dumps({"prefix":P,"short_loop":A,"long_loop":B,"suffix":Q,
      "state":s,"size": "8h+2","count_lower": "2^floor((h-8)/3), h>=8",
      "direct_controls":tested,"bad_loop_rejected":True}),flush=True)

def step(t,w,row,nex,ind,norm):
    """Enumerate only submasks of available non-required vertices."""
    out={}
    for (prev,need),(cost,ways) in t.items():
        avail=row&~prev if ind else row
        if need&~avail: continue
        free=avail&~need
        e=free
        while True:
            c=e|need
            if not ind or not(c&(c<<1)):
                u=row&~(prev|c|(c<<1)|(c>>1))
                if not u&~nex:
                    k=(c,u);v=cost+c.bit_count()-norm
                    old=out.get(k)
                    if old is None or v<old[0]: out[k]=(v,ways)
                    elif v==old[0]: out[k]=(v,old[1]+ways)
            if e==0: break
            e=(e-1)&free
    return out

def prepare(w,row,ind):
    """Different route: explicit horizontal neighborhoods of each allowed row."""
    X=set(range(3*w))
    R={x for x in X if row>>x&1}
    opts=[]
    for c in range(1<<(3*w)):
        S={x for x in X if c>>x&1}
        if S<=R and (not ind or not any(x+1 in S for x in S)):
            unhit=R-{y for x in S for y in (x-1,x,x+1)}
            opts.append((c,len(S),sum(1<<x for x in unhit)))
    return opts

def reverse_step(t,opts,nex,ind,norm):
    """Two-pass costs then counts. Distinct enumeration, no min/count merge."""
    cost={}; ways={}
    for c,size,unhit in opts:
        for (prev,need),(old,_) in t.items():
            if need&~c or (ind and prev&c): continue
            u=unhit&~prev
            if u&~nex: continue
            k=(c,u);v=old+size-norm
            if k not in cost or v<cost[k]: cost[k]=v
    for c,size,unhit in opts:
        for (prev,need),(old,n) in t.items():
            if need&~c or (ind and prev&c): continue
            u=unhit&~prev
            if u&~nex: continue
            k=(c,u)
            if old+size-norm==cost[k]: ways[k]=ways.get(k,0)+n
    return {k:(v,ways[k]) for k,v in cost.items()}

def terminal(t):
    c=min(v[0] for k,v in t.items() if k[1]==0)
    return c,sum(n for k,(v,n) in t.items() if k[1]==0 and v==c)

def independent():
    w=4;f,m=masks(w);t={(0,0):(0,1)};t2=t.copy()
    opts={r:prepare(w,r,True) for r in (f,m)}
    counts=[18,160,8,20,12,3952,4608,4608,4608]
    for h in range(1,10):
        old=t
        for row,nex,norm in ((f,m,0),(m,f,0),(f,f,8)):
            t=step(t,w,row,nex,True,norm)
            t2=reverse_step(t2,opts[row],nex,True,norm)
            assert t==t2
        expected=1 if 3<=h<=5 else 2
        assert terminal(t)==(expected,counts[h-1])
        print("WIDTH4_IND",h,len(t),terminal(t),t==old,flush=True)
        if h>=8:
            assert len(t)==1900
        if h==9:
            assert t==old
            k=next(iter(t));cost,n=t[k];mutated=t.copy();mutated[k]=(cost,n+1)
            assert mutated!=t
    data=[[a,b,c,n] for (a,b),(c,n) in sorted(t.items())]
    print("WIDTH4_FIXED_VECTOR",json.dumps(data,separators=(",",":")),flush=True)
    print("WIDTH4_IND_PASS",sha256(json.dumps(data,separators=(",",":")).encode()).hexdigest(),flush=True)

if __name__=="__main__":
    import argparse
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    pumping()
    independent()
