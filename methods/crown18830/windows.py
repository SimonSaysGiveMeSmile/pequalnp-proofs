"""Replace several adjacent gates at once, preserving only the final 64 promised outputs."""
from pathlib import Path
from random import Random
from time import monotonic
from collections import Counter
import z3

source = Path("best.gates")
random = Random(18830)
primaries = [sum(1 << (8*r+c) for r in range(8) for c in range(8)
                 if (r == w if w < 8 else c == w-8)) for w in range(16)]
target = sum(1 << (8*r+c) for r in range(8) for c in range(8) if r != c)

def apply(op,a,b):
    return a | b if op == "|" else a & b

def calculate(net):
    words = list(primaries)
    for op,a,b in net:
        words.append(apply(op,words[a],words[b]))
    return words

def shuffled(net):
    net = list(net)
    for _ in range(4*len(net)):
        i = random.randrange(len(net)-1)
        w = 16+i
        if w in net[i+1][1:]:
            continue
        net[i],net[i+1] = net[i+1],net[i]
        swap = {w:w+1,w+1:w}
        for j in range(i+2,len(net)):
            op,a,b = net[j]
            net[j] = (op,swap.get(a,a),swap.get(b,b))
    return net

def prune(net,output):
    live = {output}
    for j in reversed(range(len(net))):
        if j+16 in live:
            live.update(net[j][1:])
    code = []
    wire = list(range(16))
    for j,(op,a,b) in enumerate(net):
        wire.append(16+len(code))
        if 16+j in live:
            code.append((op,wire[a],wire[b]))
    return code

def pick(solver,name,items):
    index = z3.Int(name)
    solver.add(index>=0,index<len(items))
    selected = items[-1]
    for j in reversed(range(len(items)-1)):
        selected = z3.If(index==j,items[j],selected)
    return index,selected

def rewrite(net,length,shrink,timeout_ms):
    n = len(net)
    lo = random.randint(0,n-length)
    hi = lo+length
    original = calculate(net)
    start,stop = 16+lo,16+hi
    used_after = {15+n}
    for _,a,b in net[hi:]:
        used_after.update((a,b))
    outputs = sorted(w for w in used_after if start<=w<stop)
    leaves = sorted({w for g in net[lo:hi] for w in g[1:] if w<start})
    if len(outputs)>4 or len(leaves)>11 or not outputs:
        return "wide",net
    others = [w for w in range(start) if w not in leaves]
    random.shuffle(others)
    leaves += others[:random.choice([0,0,1,2])]
    solver = z3.Solver()
    solver.set(timeout=timeout_ms,random_seed=random.randrange(10_000_000))
    words=[z3.BitVecVal(original[w],64) for w in leaves]
    gates=[]
    for j in range(length-shrink):
        a,wa=pick(solver,f"a{j}",words)
        b,wb=pick(solver,f"b{j}",words)
        solver.add(a<b)
        use_and=z3.Bool(f"op{j}")
        gates.append((use_and,a,b))
        words.append(z3.If(use_and,wa&wb,wa|wb))
    exits = {}
    suffix = {i:z3.BitVecVal(original[i],64) for i in range(start)}
    for old in outputs:
        which,suffix[old]=pick(solver,f"exit{old}",words)
        exits[old]=which
    for j in range(hi,n):
        op,a,b=net[j]
        suffix[16+j]=apply(op,suffix[a],suffix[b])
    solver.add(suffix[15+n]==z3.BitVecVal(target,64))
    result=solver.check()
    if result!=z3.sat:
        return str(result),net
    model=solver.model()
    val=lambda v: model.eval(v,model_completion=True).as_long()
    before=net[:lo]
    ids=leaves.copy()
    for op,a,b in gates:
        gate=("&" if z3.is_true(model.eval(op,model_completion=True)) else "|",ids[val(a)],ids[val(b)])
        ids.append(16+len(before));before.append(gate)
    mapping={w:w for w in range(start)}
    mapping.update({old:ids[val(selector)] for old,selector in exits.items()})
    for j in range(hi,n):
        op,a,b=net[j]; mapping[16+j]=16+len(before)
        before.append((op,mapping[a],mapping[b]))
    rewritten=prune(before,mapping[15+n])
    if calculate(rewritten)[-1]!=target:
        raise ValueError("model reconstruction did not match the promise")
    return "sat",rewritten

best=[(x,int(a),int(b)) for x,a,b in (line.split() for line in source.read_text().splitlines())]
pool=[best]
stats=Counter()
deadline=monotonic()+375
while monotonic()<deadline and len(best)>25:
    seed=shuffled(random.choice(pool))
    width=random.choice([4,5,6,7,8])
    status,found=rewrite(seed,width,random.choice([0,1,1,1,2]),random.choice([1400,2400,3600]))
    stats[status]+=1
    if status!="sat":
        continue
    if len(found)<len(best):
        best=found
        source.write_text("".join(f"{op} {a} {b}\n" for op,a,b in best))
        print(f"window search found {len(best)} gates",flush=True)
    if len(found)<=len(best)+1:
        if len(pool)<32:pool.append(found)
        else:pool[random.randrange(1,len(pool))]=found
        pool[0]=best
print(f"window results {dict(stats)}, shortest {len(best)}")
