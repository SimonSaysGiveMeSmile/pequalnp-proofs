"""Find a shared intermediate for the last seven line terms on the sampled inputs."""

from itertools import combinations
import json

from synthesis import GOAL, NEED, SEED, disjoin, gates, line_terms, report, sources


def apply(op, a, b):
    return a | b if op == "or" else a & b


def replacements(bank, line):
    domain=bank[line] & ~SEED
    target=domain & GOAL
    base={v&domain:k for k,v in bank.items()}
    one=base.copy()
    for (a, x), (b, y) in combinations(base.items(),2):
        for op in ("and","or"):
            one.setdefault(apply(op,a,b),(op,x,y))
    contexts={}

    def add(low, high, expr, cost):
        if low & ~target or target & ~high:
            return
        key=(target & ~low,high & ~target)
        if key not in contexts or cost<contexts[key][0]:
            contexts[key]=(cost,expr)

    add(0,domain,-1,0)
    for value, child in one.items():
        for op in ("and","or"):
            low,high=apply(op,0,value),apply(op,domain,value)
            expr=(op,-1,child)
            add(low,high,expr,1+int(value not in base))
            if value not in base:
                continue
            for second, other in base.items():
                for parent in ("and","or"):
                    add(apply(parent,low,second),apply(parent,high,second),(parent,expr,other),2)
    return sorted(((c,ones,zeros,e) for (ones,zeros),(c,e) in contexts.items()),key=lambda x:x[0])


def fill(expr, h):
    if expr == -1:
        return h
    if isinstance(expr,int):
        return expr
    op,a,b=expr
    return op,fill(a,h),fill(b,h)


def search():
    bank=sources()
    basic=line_terms(bank)
    contexts=[replacements(bank,l) for l in range(19,26)]
    layers=[{v:i for i,v in bank.items()}]
    one={}
    for (i,a),(j,b) in combinations(bank.items(),2):
        for op in ("and","or"):
            value=apply(op,a,b)
            if value not in layers[0]:
                one.setdefault(value,(op,i,j))
    layers.append(one)
    two={}
    for a,e in one.items():
        for i,b in bank.items():
            for op in ("and","or"):
                v=apply(op,a,b)
                if v not in layers[0] and v not in one:
                    two.setdefault(v,(op,e,i))
    layers.append(two)
    best=report([disjoin([54,*basic])],bank)
    counts=[]
    for cost,layer in enumerate(layers[1:],1):
        improved=0
        for value,expr in layer.items():
            choices=[]
            saved=0
            for i, opts in enumerate(contexts):
                selected=None
                for n,ones,zeros,form in opts:
                    if value & zeros == 0 and value & ones == ones:
                        selected=("and",i+19,fill(form,expr))
                        saved+=3-n
                        break
                choices.append(selected or basic[i])
            if saved<=cost:
                continue
            candidate=report([disjoin([54,*choices])],bank)
            if candidate["output_equals_target"] and candidate["suffix_gates"]<best["suffix_gates"]:
                best=candidate
                improved+=1
        counts.append({"extra_gates":cost,"candidate_helpers":len(layer),"improvements":improved})
    return {"contexts_per_line":[len(r) for r in contexts],"helper_search":counts,"best":best}


if __name__=="__main__":
    print(json.dumps(search(),indent=2))
