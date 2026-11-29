"""Synthesize a weighted cover of positive rows by several small shared-input formulas."""

from itertools import combinations
import json

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

from synthesis import GOAL, NEED, SEED, disjoin, gates, line_terms, report, sources


def record(pool, mask, expr, alternatives=None):
    positive = mask & NEED
    if not positive or mask & ~GOAL:
        return
    ops,_=gates([expr])
    cost=len(ops)+1
    if alternatives is not None:
        alternatives.setdefault(positive,{})[expr]=cost
    prior=pool.get(positive)
    if prior is None or cost<prior[0]:
        pool[positive]=(cost,expr)


def basis(bank, domain):
    base={}
    for index,value in bank.items():
        base.setdefault(value & domain,index)
    one=base.copy()
    for (a,e),(b,f) in combinations(base.items(),2):
        one.setdefault(a & b,("and",e,f))
        one.setdefault(a | b,("or",e,f))
    return base,one


def small(pool, bank, root_value, root_expr, third, alternatives=None):
    domain=root_value & ~SEED
    base,one=basis(bank,domain)
    # On the root's true rows, only expressions with no negative row survive.
    two=one.copy()
    for a,e in one.items():
        if a in base:
            continue
        for b,f in base.items():
            two.setdefault(a & b,("and",e,f))
            two.setdefault(a | b,("or",e,f))
    clean={}
    for a,e in two.items():
        if a & NEED and not a & ~GOAL:
            clean[a]=e
    if third:
        for b,f in base.items():
            for a,e in two.items():
                m=a & b
                if m & NEED and not m & ~GOAL:
                    clean.setdefault(m,("and",e,f))
        for (a,e),(b,f) in combinations(one.items(),2):
            m=a & b
            if m & NEED and not m & ~GOAL:
                clean.setdefault(m,("and",e,f))
        # An OR can be clean only when both children are already clean here.
        for a,e in list(clean.items()):
            if a not in two:
                continue
            for b,f in base.items():
                if not b & ~GOAL:
                    clean.setdefault(a|b,("or",e,f))
        for (a,e),(b,f) in combinations([(m,t) for m,t in one.items() if not m & ~GOAL],2):
            clean.setdefault(a|b,("or",e,f))
    for m,e in clean.items():
        record(pool,m,("and",root_expr,e),alternatives)


def price(pool,bank):
    items=list(pool.items())
    bits=[i for i in range(GOAL.bit_length()) if NEED&(1<<i)]
    matrix=csc_matrix([[int(m>>i&1) for m,_ in items] for i in bits],dtype=float)
    response=milp([x[0] for _,x in items],integrality=np.ones(len(items)),
                  bounds=Bounds(0,1),constraints=LinearConstraint(matrix,1,np.inf))
    if response.x is None:
        raise RuntimeError(response.message)
    chosen=[e for (_,(_,e)),x in zip(items,response.x) if x>0.5]
    result=report([disjoin([54,*chosen])],bank)
    return {"positive_masks":len(items), "sum_of_term_costs":float(response.fun),
            "lower_bound_in_catalog":float(response.mip_dual_bound),"program":result}


def catalog(alternatives=None):
    bank=sources()
    pool={}
    basic=line_terms(bank)
    for idx,term in enumerate(basic,19):
        record(pool,bank[idx] & NEED,term,alternatives)
    _,one=basis(bank,((1<<676)-1)&~SEED)
    for m,e in one.items():
        if (m&NEED).bit_count() < 2:
            continue
        small(pool,bank,m,e,isinstance(e,int),alternatives)
    return pool,bank


if __name__=="__main__":
    print(json.dumps(price(*catalog()),indent=2))
