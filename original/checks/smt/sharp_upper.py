#!/usr/bin/env python3
"""SMT certificate for sharp two-path compression bound, arbitrary integer n>=10.
The disjunction is a list of executable witness constructions, documented in note.
No gcd test: covers even non-synchronizing machines with unequal entries.
"""
from pathlib import Path
from global_potential import solve
B='''(set-logic QF_LIA)
(declare-const a Int)(declare-const b Int)(declare-const jA Int)(declare-const jB Int)(declare-const x Int)(declare-const root Int)
(define-fun MA () Int (* 2 a))(define-fun MB () Int (* 2 b))
(define-fun SA () Int (- MA jA))(define-fun SB () Int (- MB jB))
(define-fun P () Int (+ SA SB))
(define-fun delta () Int (- jA jB))
(define-fun H1 () Int (ite (> (- SA delta) 0) (- SA delta) 0))
(define-fun H2 () Int (+ H1 delta))
(define-fun d () Int (+ (- jA SA) 1 H1))
(define-fun limit () Int (- (div (* 3 (+ a b)) 2) 3))
(assert (and (>= a 1) (>= b 1) (>= (+ a b) 10) (<= 0 jB (- MB 1)) (<= 0 jA (- MA 1)) (> jA jB) (< jA P) (< jB P) (= (mod (+ jA jB) 2) 0) (<= 0 root 1) (<= 0 x) (ite (= root 0) (< x a) (< x b))))
'''
opts=[]
for i in range(2):
    j=['jA','jB'][i]; O=['0','SA'][i]; m=['a','b'][i]
    for z in [f'(- {m} 1 x)', f'(+ {m} x)']:
        h=f'(+ {O} (- {z} {j}))'
        # Transient root, choose a cycle partner with the same eventual residue.
        opts.append(f'(and (= root {i}) (< {z} {j}) (<= (- {j} {z}) limit))')
        # Cycle root, choose a transient partner in either chain with same residue.
        for k in range(2):
            raw=f'(- {["0","SA"][k]} {h})'; dep=f'(ite (> {raw} 0) {raw} (+ {raw} P))'
            opts.append(f'(and (= root {i}) (>= {z} {j}) (<= {dep} {["jA","jB"][k]}) (<= {dep} limit))')
        # Cycle root, rotate to either prescribed reflected-overlap target.
        for H in ['H1','H2']:
            raw=f'(- {H} {h})'; t=f'(ite (>= {raw} 0) {raw} (+ {raw} P))'
            opts.append(f'(and (= root {i}) (>= {z} {j}) (<= (+ {t} d) limit))')
# Root in B, rotate to jA while partner reaches jA+delta in A.
# Reflect, exit A, reflect again, merge on entering A from B.
for s in ['(- b 1 x)','(+ b x)']:
    opts.append(f'(and (= root 1) (>= {s} jB) (< (+ jA delta) MA) (<= (+ (- MB {s}) jA jB 2) limit))')
checks=[
 ('one-reflection target is valid and merge time positive', '(and (<= 0 H1 (- SA 1)) (<= SA H2 (- P 1)) (= (mod (- H2 H1) 2) 0) (<= 1 d jA) (= (+ (- SA 1 H1) d) jA) (= (+ (- P 1 H2) d) MB))'),
 ('two-reflection block is valid whenever enabled', '(=> (< (+ jA delta) MA) (and (> delta 0) (<= 0 (- MA 1 jA delta) (- MA 1)) (= (+ (- MA 1 jA) jA 1) MA) (= (+ (- MA 1 jA delta) jA 1) (- MA delta)) (<= 0 (- delta 1) (- MA 1)) (= (+ (- delta 1) jB 1) jA) (= (+ (- MB 1 jB) jB 1) MB)))'),
 ('all roots covered by explicit candidates within sharp limit', '(or '+' '.join(opts)+')'),
]
if __name__=='__main__':
    for k,(name,condition) in enumerate(checks,1):
        q=B+'(assert (not '+condition+'))\n(check-sat)\n'
        Path(__file__).with_name(f'upper_{k}.smt2').write_text('; '+name+'\n'+q)
        ans=solve(q);print(k,name,ans,flush=True);assert ans=='unsat'
