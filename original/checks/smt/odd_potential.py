#!/usr/bin/env python3
"""Unbounded global certificate for the odd-size extremal family."""
from pathlib import Path
from global_potential import solve
BASE='''(set-logic QF_LIA)
(declare-const m Int)(declare-const i Int)(declare-const j Int)(declare-const r Int)(declare-const s Int)
(define-fun a () Int m)(define-fun b () Int (+ m 1))
(define-fun L ((i Int)) Int (ite (= i 0) a b))
(define-fun M ((i Int)) Int (* 2 (L i)))
(define-fun ja () Int (ite (= (mod m 2) 0) (- m 1) m))
(define-fun jb () Int (- ja 2))
(define-fun entry ((i Int)) Int (ite (= i 0) ja jb))
(define-fun KB () Int (- (+ (* 2 m) 1) ja))
(define-fun KA () Int (+ KB 2))
(define-fun abs1 ((x Int)) Int (ite (>= x 0) x (- x)))
(define-fun min1 ((x Int)(y Int)) Int (ite (<= x y) x y))
(define-fun max1 ((x Int)(y Int)) Int (ite (>= x y) x y))
(define-fun state ((i Int)(r Int)) Int (ite (< r (L i)) (- (L i) 1 r) (- r (L i))))
(define-fun exit ((i Int)) Int (mod (- (L i) 1) 2))
(define-fun letter ((i Int)(r Int)) Int (mod (+ 1 (exit i) r) 2))
(define-fun valid ((i Int)(r Int)) Bool (and (<= 0 i 1) (<= 0 r (- (M i) 1))))
(define-fun ni ((i Int)(r Int)) Int (ite (= r (- (M i) 1)) (- 1 i) i))
(define-fun nr ((i Int)(r Int)) Int (ite (= r (- (M i) 1)) (entry (- 1 i)) (+ r 1)))
(define-fun refl ((i Int)(r Int)) Int (- (M i) 1 r))
(define-fun diag ((i Int)(r Int)(j Int)(s Int)) Bool (and (= i j) (= (state i r) (state j s))))
(define-fun cross ((r Int)(s Int)) Int (abs1 (- s r 1)))
(define-fun d ((i Int)(r Int)(j Int)(s Int)) Int (ite (= i j) (abs1 (- r s)) (ite (= i 0) (cross r s) (cross s r))))
(define-fun good ((i Int)(r Int)(j Int)(s Int)) Bool (and (valid i r) (valid j s) (= (letter i r) (letter j s)) (not (and (not (= i j)) (= (d i r j s) KA)))))
(define-fun root ((i Int)(r Int)(j Int)(s Int)) Bool (and (not (diag i r j s)) (or (and (= i 1) (= (state i r) 0)) (and (= j 1) (= (state j s) 0)))))
(define-fun gap ((i Int)(r Int)) Int (ite (= i 1) (- b 1 (state i r)) 0))
(define-fun canon ((r Int)(s Int)) Int (ite (> (- s r 1) 0) r (refl 0 r)))
(define-fun V ((i Int)(r Int)(j Int)(s Int)) Int
 (ite (diag i r j s) 0
  (ite (and (= i 0) (= j 0) (= (d i r j s) 2))
   (+ ja (min1 (min1 r s) (- (M 0) 1 (max1 r s))))
   (ite (and (not (= i j)) (= (d i r j s) KB))
    (- ja (ite (= i 0) (canon r s) (canon s r)))
    (+ (- (* 2 m) 2) (max1 (gap i r) (gap j s)))))))
; Original path graph: both start with a; A exit to B_2 (m odd) or B_3 (m even), B exit to A_0.
(define-fun step_path ((i Int)(x Int)(c Int)) Int (ite (and (= x (- (L i) 1)) (= c (exit i))) (- 1 i) i))
(define-fun step_pos ((i Int)(x Int)(c Int)) Int
 (ite (and (= x (- (L i) 1)) (= c (exit i))) (ite (= i 0) (ite (= (mod m 2) 0) 3 2) 0)
  (ite (and (< x (- (L i) 1)) (= c (mod x 2))) (+ x 1)
   (ite (and (> x 0) (= c (mod (- x 1) 2))) (- x 1) x))))
(assert (>= m 5))
'''
checks=[
('F matches original letter transition and flips letter','(valid i r)','(and (= (ni i r) (step_path i (state i r) (letter i r))) (= (state (ni i r) (nr i r)) (step_pos i (state i r) (letter i r))) (valid (ni i r) (nr i r)) (not (= (letter i r) (letter (ni i r) (nr i r)))))'),
('J preserves original state and flips next letter','(valid i r)','(and (= (state i (refl i r)) (state i r)) (valid i (refl i r)) (not (= (letter i r) (letter i (refl i r)))))'),
('initial pair is safe and has potential 3m-2','(and (valid i r) (valid j s) (= (letter i r) (letter j s)) (root i r j s))','(and (good i r j s) (= (V i r j s) (- (* 3 m) 2)))'),
('potential nonnegative and zero on diagonal','(good i r j s)','(and (>= (V i r j s) 0) (=> (diag i r j s) (= (V i r j s) 0)))'),
('F preserves safe invariant','(good i r j s)','(good (ni i r) (nr i r) (ni j s) (nr j s))'),
('J preserves safe invariant','(good i r j s)','(good i (refl i r) j (refl j s))'),
('F decreases potential by at most one','(good i r j s)','(<= (V i r j s) (+ 1 (V (ni i r) (nr i r) (ni j s) (nr j s))))'),
('J preserves potential','(good i r j s)','(= (V i r j s) (V i (refl i r) j (refl j s)))'),
]
if __name__=='__main__':
    for k,(name,a,b) in enumerate(checks,1):
        q=BASE+'(assert '+a+')\n(assert (not '+b+'))\n(check-sat)\n'
        Path(__file__).with_name(f'odd_{k}.smt2').write_text('; '+name+'\n'+q)
        ans=solve(q);print(k,name,ans,flush=True);assert ans=='unsat'
