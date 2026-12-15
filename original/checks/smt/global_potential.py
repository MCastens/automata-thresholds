#!/usr/bin/env python3
"""Standalone, unbounded QF_LIA certificate for T_m. Requires libz3 or z3.
The global induction is: safe invariant and nonnegative potential, decreasing
by at most one on every common letter and unchanged by J. No finite cutoff.
"""
import ctypes as ct, ctypes.util, shutil, subprocess
from pathlib import Path
BASE='''(set-logic QF_LIA)
(declare-const m Int)
(declare-const i Int)(declare-const j Int)
(declare-const r Int)(declare-const s Int)
(define-fun M () Int (* 2 m))
(define-fun abs1 ((x Int)) Int (ite (>= x 0) x (- x)))
(define-fun min1 ((x Int)(y Int)) Int (ite (<= x y) x y))
(define-fun max1 ((x Int)(y Int)) Int (ite (>= x y) x y))
(define-fun state ((r Int)) Int (ite (< r m) (- m 1 r) (- r m)))
(define-fun exit ((i Int)) Int (ite (= i 0) (mod (- m 1) 2) 0))
(define-fun letter ((i Int)(r Int)) Int (mod (+ 1 (exit i) r) 2))
(define-fun valid ((i Int)(r Int)) Bool (and (<= 0 i 1) (<= 0 r (- M 1))))
(define-fun ni ((i Int)(r Int)) Int (ite (= r (- M 1)) (- 1 i) i))
(define-fun nr ((i Int)(r Int)) Int (ite (= r (- M 1)) (ite (= i 0) (- m 3) (- m 1)) (+ r 1)))
(define-fun refl ((r Int)) Int (- M 1 r))
(define-fun diag ((i Int)(r Int)(j Int)(s Int)) Bool (and (= i j) (= (state r) (state s))))
(define-fun good ((i Int)(r Int)(j Int)(s Int)) Bool (and (valid i r) (valid j s) (= (letter i r) (letter j s)) (not (and (not (= i j)) (= (abs1 (- r s)) (+ m 3))))))
(define-fun root ((i Int)(r Int)(j Int)(s Int)) Bool (and (not (diag i r j s)) (or (and (= i 1) (= (state r) 0)) (and (= j 1) (= (state s) 0)))))
(define-fun gap ((i Int)(r Int)) Int (ite (= i 1) (- m 1 (state r)) 0))
(define-fun canon ((r Int)(s Int)) Int (ite (< r s) r (refl r)))
(define-fun V ((i Int)(r Int)(j Int)(s Int)) Int
 (ite (diag i r j s) 0
  (ite (and (= i 0) (= j 0) (= (abs1 (- r s)) 2))
   (+ (- m 1) (min1 (min1 r s) (- M 1 (max1 r s))))
   (ite (and (not (= i j)) (= (abs1 (- r s)) (+ m 1)))
    (- m 1 (ite (= i 0) (canon r s) (canon s r)))
    (+ (- (* 2 m) 2) (max1 (gap i r) (gap j s)))))))
; Independent original-state transition functions, for checking the phase model.
(define-fun first ((i Int)) Int (ite (= i 0) 0 (mod (- m 1) 2)))
(define-fun step_path ((i Int)(x Int)(a Int)) Int (ite (and (= x (- m 1)) (= a (exit i))) (- 1 i) i))
(define-fun step_pos ((i Int)(x Int)(a Int)) Int
 (ite (and (= x (- m 1)) (= a (exit i))) (ite (= i 0) 2 0)
  (ite (and (< x (- m 1)) (= a (mod (+ x (first i)) 2))) (+ x 1)
   (ite (and (> x 0) (= a (mod (+ x -1 (first i)) 2))) (- x 1) x))))
(assert (>= m 4))
'''
checks=[
('F matches original letter transition and flips letter','(valid i r)','(and (= (ni i r) (step_path i (state r) (letter i r))) (= (state (nr i r)) (step_pos i (state r) (letter i r))) (valid (ni i r) (nr i r)) (not (= (letter i r) (letter (ni i r) (nr i r)))))'),
('J preserves original state and flips next letter','(valid i r)','(and (= (state (refl r)) (state r)) (valid i (refl r)) (not (= (letter i r) (letter i (refl r)))))'),
('initial pair is safe and has potential 3m-3','(and (valid i r) (valid j s) (= (letter i r) (letter j s)) (root i r j s))','(and (good i r j s) (= (V i r j s) (- (* 3 m) 3)))'),
('potential nonnegative and zero on diagonal','(good i r j s)','(and (>= (V i r j s) 0) (=> (diag i r j s) (= (V i r j s) 0)))'),
('F preserves safe invariant','(good i r j s)','(good (ni i r) (nr i r) (ni j s) (nr j s))'),
('J preserves safe invariant','(good i r j s)','(good i (refl r) j (refl s))'),
('F decreases potential by at most one','(good i r j s)','(<= (V i r j s) (+ 1 (V (ni i r) (nr i r) (ni j s) (nr j s))))'),
('J preserves potential','(good i r j s)','(= (V i r j s) (V i (refl r) j (refl s)))'),
]
def solve(q):
    exe=shutil.which('z3')
    if exe:return subprocess.check_output([exe,'-in'],input=q.encode()).decode().strip()
    lib=ctypes.util.find_library('z3')
    if not lib:raise RuntimeError('Install Z3 or libz3')
    z=ct.CDLL(lib);z.Z3_mk_config.restype=ct.c_void_p
    z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
    z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];z.Z3_eval_smtlib2_string.restype=ct.c_char_p
    z.Z3_del_config.argtypes=[ct.c_void_p];z.Z3_del_context.argtypes=[ct.c_void_p]
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    out=z.Z3_eval_smtlib2_string(ctx,q.encode()).decode().strip();z.Z3_del_context(ctx);return out
if __name__=='__main__':
    for k,(name,a,b) in enumerate(checks,1):
        q=BASE+'(assert '+a+')\n(assert (not '+b+'))\n(check-sat)\n'
        Path(__file__).with_name(f'global_{k}.smt2').write_text('; '+name+'\n'+q)
        ans=solve(q);print(k,name,ans,flush=True);assert ans=='unsat'
