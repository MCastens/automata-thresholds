#!/usr/bin/env python3
"""Unbounded QF_LIA audit. Requires Z3 executable or libz3 (via ctypes).
Every query asks for a counterexample with integer m >= 4, no upper bound.
This is a check of the local arithmetic proof obligations, not a formalization
of graph reachability or a proof-assistant verification of the full theorem.
"""
import ctypes as ct, ctypes.util, shutil, subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
BASE='''(set-logic QF_LIA)
(declare-const m Int)
(declare-const i Int)(declare-const j Int)
(declare-const r Int)(declare-const s Int)
(define-fun M () Int (* 2 m))
(define-fun abs1 ((x Int)) Int (ite (>= x 0) x (- x)))
(define-fun min1 ((x Int)(y Int)) Int (ite (<= x y) x y))
(define-fun state ((r Int)) Int (ite (< r m) (- m 1 r) (- r m)))
(define-fun exit ((i Int)) Int (ite (= i 0) (mod (- m 1) 2) 0))
(define-fun letter ((i Int)(r Int)) Int (mod (+ 1 (exit i) r) 2))
(define-fun valid ((i Int)(r Int)) Bool (and (<= 0 i 1) (<= 0 r (- M 1))))
(define-fun terminal ((r Int)) Bool (= r (- M 1)))
(define-fun ni ((i Int)(r Int)) Int (ite (terminal r) (- 1 i) i))
(define-fun nr ((i Int)(r Int)) Int (ite (terminal r) (ite (= i 0) (- m 3) (- m 1)) (+ r 1)))
(define-fun refl ((r Int)) Int (- M 1 r))
(define-fun type ((i Int)(j Int)) Int (ite (= i j) i 2))
(define-fun diag ((i Int)(r Int)(j Int)(s Int)) Bool (and (= i j) (= (state r) (state s))))
(define-fun d () Int (abs1 (- r s)))
(define-fun dd () Int (abs1 (- (nr i r) (nr j s))))
(define-fun tt () Int (type i j))
(define-fun tt2 () Int (type (ni i r) (ni j s)))
(define-fun collision () Bool (diag (ni i r) (nr i r) (ni j s) (nr j s)))
(define-fun pair () Bool (and (valid i r) (valid j s) (= (letter i r) (letter j s)) (not (diag i r j s)) (<= i j)))
(define-fun event () Bool (or (terminal r) (terminal s)))
(define-fun canon ((r Int)(s Int)) Int (ite (< r s) r (refl r)))
(define-fun distA ((r Int)(s Int)) Int (min1 (min1 r s) (- M 1 (ite (>= r s) r s))))
(define-fun pospotential ((i Int)(r Int)) Int (ite (= i 1) (state r) m))
(assert (>= m 4))
'''
queries=[]
def add(name,assumptions,conclusion):
    queries.append((name,BASE+''.join(f'(assert {a})\n' for a in assumptions)+f'(assert (not {conclusion}))\n(check-sat)\n'))
add('F preserves validity and toggles letter', ['(valid i r)'], '(and (valid (ni i r) (nr i r)) (not (= (letter i r) (letter (ni i r) (nr i r)))))')
add('J preserves state and toggles letter',['(valid i r)'],'(and (valid i (refl r)) (= (state r) (state (refl r))) (not (= (letter i r) (letter i (refl r)))))')
add('same path separation is positive even',['pair','(= i j)'],'(and (> d 0) (= (mod d 2) 0) (<= d (- M 2)))')
add('reversible F preserves pair label and noncollision',['pair','(not event)'],'(and (= tt tt2) (= d dd) (not collision))')
add('J preserves pair label and noncollision',['pair'],'(and (= d (abs1 (- (refl r) (refl s)))) (not (diag i (refl r) j (refl s))))')
# Complete component-transition table (ordered by path label).
add('same A exit',['pair','event','(= tt 0)'],'(and (= tt2 2) (= dd (abs1 (- (+ m 3) d))) (not collision))')
add('same B exit',['pair','event','(= tt 1)'],'(and (= tt2 2) (= dd (abs1 (- (+ m 1) d))) (not collision))')
add('cross B-only exit',['pair','(= tt 2)','(terminal s)','(not (terminal r))'],'(and (= tt2 0) (= dd (abs1 (- (+ m 1) d))) (= collision (= dd 0)))')
add('cross A-only exit',['pair','(= tt 2)','(terminal r)','(not (terminal s))'],'(and (= tt2 1) (= dd (abs1 (- (+ m 3) d))) (= collision (= dd 0)))')
add('cross simultaneous exit',['pair','(= tt 2)','(terminal r)','(terminal s)'],'(and (= tt2 2) (= dd 2) (not collision))')
add('initial root cross difference <= m',['pair','(= tt 2)','(= (state s) 0)'],'(<= d m)')
add('C_m+3 no entrance',['pair','event'],'(not (and (= tt2 2) (= dd (+ m 3))))')
add('C_m+1 only entrance from A2',['pair','event','(= tt2 2)','(= dd (+ m 1))'],'(and (= tt 0) (= d 2))')
add('A2 entrances only from C_m-1 or C_m+3',['pair','event','(= tt2 0)','(= dd 2)'],'(and (= tt 2) (or (= d (- m 1)) (= d (+ m 3))))')
add('all merger exits',['pair','collision'],'(and (= tt 2) (or (and (terminal s) (= d (+ m 1))) (and (terminal r) (= d (+ m 3)))))')
add('A2 exits only to C_m+1',['pair','event','(= tt 0)','(= d 2)'],'(and (= tt2 2) (= dd (+ m 1)))')
add('C_m-1 to A2: endpoint and entry distances',['pair','event','(= tt 2)','(= d (- m 1))','(= tt2 0)','(= dd 2)'],'(and (= (state r) 0) (= (state s) (- m 1)) (= (distA (nr i r) (nr j s)) (- m 2)))')
add('single-state first-entrance potential increases at most one',['(valid i r)'],'(<= (pospotential (ni i r) (nr i r)) (+ (pospotential i r) 1))')
add('first-entrance potential invariant under J',['(valid i r)'],'(= (pospotential i r) (pospotential i (refl r)))')
add('A2 distance invariant under J',['pair','(= tt 0)','(= d 2)'],'(= (distA r s) (distA (refl r) (refl s)))')
add('A2 reversible distance decreases at most one',['pair','(= tt 0)','(= d 2)','(not event)'],'(>= (distA (nr i r) (nr j s)) (- (distA r s) 1))')
add('A2 exit requires distance zero',['pair','(= tt 0)','(= d 2)','event'],'(= (distA r s) 0)')
# On exit from A the cross pair is ordered B,A or A,B depending on which member exits.
add('A2 exit enters canonical C_m+1 at 1',['pair','(= tt 0)','(= d 2)','event'],'(= (ite (= (ni i r) 0) (canon (nr i r) (nr j s)) (canon (nr j s) (nr i r))) 1)')
add('C_m+1 canonical coordinate invariant under J',['pair','(= tt 2)','(= d (+ m 1))'],'(= (canon r s) (canon (refl r) (refl s)))')
add('C_m+1 reversible canonical coordinate changes by at most one',['pair','(= tt 2)','(= d (+ m 1))','(not event)'],'(<= (abs1 (- (canon (+ r 1) (+ s 1)) (canon r s))) 1)')
add('C_m+1 merger requires canonical coordinate m-2',['pair','(= tt 2)','(= d (+ m 1))','collision'],'(= (canon r s) (- m 2))')
# Matching word: phase start ell for B0 and A_(m-2), first m instructions.
# B0 phase m, next letter ell; A_(m-2) phase 1, next letter ell.
add('upper witness initial phases',['(= r 1)','(= s m)'],'(and (= (state r) (- m 2)) (= (state s) 0) (= (letter 0 r) (exit 0)) (= (letter 1 s) (exit 0)))')
add('upper witness first block reaches A2',['(= r (+ m 1))','(= s (- m 1))'],'(and (= (state r) 1) (= (state s) 0) (= (abs1 (- r s)) 2))')
# Correct pre-exit A2 phases M-3,M-1, then (A,M-2),(B,m-3).
add('upper witness second block exit phases',['(= i 0)','(= j 0)','(= r (- M 3))','(= s (- M 1))'],'(and (= (ni i r) 0) (= (nr i r) (- M 2)) (= (ni j s) 1) (= (nr j s) (- m 3)))')
add('upper witness J and final F block align',['(= r (- M 2))','(= s (- m 3))'],'(and (= (+ (refl r) (- m 3)) (- m 2)) (= (+ (refl s) (- m 3)) (- M 1)))')
add('upper witness final exit merges',['(= i 0)','(= j 1)','(= r (- m 2))','(= s (- M 1))'],'collision')

def solve(q):
    exe=shutil.which('z3')
    if exe:return subprocess.check_output([exe,'-in'],input=q.encode(),text=False).decode().strip()
    lib=ctypes.util.find_library('z3')
    if not lib:raise RuntimeError('Install Z3 or libz3')
    z=ct.CDLL(lib);z.Z3_mk_config.restype=ct.c_void_p
    z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
    z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];z.Z3_eval_smtlib2_string.restype=ct.c_char_p
    z.Z3_del_config.argtypes=[ct.c_void_p];z.Z3_del_context.argtypes=[ct.c_void_p]
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    out=z.Z3_eval_smtlib2_string(ctx,q.encode()).decode().strip();z.Z3_del_context(ctx);return out

def main():
    results=[];outdir=D/'smt_queries';outdir.mkdir(exist_ok=True)
    for k,(name,q) in enumerate(queries,1):
        (outdir/f'{k:02}.smt2').write_text('; '+name+'\n'+q)
        ans=solve(q);print(k,name,ans,flush=True);results.append(f'{k:02} {name}: {ans}')
    (D/'symbolic_results.txt').write_text('\n'.join(results)+'\n')
    assert all(x.endswith(': unsat') for x in results)
if __name__=='__main__':main()
