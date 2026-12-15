import CycleWitness
import Attainment
import Gateway
import Bridge
import RecurrenceBounds

namespace Physical.Odd

def family (m : Nat) (hm : 5≤m) : Family := ⟨m,1,hm,by decide⟩

theorem finiteThreshold (m : Nat) (hm : 5≤m) :
    let f := family m hm
    (∃ w, RecurrenceBounds.anchored f.machine f.root w ∧
      (w.length:Int)=4*(m:Int)-4+extra m 1) ∧
    ∀ w, RecurrenceBounds.anchored f.machine f.root w →
      4*(m:Int)-4+extra m 1 ≤ (w.length:Int) := by
  let f := family m hm
  have rt : f.point f.root = root := f.root_eq
  obtain ⟨⟨p,w,⟨hp,ne,a,b⟩,len⟩,lb⟩ := exactAnchoredThreshold m (by omega)
  constructor
  · obtain ⟨x,hx⟩ := f.onto p hp
    refine ⟨w,⟨x,?_ ,?_ ,?_⟩,len⟩
    · intro h
      apply ne
      rw [←hx,h,rt]
    · apply f.inj
      change f.point (Alycon.run f.machine f.root w) = f.point x
      rw [f.exec,rt,hx]
      exact a
    · apply f.inj
      change f.point (Alycon.run f.machine x w) = f.point x
      rw [f.exec,hx]
      exact b
  · intro w ⟨x,ne,a,b⟩
    apply lb (f.point x) w
    refine ⟨f.ok x,fun h => ne (f.inj (h.trans rt.symm)),?_ ,?_⟩
    · change Alycon.run f.machine f.root w=x at a
      have h := congrArg f.point a
      rw [f.exec,rt] at h
      exact h
    · change Alycon.run f.machine x w=x at b
      have h := congrArg f.point b
      rw [f.exec] at h
      exact h

#print axioms finiteThreshold

theorem iterateProjection (m : Nat) (hm : 5≤m) (w : List Bool) (x : Fin (family m hm).n)
    (k : Nat) :
    (family m hm).point (Return.it (RecurrenceBounds.action (family m hm).machine w) x k) =
    Return.it (fun p => run m 1 p w) ((family m hm).point x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Return.it,Return.it,RecurrenceBounds.action,(family m hm).exec,ih]
    rfl

/-- The minimum cost over words for which the root is transient and positive
powers which reach a recurrent state. The witness reaches the cycle in one
application. The lower bound applies to every word and every such power. -/
theorem finiteRecurrenceCost (m : Nat) (hm : 5≤m) :
    let f := family m hm
    let q := f.root
    let D := f.machine
    (∃ w : List Bool, w.length=3*m-2 ∧
      ¬FiniteOrbit.recurrent (RecurrenceBounds.action D w) q ∧
      FiniteOrbit.recurrent (RecurrenceBounds.action D w)
        (Return.it (RecurrenceBounds.action D w) q 1)) ∧
    ∀ w : List Bool, ¬FiniteOrbit.recurrent (RecurrenceBounds.action D w) q →
      ∀ k, FiniteOrbit.recurrent (RecurrenceBounds.action D w)
        (Return.it (RecurrenceBounds.action D w) q k) → 3*m-2 ≤ w.length*k := by
  let f := family m hm
  let w := recurrentWord m
  have rt : f.point f.root = root := f.root_eq
  obtain ⟨transient,cyc⟩ := depthOne m (by omega)
  constructor
  · have len := wordLength m (by omega)
    refine ⟨w,by dsimp [w]; omega,?_ ,?_⟩
    · intro recur
      obtain ⟨n,pos,e⟩ := recur
      change Return.it (RecurrenceBounds.action f.machine w) f.root n = f.root at e
      apply transient
      refine ⟨n,pos,?_⟩
      have projected := congrArg f.point e
      rw [iterateProjection,rt] at projected
      exact projected
    · obtain ⟨n,pos,e⟩ := cyc
      refine ⟨n,pos,?_⟩
      change Return.it (RecurrenceBounds.action f.machine w)
        (Return.it (RecurrenceBounds.action f.machine w) f.root 1) n =
        Return.it (RecurrenceBounds.action f.machine w) f.root 1
      apply f.inj
      rw [iterateProjection,iterateProjection,rt]
      exact e
  · intro a nonperiodic k reached
    obtain ⟨v,len,h⟩ := RecurrenceBounds.compressByDepth f.machine f.root a k nonperiodic reached
    have lower := f.bound v h
    have n : f.n=2*m+1 := rfl
    rw [n,len] at lower
    omega

#print axioms finiteRecurrenceCost
end Physical.Odd
