import Automata
import FiniteOrbit

namespace RecurrenceBounds
open Alycon Return FiniteOrbit
variable {n : Nat} (D : Alycon.DFA n)

def action (w : Word) (x : Fin n) := Alycon.run D x w

theorem actionFold (w : Word) (x : Fin n) :
    action D w x = w.foldl D x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (D x a)

def anchored (q : Fin n) (w : Word) :=
  ∃ p, p≠q ∧ action D w q=p ∧ action D w p=p

theorem shortPath (x y : Fin n) (w : Word) (endAt : action D w x = y) :
    ∃ u, action D u x = y ∧ u.length ≤ n-1 := by
  obtain ⟨len,⟨u,l,e⟩,minimal⟩ := positiveMinimum
    (fun k => ∃ a : Word, a.length=k ∧ action D a x=y) w.length ⟨w,rfl,endAt⟩
  subst len
  let dist := fun p k => (∃ v : Word, v.length=k ∧ action D v p=y) ∧
    ∀ v : Word, action D v p=y → k≤v.length
  have uniq (p : Fin n) (i j : Nat) (a : dist p i) (b : dist p j) : i=j := by
    obtain ⟨⟨v,vlen,ev⟩,mv⟩ := a
    obtain ⟨⟨t,tlen,et⟩,mt⟩ := b
    have ei := mv t et
    have ej := mt v ev
    omega
  have h : u.length+1 ≤ (List.finRange n).length := by
    apply Cover.count (fun p k => 0<k ∧ dist p (k-1))
    · intro p i j a b
      have eq := uniq p _ _ a.2 b.2
      have hi := a.1
      have hj := b.1
      omega
    · intro j pos bound
      let front := u.take (u.length-(j-1))
      let back := u.drop (u.length-(j-1))
      have split : front++back=u := List.take_append_drop _ _
      have blen : back.length=j-1 := by simp [back];omega
      have comb : front.length+back.length=u.length := by rw [←List.length_append,split]
      have eback : action D back (action D front x)=y := by
        rw [←split] at e
        exact (run_append D x front back).symm.trans e
      refine ⟨action D front x,?_,pos,⟨back,blen,eback⟩,?_⟩
      · simp [List.finRange,List.mem_ofFn]
      · intro v finish
        have z := minimal (front++v).length
          ⟨front++v,rfl,(run_append D x front v).trans finish⟩
        rw [List.length_append] at z
        omega
  simp at h
  exact ⟨u,e,by omega⟩

theorem anchoredExtension (conn : Strong D) (q : Fin n) (w : Word) (h : Merges D q w) :
    ∃ u, anchored D q u ∧ u.length ≤ w.length+n-1 := by
  obtain ⟨p,ne,e⟩ := h
  obtain ⟨v,atP⟩ := conn (run D q w) p
  obtain ⟨z,ez,len⟩ := shortPath D (run D q w) p v atP
  refine ⟨w++z,⟨p,ne,?_ ,?_⟩,?_⟩
  · exact (run_append D q w z).trans ez
  · rw [action,run_append,←e]
    exact ez
  · rw [List.length_append]
    have hq := q.isLt
    omega

theorem anchoredDepthOne (q : Fin n) (w : Word) (h : anchored D q w) :
    ¬ recurrent (action D w) q ∧ recurrent (action D w) (it (action D w) q 1) := by
  obtain ⟨p,ne,e,f⟩ := h
  have stays (i : Nat) : it (action D w) q (i+1)=p := by
    induction i with
    | zero => exact e
    | succ i ih => exact (congrArg (action D w) ih).trans f
  refine ⟨?_,⟨1,by decide,?_⟩⟩
  · intro ⟨k,l,ret⟩
    rw [show k=k-1+1 by omega,stays] at ret
    exact ne ret
  · change action D w (action D w q)=action D w q
    rw [e,f]

theorem compressByDepth (q : Fin n) (w : Word) (d : Nat)
    (transient : ¬recurrent (action D w) q)
    (entry : recurrent (action D w) (it (action D w) q d)) :
    ∃ a, a.length=w.length*d ∧ Merges D q a := by
  obtain ⟨k,pos,e⟩ := entry
  obtain ⟨p,hp,len,h⟩ := Return.merge D w q d k pos (action D w) (funext (actionFold D w))
    (fun i pos eq => transient ⟨i,pos,eq⟩) e
  refine ⟨pow w d,len,p,hp,?_⟩
  change action D (pow w d) q = action D (pow w d) p
  rw [actionFold,actionFold,h]

#print axioms shortPath
#print axioms anchoredExtension
#print axioms anchoredDepthOne
#print axioms compressByDepth
end RecurrenceBounds
