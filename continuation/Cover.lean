import Std
namespace Cover
variable {X A : Type}
theorem count (R : X → Nat → Prop) (uniq : ∀ x i j, R x i → R x j → i=j)
    (l : List X) (m : Nat) (h : ∀ j, 1≤j → j≤m → ∃ x ∈ l, R x j) : m ≤ l.length := by
  classical
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    obtain ⟨x,hx,e⟩ := h (m+1) (by omega) (by omega)
    have a := ih (l.erase x) (by
      intro j b c
      obtain ⟨y,hy,f⟩ := h j b (by omega)
      have ne : y ≠ x := by
        intro t
        subst y
        have := uniq x _ _ e f
        omega
      exact ⟨y,List.mem_erase_of_ne ne |>.mpr hy,f⟩)
    have := List.length_erase_of_mem hx
    have : 0 < l.length := List.length_pos_of_mem hx
    omega
def run (δ : X → A → X) (w : List A) (x : X) := w.foldl δ x
variable (δ : X → A → X)
def dist (p : X × X) (j : Nat) :=
  (∃ v, (v : List A).length=j ∧ run δ v p.1=run δ v p.2) ∧
  ∀ v, run δ v p.1=run δ v p.2 → j≤v.length
def reach (q : X) (L : Nat) (x y : X) :=
  ∃ z, z≠q ∧ ∃ u, (u : List A).length≤L ∧ run δ u q=x ∧ run δ u z=y
theorem bound (q : X) (L : Nat) (miss : List (X × X))
    (cover : ∀ x y, x≠y → (x,y) ∈ miss ∨ (y,x) ∈ miss ∨ reach δ q L x y ∨ reach δ q L y x)
    (x y : X) (r : reach δ q L x y) (w : List A) (e : run δ w x=run δ w y) :
    ∃ z, z≠q ∧ ∃ v, (v : List A).length ≤ L+miss.length+1 ∧ run δ v q=run δ v z := by
  induction w using WellFounded.induction (measure (fun u : List A => u.length)).wf generalizing x y with
  | h w ih =>
    by_cases shorter : ∃ v : List A, v.length<w.length ∧ ∃ a b, reach δ q L a b ∧ run δ v a=run δ v b
    · obtain ⟨v,hv,a,b,s,t⟩ := shorter
      exact ih v hv a b s t
    have c : w.length-1 ≤ miss.length := by
      apply count (dist δ)
      · intro p i j u v
        obtain ⟨a,ha,ea⟩ := u.1
        obtain ⟨b,hb,eb⟩ := v.1
        have := u.2 b eb
        have := v.2 a ea
        omega
      intro j lo hi
      let u := w.take (w.length-j)
      let v := w.drop (w.length-j)
      have uv : u++v=w := List.take_append_drop _ _
      have hj : v.length=j := by simp [v];omega
      have hu : u.length+j=w.length := by rw [← hj,← List.length_append,uv]
      let a := run δ u x
      let b := run δ u y
      have ev : run δ v a=run δ v b := by rw [← uv] at e;simpa [a,b,run] using e
      have d : dist δ (a,b) j := by
        refine ⟨⟨v,hj,ev⟩,?_⟩
        intro f ef
        apply Classical.byContradiction
        intro hn
        apply shorter
        exact ⟨u++f,by rw [List.length_append];omega,x,y,r,by simpa [run,a,b] using ef⟩
      have ne : a≠b := fun h => by have := d.2 [] h;simp at this;omega
      rcases cover a b ne with h|h|h|h
      · exact ⟨_,h,d⟩
      · exact ⟨_,h,⟨v,hj,ev.symm⟩,fun f ef => d.2 f ef.symm⟩
      · exact False.elim (shorter ⟨v,by omega,a,b,h,ev⟩)
      · exact False.elim (shorter ⟨v,by omega,b,a,h,ev.symm⟩)
    obtain ⟨z,hz,u,hu,rfl,rfl⟩ := r
    exact ⟨z,hz,u++w,by rw [List.length_append];omega,by simpa [run] using e⟩
#print axioms bound
end Cover
