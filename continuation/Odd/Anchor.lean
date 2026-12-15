import Words
namespace Physical.Odd
theorem anchor (m : Int) (hm : m ≥ 5) :
    ∃ (p : Point) (w : List Bool), valid m 1 p ∧ p ≠ (true,0) ∧
      run m 1 (true,0) w = p ∧ run m 1 p w = p ∧
      (w.length : Int) = 4*m-4+extra m 1 := by
  let j := m-2+extra m 1
  have hj : 0 ≤ j ∧ j < m := by unfold j extra; split <;> omega
  let p := pos m 1 false (u m 1+2-m-1)
  have ep : p = (false,j) := by
    simp [p,j,pos,size,u,extra]
    repeat' first | split | omega
  have ret : run m 1 (false,0) (alt 0 j.toNat) = p := by
    have a := along m 1 false m 0 j.toNat (by omega)
      (by simp [size]; omega) (by simp [baseBit,size]; omega)
    rw [ep]
    simpa [pos,size,show ¬m+j.toNat<m by omega,show (j.toNat : Int) = j by omega,
      show m+j-m=j by omega,show ¬m+j<m by omega] using a
  have hh : (1:Int)=0 ∨ (1:Int)=1 := .inr rfl
  refine ⟨p,witness m 1 ++ alt 0 j.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ep]; simpa [valid,size]
  · simp [ep]
  · unfold witness
    rw [join,join,join,seg0 m 1 hm hh,seg2 m 1 hm hh,seg4 m 1 hm hh,ret]
  · unfold witness p
    rw [join,join,join,seg1 m 1 hm hh,seg3 m 1 hm hh,seg5 m 1 hm hh,ret]
  · simp [witness,seg,len_alt,u,j,extra]
    split <;> omega

#print axioms anchor
end Physical.Odd
