import Gateway
import FiniteOrbit
namespace Physical.Odd
set_option maxHeartbeats 5000000

def exitTime (m : Int) (i : Bool) (x c : Int) :=
  if x%2=c%2 then size m 1 i-x else size m 1 i+x+1

theorem altAdd (c : Int) (a b : Nat) :
    alt c (a+b)=alt c a ++ alt (c+a) b := by
  induction a generalizing c with
  | zero => simp [alt]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,alt,alt,ih]
    simp only [List.cons_append,Int.natCast_succ]
    congr 3
    omega

theorem altMod (c d : Int) (h : c%2=d%2) (n : Nat) : alt c n=alt d n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    rw [alt,alt,h,ih (c+1) (d+1) (by omega)]

theorem remain (m : Int) (i : Bool) (x c n : Int) (h : valid m 1 (i,x))
    (hn : 0≤n ∧ n<exitTime m i x c) :
    run m 1 (i,x) (alt c n.toNat) =
      (i,if x%2=c%2 then x+n else max (x-n) (n-x-1)) := by
  let S := size m 1 i
  have base : baseBit m 1 i = S := by simp [baseBit,S]
  have lo : 0≤x := h.1
  have hi : x<S := h.2
  have nn : (n.toNat:Int)=n := Int.toNat_of_nonneg hn.1
  have up : n < (if x%2=c%2 then S-x else S+x+1) := hn.2
  by_cases f : x%2=c%2
  · rw [if_pos f] at up ⊢
    have src : pos m 1 i (S+x)=(i,x) := by simp [pos,←show S=size m 1 i from rfl,show ¬S+x<S by omega] <;> omega
    have dst : pos m 1 i (S+x+(n.toNat:Int))=(i,x+n) := by
      rw [nn]
      simp [pos,←show S=size m 1 i from rfl,show ¬S+x+n<S by omega] <;> omega
    exact src ▸ (along m 1 i (S+x) c n.toNat (by omega) (by rw [nn]; change S+x+n<2*S; omega)
      (by rw [base];omega)).trans dst
  · rw [if_neg f] at up ⊢
    have src : pos m 1 i (S-1-x)=(i,x) := by
      simp only [pos,←show S=size m 1 i from rfl,if_pos (show S-1-x<S by omega)]
      congr 1
      omega
    have dst : pos m 1 i (S-1-x+(n.toNat:Int))=(i,max (x-n) (n-x-1)) := by
      rw [nn]
      simp only [pos,←show S=size m 1 i from rfl,Int.max_def]
      congr 1
      split <;> split <;> omega
    exact src ▸ (along m 1 i (S-1-x) c n.toNat (by omega) (by rw [nn]; change S-1-x+n<2*S; omega)
      (by rw [base];omega)).trans dst

theorem exitLeg (m : Int) (i : Bool) (x c : Int) (h : valid m 1 (i,x)) :
    run m 1 (i,x) (alt c (exitTime m i x c).toNat) =
      (!i,if i then 0 else 2+extra m 1) := by
  let n := exitTime m i x c
  have posN : 0<n := by have hx : x<size m 1 i := h.2; have hz : 0≤x := h.1; unfold n exitTime; split <;> omega
  have sum : n.toNat = (n-1).toNat+1 := by omega
  change run m 1 (i,x) (alt c n.toNat) = _
  rw [sum,altAdd,join]
  have pre := remain m i x c (n-1) h ⟨by omega,by exact (show n-1<n by omega)⟩
  have before : run m 1 (i,x) (alt c (n-1).toNat) = (i,size m 1 i-1) := by
    rw [pre]
    simp only [n,exitTime]
    have lo : 0≤x := h.1
    have hi : x<size m 1 i := h.2
    split <;> simp [Int.max_def] <;> repeat' first | omega | split | (congr 1 <;> omega)
  rw [before]
  have par : (c+((n-1).toNat:Int))%2=(size m 1 i-1)%2 := by
    rw [Int.toNat_of_nonneg (by omega : 0≤n-1)]
    unfold n exitTime
    split <;> omega
  simp [alt,run,step,size,par]
  cases i <;> simp [size] at * <;>
    repeat' first | omega | rfl | split | (simp_all <;> omega)

theorem through (m : Int) (i : Bool) (x c n : Int)
    (h : valid m 1 (i,x)) (hn : exitTime m i x c≤n) :
    run m 1 (i,x) (alt c n.toNat) =
      run m 1 (!i,if i then 0 else 2+extra m 1)
        (alt (c+exitTime m i x c) (n-exitTime m i x c).toNat) := by
  have nz : 0≤exitTime m i x c := by
    have lo : 0≤x := h.1
    have hi : x<size m 1 i := h.2
    unfold exitTime
    split <;> omega
  rw [show n.toNat=(exitTime m i x c).toNat+(n-exitTime m i x c).toNat by omega,
    altAdd,join,exitLeg m i x c h,Int.toNat_of_nonneg nz]


theorem stayAt (m : Int) (i : Bool) (x c n y : Int) (h : valid m 1 (i,x))
    (hn : 0≤n ∧ n<exitTime m i x c)
    (hy : (if x%2=c%2 then x+n else max (x-n) (n-x-1))=y) :
    run m 1 (i,x) (alt c n.toNat)=(i,y) := by rw [remain m i x c n h hn,hy]

theorem exitAt (m : Int) (i : Bool) (x c n : Int)
    (j : Bool) (y next rest : Int) (h : valid m 1 (i,x))
    (rem : n-exitTime m i x c=rest) (nonneg : 0≤rest)
    (par : (c+exitTime m i x c)%2=next%2)
    (dst : (!i,if i then 0 else 2+extra m 1)=(j,y)) :
    run m 1 (i,x) (alt c n.toNat)=run m 1 (j,y) (alt next rest.toNat) := by
  rw [through m i x c n h (by omega),rem,altMod _ _ par,dst]

def recurrentWord (m : Int) : List Bool :=
  alt 0 (2*m-1+extra m 1).toNat ++ alt (extra m 1) (m-1-extra m 1).toNat

/-- Evaluate a leg using the displayed polynomials. All conditions reduce to
the endpoint range, parity and linear inequalities. -/
macro "leg_arith" : tactic => `(tactic|
  (try simp_all [valid, size, exitTime, extra, Int.max_def]) <;>
    (repeat' first | omega | split))

theorem wordLength (m : Int) (hm : m≥5) :
    ((recurrentWord m).length:Int)=3*m-2 := by
  have e : extra m 1=0 ∨ extra m 1=1 := by unfold extra; split <;> simp
  simp [recurrentWord,len_alt]
  omega

theorem rootOdd (m : Int) (hm : m≥5) (parity : m%2=1) :
    run m 1 (true,0) (recurrentWord m) = (false,0) := by
  have hep : extra m 1=0 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,0) (alt 0 (2*m-1).toNat) = (false,m-2) := by
    rw [exitAt m true (0) 0 (2*m-1) false (0) 0 (m-2) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [stayAt m false (0) 0 (m-2) (m-2) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(0:Int)=2*m-1 by omega,first,show m-1-(0:Int)=m-1 by omega]
  rw [stayAt m false (m-2) 0 (m-1) (0) (by leg_arith) (by leg_arith) (by leg_arith)]

theorem a0Odd (m : Int) (hm : m≥5) (parity : m%2=1) :
    run m 1 (false,0) (recurrentWord m) = (true,2) := by
  have hep : extra m 1=0 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (false,0) (alt 0 (2*m-1).toNat) = (true,m-4) := by
    rw [exitAt m false (0) 0 (2*m-1) true (2) 1 (m-1) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [stayAt m true (2) 1 (m-1) (m-4) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(0:Int)=2*m-1 by omega,first,show m-1-(0:Int)=m-1 by omega]
  rw [stayAt m true (m-4) 0 (m-1) (2) (by leg_arith) (by leg_arith) (by leg_arith)]

theorem b2Odd (m : Int) (hm : m≥5) (parity : m%2=1) :
    run m 1 (true,2) (recurrentWord m) = (false,0) := by
  have hep : extra m 1=0 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,2) (alt 0 (2*m-1).toNat) = (true,2) := by
    rw [exitAt m true (2) 0 (2*m-1) false (0) 0 (m) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [exitAt m false (0) 0 (m) true (2) 1 (0) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]; rfl
  rw [show 2*m-1+(0:Int)=2*m-1 by omega,first,show m-1-(0:Int)=m-1 by omega]
  rw [exitAt m true (2) 0 (m-1) false (0) 0 (0) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]; rfl

theorem rootEven (m : Int) (hm : m≥5) (parity : m%2=0) :
    run m 1 (true,0) (recurrentWord m) = (false,0) := by
  have hep : extra m 1=1 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,0) (alt 0 (2*m).toNat) = (false,m-2) := by
    rw [exitAt m true (0) 0 (2*m) false (0) 1 (m-1) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [stayAt m false (0) 1 (m-1) (m-2) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
  rw [stayAt m false (m-2) 1 (m-2) (0) (by leg_arith) (by leg_arith) (by leg_arith)]

theorem a0Even (m : Int) (hm : m≥5) (parity : m%2=0) :
    run m 1 (false,0) (recurrentWord m) = (true,1) := by
  have hep : extra m 1=1 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (false,0) (alt 0 (2*m).toNat) = (true,m-4) := by
    rw [exitAt m false (0) 0 (2*m) true (3) 0 (m) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [stayAt m true (3) 0 (m) (m-4) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
  rw [stayAt m true (m-4) 1 (m-2) (1) (by leg_arith) (by leg_arith) (by leg_arith)]

theorem b2Even (m : Int) (hm : m≥5) (parity : m%2=0) :
    run m 1 (true,2) (recurrentWord m) = (false,0) := by
  have hep : extra m 1=1 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,2) (alt 0 (2*m).toNat) = (true,3) := by
    rw [exitAt m true (2) 0 (2*m) false (0) 1 (m+1) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [exitAt m false 0 1 (m+1) true 3 0 0 (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]; rfl
  rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
  rw [exitAt m true (3) 1 (m-2) false (0) 1 (0) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]; rfl

theorem ajEven (m : Int) (hm : m≥5) (parity : m%2=0) (j : Int) (jlo : 1≤j) (jhi : j≤m-3) (jOdd : j%2=1) :
    run m 1 (false,j) (recurrentWord m) = (true,j+2) := by
  by_cases last : j=m-3
  · subst j
    have hep : extra m 1=1 := by simp [extra,parity]
    rw [recurrentWord,join,hep]
    have first : run m 1 (false,m-3) (alt 0 (2*m).toNat) = (true,1) := by
      rw [exitAt m false (m-3) 0 (2*m) true 3 0 2 (by leg_arith) (by leg_arith)
        (by leg_arith) (by leg_arith) (by leg_arith)]
      rw [stayAt m true 3 0 2 1 (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
    rw [stayAt m true 1 1 (m-2) (m-3+2) (by leg_arith) (by leg_arith) (by leg_arith)]
  · have jshort : j≤m-5 := by omega
    have hep : extra m 1=1 := by simp [extra,parity]
    rw [recurrentWord,join,hep]
    have first : run m 1 (false,j) (alt 0 (2*m).toNat) = (true,m-j-5) := by
      rw [exitAt m false (j) 0 (2*m) true (3) 0 (m-j-1) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
      rw [stayAt m true (3) 0 (m-j-1) (m-j-5) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
    rw [stayAt m true (m-j-5) 1 (m-2) (j+2) (by leg_arith) (by leg_arith) (by leg_arith)]
  

theorem bjEven (m : Int) (hm : m≥5) (parity : m%2=0) (j : Int) (jlo : 1≤j) (jhi : j≤m-3) (jOdd : j%2=1) :
    run m 1 (true,j) (recurrentWord m) = (false,j) := by
  have hep : extra m 1=1 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,j) (alt 0 (2*m).toNat) = (false,m-j-3) := by
    rw [exitAt m true (j) 0 (2*m) false (0) 1 (m-j-2) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith) (by leg_arith)]
    rw [stayAt m false (0) 1 (m-j-2) (m-j-3) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
  rw [stayAt m false (m-j-3) 1 (m-2) (j) (by leg_arith) (by leg_arith) (by leg_arith)]

theorem bLastEven (m : Int) (hm : m≥5) (parity : m%2=0) :
    run m 1 (true,m-1) (recurrentWord m) = (true,2) := by
  have hep : extra m 1=1 := by simp [extra,parity]
  rw [recurrentWord,join,hep]
  have first : run m 1 (true,m-1) (alt 0 (2*m).toNat) = (true,m) := by
    rw [stayAt m true (m-1) 0 (2*m) (m) (by leg_arith) (by leg_arith) (by leg_arith)]
  rw [show 2*m-1+(1:Int)=2*m by omega,first,show m-1-(1:Int)=m-2 by omega]
  rw [stayAt m true (m) 1 (m-2) (2) (by leg_arith) (by leg_arith) (by leg_arith)]


def wordAction (m : Int) (p : Point) := run m 1 p (recurrentWord m)

theorem oddOrbit (m : Int) (hm : m≥5) (parity : m%2=1) :
    FiniteOrbit.recurrent (wordAction m) a0 := by
  refine ⟨2,by decide,?_⟩
  change wordAction m (wordAction m (false,0))=(false,0)
  rw [show wordAction m (false,0)=(true,2) from a0Odd m hm parity]
  exact b2Odd m hm parity

theorem evenToA0 (m : Int) (hm : m≥5) (parity : m%2=0) (k : Nat)
    (bound : 1≤m-1-2*(k:Int)) :
    Return.it (wordAction m) (true,m-1-2*(k:Int)) (2*k+2) = a0 := by
  induction k with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.zero_add]
    change wordAction m (wordAction m (true,m-1))=(false,0)
    rw [show wordAction m (true,m-1)=(true,2) from bLastEven m hm parity]
    exact b2Even m hm parity
  | succ k ih =>
    let j := m-1-2*(↑(k+1):Int)
    change Return.it (wordAction m) (true,j) (2*(k+1)+2)=a0
    have jlo : 1≤j := bound
    have jhi : j≤m-3 := by dsimp [j]; omega
    have jo : j%2=1 := by dsimp [j]; omega
    have step : Return.it (wordAction m) (true,j) 2 = (true,j+2) := by
      change wordAction m (wordAction m (true,j)) = _
      rw [show wordAction m (true,j)=(false,j) from bjEven m hm parity j jlo jhi jo]
      exact ajEven m hm parity j jlo jhi jo
    rw [show 2*(k+1)+2=2+(2*k+2) by omega,Return.add,step]
    rw [show j+2=m-1-2*(k:Int) by dsimp [j]; omega]
    exact ih (by dsimp [j] at jlo; omega)

theorem evenOrbit (m : Int) (hm : m≥5) (parity : m%2=0) :
    FiniteOrbit.recurrent (wordAction m) a0 := by
  let k := ((m-2)/2).toNat
  have e : m-1-2*(k:Int)=1 := by dsimp [k];omega
  refine ⟨1+(2*k+2),by omega,?_⟩
  rw [Return.add]
  have first : Return.it (wordAction m) a0 1 = (true,1) := a0Even m hm parity
  rw [first,←e]
  exact evenToA0 m hm parity k (by omega)

def cycleSet (m : Int) (p : Point) : Prop :=
  p=a0 ∨ p=(true,2) ∨
  (m%2=0 ∧ p.2%2=1 ∧ 1≤p.2 ∧ (if p.1 then p.2≤m-1 else p.2≤m-3))

theorem cycleClosed (m : Int) (hm : m≥5) (p : Point) (h : cycleSet m p) :
    cycleSet m (wordAction m p) := by
  rcases h with rfl|rfl|⟨even,odd,lo,hi⟩
  · by_cases even : m%2=0
    · rw [wordAction,a0,a0Even m hm even]
      exact Or.inr (Or.inr ⟨even,by decide,by decide,by simp;omega⟩)
    · rw [wordAction,a0,a0Odd m hm (by omega)]
      exact Or.inr (Or.inl rfl)
  · by_cases even : m%2=0
    · exact Or.inl (b2Even m hm even)
    · exact Or.inl (b2Odd m hm (by omega))
  · rcases p with ⟨i,j⟩
    cases i
    · have jhi : j≤m-3 := hi
      rw [wordAction,ajEven m hm even j lo jhi odd]
      exact Or.inr (Or.inr ⟨even,by dsimp at odd ⊢;omega,by dsimp at lo ⊢;omega,by simp;omega⟩)
    · have jhi : j≤m-1 := hi
      by_cases last : j=m-1
      · subst j
        exact Or.inr (Or.inl (bLastEven m hm even))
      · have jj : j≤m-3 := by change j%2=1 at odd;omega
        rw [wordAction,bjEven m hm even j lo jj odd]
        exact Or.inr (Or.inr ⟨even,odd,lo,jj⟩)

theorem depthOne (m : Int) (hm : m≥5) :
    ¬FiniteOrbit.recurrent (wordAction m) root ∧
    FiniteOrbit.recurrent (wordAction m) (Return.it (wordAction m) root 1) := by
  have first : Return.it (wordAction m) root 1 = a0 := by
    by_cases e : m%2=0
    · exact rootEven m hm e
    · exact rootOdd m hm (by omega)
  have noRoot : ¬cycleSet m root := by simp [cycleSet,root,a0]
  have h (n : Nat) : cycleSet m (Return.it (wordAction m) a0 n) := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => exact cycleClosed m hm _ ih
  constructor
  · rintro ⟨n,pos,e⟩
    rw [←show 1+(n-1)=n by omega,Return.add,first] at e
    exact noRoot (e ▸ h (n-1))
  · rw [first]
    by_cases e : m%2=0
    · exact evenOrbit m hm e
    · exact oddOrbit m hm (by omega)

#print axioms wordLength
#print axioms depthOne
end Physical.Odd
