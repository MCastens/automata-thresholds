import Assembly
namespace Physical.Odd

set_option maxHeartbeats 10000000

def height (m : Int) (p : Point) : Int :=
  if p.1 then m+p.2-2-extra m 1 else p.2

def lap (p q : Point) : Nat := if p.1 && !q.1 then 1 else 0

def laps (m : Int) (p : Point) : List Bool → Nat
  | [] => 0
  | b::w =>
    let q := step m 1 (if b then 1 else 0) p
    lap p q + laps m q w

def perimeter (m : Int) := 2*m-1-extra m 1

theorem perimeterPos (m : Int) (hm : m≥5) : 0 < perimeter m := by
  unfold perimeter extra
  split <;> omega

theorem heightStep (m : Int) (_hm : m≥5) (p : Point) (hp : valid m 1 p) (c : Int) :
    height m (step m 1 c p) + perimeter m * (lap p (step m 1 c p):Int) ≤ height m p+1 := by
  rcases p with ⟨i,x⟩
  cases i <;> simp [height,lap,perimeter,step,valid,size,extra,Int.max_def] at hp ⊢ <;>
    repeat' first | omega | (split <;> simp_all) | (simp_all <;> omega)

theorem heightRun (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p) (w : List Bool) :
    height m (run m 1 p w) + perimeter m * (laps m p w:Int) ≤ height m p+(w.length:Int) := by
  induction w generalizing p with
  | nil => simp [run,laps]
  | cons b w ih =>
    let c := if b then (1:Int) else 0
    have hc : 0≤c ∧ c≤1 := by dsimp [c];split <;> omega
    have e := heightStep m hm p hp c
    have f := ih _ (returnStep m hm p c hp hc).1
    simp only [run,laps,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add]
    change height m (run m 1 (step m 1 c p) w) +
      (perimeter m * (lap p (step m 1 c p):Int) + perimeter m * (laps m (step m 1 c p) w:Int))
      ≤ height m p+((w.length:Int)+1)
    omega

theorem lapsJoin (m : Int) (p : Point) (u w : List Bool) :
    laps m p (u++w)=laps m p u+laps m (run m 1 p u) w := by
  induction u generalizing p with
  | nil => simp [laps,run]
  | cons b u ih => simp [laps,run,ih,Nat.add_assoc]

theorem validRun (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p) (w : List Bool) :
    valid m 1 (run m 1 p w) := by
  induction w generalizing p with
  | nil => exact hp
  | cons b w ih =>
    exact ih _ (returnStep m hm p _ hp (by cases b <;> decide)).1

theorem noLapMono (m : Int) (p : Point) (w : List Bool) (h : laps m p w=0) :
    p.1 = true → (run m 1 p w).1 = true := by
  induction w generalizing p with
  | nil => exact id
  | cons b w ih =>
    intro e
    let q := step m 1 (if b then 1 else 0) p
    change lap p q + laps m q w=0 at h
    change (run m 1 q w).1=true
    apply ih q (by omega)
    cases hq : q.1 <;> simp [lap,e,hq] at h ⊢

theorem lapLower (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p) (w : List Bool)
    (h : 0 < laps m p w) :
    height m (run m 1 p w) + perimeter m ≤ height m p+(w.length:Int) := by
  have r := heightRun m hm p hp w
  have b := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤laps m p w by omega)
    (Int.le_of_lt (perimeterPos m hm))
  rw [Int.mul_one] at b
  omega

def rayDist (x y : Int) := if x%2=y%2 then max (x-y) (y-x) else x+y+1

theorem rayUpdate (m : Int) (p q : Point) (hp : valid m 1 p) (hq : valid m 1 q)
    (c : Int) (hc : 0≤c ∧ c≤1)
    (sp : (step m 1 c p).1=p.1) (sq : (step m 1 c q).1=q.1) :
    rayDist (step m 1 c p).2 (step m 1 c q).2=rayDist p.2 q.2 := by
  have coords (p : Point) (sp : (step m 1 c p).1=p.1) :
      (step m 1 c p).2=(if p.2%2=c then p.2+1 else max 0 (p.2-1)) := by
    rcases p with ⟨i,x⟩
    cases i <;> simp [step,size] at sp ⊢ <;>
      repeat' first | omega | (split <;> simp_all) | (simp_all <;> omega)
  rw [coords p sp,coords q sq]
  exact rayStep _ _ _ hp.1 hq.1 hc

theorem noLapRay (m : Int) (hm : m≥5) (p q : Point) (hp : valid m 1 p) (hq : valid m 1 q)
    (w : List Bool) (lp : laps m p w=0) (lq : laps m q w=0)
    (ep : (run m 1 p w).1=p.1) (eq : (run m 1 q w).1=q.1) :
    rayDist (run m 1 p w).2 (run m 1 q w).2 = rayDist p.2 q.2 := by
  induction w generalizing p q with
  | nil => rfl
  | cons b w ih =>
    let c := if b then (1:Int) else 0
    let p' := step m 1 c p
    let q' := step m 1 c q
    change lap p p' + laps m p' w=0 at lp
    change lap q q' + laps m q' w=0 at lq
    change (run m 1 p' w).1=p.1 at ep
    change (run m 1 q' w).1=q.1 at eq
    have same (x y : Point) (l : lap x y + laps m y w = 0)
        (e : (run m 1 y w).1=x.1) : y.1=x.1 := by
      cases ix : x.1 <;> cases iy : y.1 <;> try rfl
      · have r := noLapMono m y w (by omega) iy
        rw [e,ix] at r
        contradiction
      · simp [lap,ix,iy] at l
    have sp := same p p' lp ep
    have sq := same q q' lq eq
    have hc : 0≤c ∧ c≤1 := by dsimp [c];split <;> omega
    change rayDist (run m 1 p' w).2 (run m 1 q' w).2 = _
    calc
      _ = rayDist p'.2 q'.2 := ih _ _ (returnStep m hm _ _ hp hc).1
        (returnStep m hm _ _ hq hc).1 (by omega) (by omega) (ep.trans sp.symm) (eq.trans sq.symm)
      _ = _ := rayUpdate m p q hp hq c hc sp sq

theorem rawHeightStep (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p) (c : Int) :
    height m (step m 1 c p) ≤ height m p+1 := by
  have e := heightStep m hm p hp c
  have nonneg := Int.mul_nonneg (Int.le_of_lt (perimeterPos m hm))
    (show 0 ≤ (lap p (step m 1 c p):Int) by omega)
  omega

theorem rawHeightRun (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p) (w : List Bool) :
    height m (run m 1 p w) ≤ height m p+(w.length:Int) := by
  have e := heightRun m hm p hp w
  have nonneg := Int.mul_nonneg (Int.le_of_lt (perimeterPos m hm))
    (show 0 ≤ (laps m p w:Int) by omega)
  omega

/-- In a nearly fastest route from A to the top of B, the other token stays on B.
The inequality on the heights excludes descents of the A token. -/
def follows (q p : Point) : Prop :=
  q.1=true ∧ (p.1=true → 3≤p.2) ∧ (p.1=false → 0<q.2 → q.2%2=p.2%2) ∧ (q.2≤p.2 ∨ (p.1=true ∧ q.2%2 ≠ p.2%2))

theorem followsStep (m : Int) (hm : m≥5) (even : m%2=0)
    (q p : Point) (hq : valid m 1 q) (hp : valid m 1 p) (c : Int) (hc : 0≤c ∧ c≤1)
    (f : follows q p) (nondecreasing : height m p ≤ height m (step m 1 c p)) :
    follows (step m 1 c q) (step m 1 c p) := by
  rcases q with ⟨i,x⟩
  rcases p with ⟨j,y⟩
  have ix : i=true := f.1
  subst i
  cases j <;> simp [follows,valid,size,step,height,extra,even,Int.max_def] at hq hp f nondecreasing ⊢ <;>
    repeat' first | omega | (split at nondecreasing <;> simp_all) | (split <;> try simp_all) | (simp_all <;> omega)

theorem followsRun (m : Int) (hm : m≥5) (even : m%2=0)
    (q p : Point) (hq : valid m 1 q) (hp : valid m 1 p) (w : List Bool)
    (f : follows q p) (near : height m p+(w.length:Int) ≤ height m (run m 1 p w)+1) :
    follows (run m 1 q w) (run m 1 p w) := by
  induction w generalizing q p with
  | nil => exact f
  | cons b w ih =>
    let c := if b then (1:Int) else 0
    let p' := step m 1 c p
    let q' := step m 1 c q
    have hc : 0≤c ∧ c≤1 := by dsimp [c];split <;> omega
    have hp' := (returnStep m hm p c hp hc).1
    have hq' := (returnStep m hm q c hq hc).1
    have after := rawHeightRun m hm p' hp' w
    have first : height m p' ≤ height m p+1 := rawHeightStep m hm p hp c
    change height m p+((w.length+1:Nat):Int) ≤ height m (run m 1 p' w)+1 at near
    have mono : height m p ≤ height m p' := by omega
    exact ih q' p' hq' hp' (followsStep m hm even q p hq hp c hc f mono) (by omega)

theorem evenLast (m : Int) (hm : m≥5) (even : m%2=0)
    (q p : Point) (hq : valid m 1 q) (hp : valid m 1 p) (c : Int)
    (hi : step m 1 c q = (true,m)) (lo : step m 1 c p = (false,0)) :
    height m (step m 1 c p) + perimeter m * (lap p (step m 1 c p):Int) ≤ height m p := by
  have letter : c=1 := by
    rcases q with ⟨i,x⟩
    cases i <;> simp [step,valid,size,extra,even,Int.max_def] at hq hi <;>
      repeat' first | omega | (split at hi <;> simp_all) | (simp_all <;> omega)
  subst c
  rw [lo]
  rcases p with ⟨i,x⟩
  cases i <;> simp [step,valid,size,extra,even,Int.max_def,height,lap,perimeter] at hp lo ⊢ <;>
    repeat' first | omega | (split at lo <;> simp_all) | (simp_all <;> omega)

theorem evenLastRun (m : Int) (hm : m≥5) (even : m%2=0)
    (j : Int) (hp : valid m 1 (false,j)) (w : List Bool)
    (hqout : run m 1 root w = (true,m)) (hpout : run m 1 (false,j) w = a0)
    (wrapped : 0<laps m (false,j) w) : 2*m-1 ≤ (w.length:Int)+j := by
  cases h : w.reverse with
  | nil =>
    have ws : w=[] := List.reverse_eq_nil_iff.mp h
    simp [ws,laps] at wrapped
  | cons b v =>
    have ws : w=v.reverse++[b] := by rw [←List.reverse_reverse w,h,List.reverse_cons]
    let c := if b then (1:Int) else 0
    let q := run m 1 root v.reverse
    let p := run m 1 (false,j) v.reverse
    have qr : valid m 1 root := by simp [root,valid,size]; omega
    have qv := validRun m hm root qr v.reverse
    have pv := validRun m hm (false,j) hp v.reverse
    have qt : step m 1 c q = (true,m) := by simpa only [ws,join,run] using hqout
    have pt : step m 1 c p = (false,0) := by simpa only [ws,join,run,a0] using hpout
    have last := evenLast m hm even q p qv pv c qt pt
    have pre := heightRun m hm (false,j) hp v.reverse
    change height m p + perimeter m * (laps m (false,j) v.reverse:Int) ≤ height m (false,j)+(v.reverse.length:Int) at pre
    have wraps : laps m (false,j) w=laps m (false,j) v.reverse+lap p (step m 1 c p) := by
      simp [ws,lapsJoin,laps,p,c]
    have gain := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤laps m (false,j) w by omega)
      (Int.le_of_lt (perimeterPos m hm))
    rw [wraps,Int.natCast_add,Int.mul_add,Int.mul_one] at gain
    have lastZero : perimeter m * (lap p (step m 1 c p):Int) ≤ height m p := by
      simpa only [pt,height,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,Int.zero_add] using last
    change height m p + perimeter m * (laps m (false,j) v.reverse:Int) ≤ j+(v.reverse.length:Int) at pre
    simp only [List.length_reverse] at pre
    rw [ws,List.length_append,List.length_singleton,List.length_reverse]
    unfold perimeter at gain
    simp [extra,even] at gain
    have ee : perimeter m = 2*m-1-1 := by simp [perimeter,extra,even]
    rw [ee] at pre lastZero
    omega

theorem gatewayPrefix (m : Int) (hm : m≥5) (p : Point) (hp : valid m 1 p)
    (w : List Bool) (g : gate m (run m 1 root w) (run m 1 p w)) :
    2*m-2+extra m 1 ≤ (w.length:Int)+returnLower m p := by
  have eBounds : extra m 1=0 ∨ extra m 1=1 := by unfold extra; split <;> simp
  have qr : valid m 1 root := by simp [root,valid,size]; omega
  have time := gatewayTime m hm p w g
  rcases p with ⟨i,j⟩
  cases i
  · simp only [returnLower,Prod.fst,Prod.snd,Bool.false_eq_true,if_false]
    rcases g with ⟨qA,pB⟩ | ⟨pA,qB⟩
    · have len := rawHeightRun m hm (false,j) hp w
      rw [pB] at len
      simp only [height,Prod.fst,Prod.snd,if_true,Bool.false_eq_true,if_false] at len
      by_cases even : m%2=0
      · have e : extra m 1=1 := by simp [extra,even]
        apply Classical.byContradiction
        intro small
        have near : height m (false,j)+(w.length:Int) ≤ height m (run m 1 (false,j) w)+1 := by
          rw [pB]
          simp [height,e] at *
          omega
        have f : follows root (false,j) := by
          have j0 := hp.1
          simp [follows,root,j0]
        have endF := followsRun m hm even root (false,j) qr hp w f near
        simp [qA,follows] at endF
      · simp [extra,even] at len ⊢
        omega
    · by_cases qwrap : 0<laps m root w
      · have len := lapLower m hm root qr w qwrap
        rw [qB] at len
        simp [root,height,perimeter] at len
        have j0 := hp.1
        omega
      · by_cases pwrap : 0<laps m (false,j) w
        · by_cases even : m%2=0
          · have e : extra m 1=1 := by simp [extra,even]
            rw [e] at pA ⊢
            have := evenLastRun m hm even j hp w qB pA pwrap
            omega
          · have len := lapLower m hm (false,j) hp w pwrap
            rw [pA] at len
            simp [height,perimeter,extra,even] at len ⊢
            omega
        · have ray := noLapRay m hm root (false,j) qr hp w (by omega) (by omega)
            (by rw [qB]; simp [root]) (by rw [pA])
          rw [qB,pA] at ray
          simp [rayDist,root,Int.max_def] at ray
          have j0 := hp.1
          repeat' first | omega | split at ray
  · simp [returnLower]
    omega

/-- Exact least anchored merger length for the odd sharp family. -/
theorem exactAnchoredThreshold (m : Int) (hm : m≥5) :
    (∃ p w, Anchors m p w ∧ (w.length:Int)=4*m-4+extra m 1) ∧
    ∀ p w, Anchors m p w → 4*m-4+extra m 1 ≤ (w.length:Int) :=
  assemble m hm (fun p hp _ _ w g => gatewayPrefix m hm p hp w g)

#print axioms gatewayPrefix
#print axioms exactAnchoredThreshold
end Physical.Odd
