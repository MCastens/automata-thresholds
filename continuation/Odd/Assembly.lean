import Odd
import Anchor
namespace Physical.Odd
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

def root : Point := (true,0)
def a0 : Point := (false,0)
def returnLower (m : Int) (p : Point) : Int := if p.1 then m else p.2

theorem firstCollision (m : Int) (hm : m ≥ 5) (x y : Point)
    (safeXY : safe m 1 x y) (ne : x ≠ y) (w : List Bool)
    (merge : run m 1 x w = run m 1 y w) :
    ∃ v r, w=v++r ∧ run m 1 x v=a0 ∧ run m 1 y v=a0 := by
  induction w generalizing x y with
  | nil => exact False.elim (ne merge)
  | cons a w ih =>
    let c : Int := if a then 1 else 0
    have hc : 0 ≤ c ∧ c ≤ 1 := by dsimp [c];split <;> omega
    by_cases eq : step m 1 c x = step m 1 c y
    · have e := (localRules m c x y hm hc safeXY).1 ne eq
      exact ⟨[a],w,rfl,e,eq.symm.trans e⟩
    · obtain ⟨v,r,l,e,f⟩ := ih _ _
        (single m 1 c x y hm (.inr rfl) hc safeXY).1 eq merge
      exact ⟨a::v,r,by simp [l],e,f⟩

theorem returnStep (m : Int) (hm : m ≥ 5) (p : Point) (c : Int)
    (hp : valid m 1 p) (_hc : 0≤c ∧ c≤1) :
    valid m 1 (step m 1 c p) ∧
      returnLower m (step m 1 c p) ≤ returnLower m p + 1 := by
  rcases p with ⟨i,x⟩
  cases i <;> simp [returnLower,step,valid,size,extra,Int.max_def] at hp ⊢ <;>
    repeat' first | omega | (split <;> simp_all [size,returnLower]) | (simp_all [size,returnLower] <;> omega)

theorem returnTransport (m : Int) (hm : m ≥ 5) (p : Point)
    (hp : valid m 1 p) (w : List Bool) :
    returnLower m (run m 1 p w) ≤ returnLower m p + (w.length:Int) := by
  induction w generalizing p with
  | nil => simp [run]
  | cons a w ih =>
      let c : Int := if a then 1 else 0
      have hc : 0 ≤ c ∧ c≤1 := by dsimp [c];split <;> omega
      obtain ⟨validNext,bound⟩ := returnStep m hm p c hp hc
      have later := ih _ validNext
      change returnLower m (run m 1 (step m 1 c p) w) ≤ returnLower m p + ((w.length+1 : Nat):Int)
      omega

theorem rootDomain (m : Int) (hm : m ≥ 5) (p : Point) (hp : valid m 1 p) (ne : p ≠ root) :
    safe m 1 root p ∧ ordinary m root p := by
  rcases p with ⟨i,x⟩
  cases i <;> simp [root,safe,ordinary,valid,size,extra] at hp ne ⊢ <;>
    repeat' first | omega | (split <;> simp_all [size,returnLower]) | (simp_all [size,returnLower] <;> omega)

def Anchors (m : Int) (p : Point) (w : List Bool) :=
  valid m 1 p ∧ p ≠ root ∧ run m 1 root w = p ∧ run m 1 p w = p

def travelLower (m : Int) (p : Point) : Int := if p.1 then p.2 else m

theorem travelStep (m : Int) (hm : m ≥ 5) (p : Point) (c : Int)
    (hp : valid m 1 p) :
    travelLower m (step m 1 c p) ≤ travelLower m p + 1 := by
  rcases p with ⟨i,x⟩
  cases i <;> simp [travelLower,step,valid,size,extra,Int.max_def] at hp ⊢ <;>
    repeat' first | omega | (split <;> simp_all) | (simp_all <;> omega)

theorem travelTransport (m : Int) (hm : m ≥ 5) (p : Point)
    (hp : valid m 1 p) (w : List Bool) :
    travelLower m (run m 1 p w) ≤ travelLower m p + (w.length:Int) := by
  induction w generalizing p with
  | nil => simp [run]
  | cons a w ih =>
    let c : Int := if a then 1 else 0
    have hc : 0≤c ∧ c≤1 := by dsimp [c];split <;> omega
    have e := (returnStep m hm p c hp hc).1
    have l := ih _ e
    have bound := travelStep m hm p c hp
    change travelLower m (run m 1 (step m 1 c p) w) ≤ travelLower m p + ((w.length+1:Nat):Int)
    omega

theorem gatewayTime (m : Int) (hm : m ≥ 5) (p : Point) (w : List Bool)
    (g : gate m (run m 1 root w) (run m 1 p w)) : m ≤ (w.length:Int) := by
  have e := travelTransport m hm root (by simp [root,valid,size]; omega) w
  change travelLower m (run m 1 root w) ≤ 0+(w.length:Int) at e
  rcases g with ⟨g,_⟩|⟨_,g⟩ <;> simpa [g,travelLower] using e

theorem rayStep (x y c : Int) (nx : 0≤x) (ny : 0≤y) (hc : 0≤c ∧ c≤1) :
    let f := fun t : Int => if t % 2 = c then t+1 else max 0 (t-1)
    let H := fun u v : Int => if u%2=v%2 then max (u-v) (v-u) else u+v+1
    H (f x) (f y) = H x y := by
  dsimp
  simp only [Int.max_def]
  repeat' first | omega | split

theorem prefixLarge (m : Int) (hm : m ≥ 5) (p : Point) (w : List Bool)
    (g : gate m (run m 1 root w) (run m 1 p w))
    (large : m-2+extra m 1 ≤ returnLower m p) :
    2*m-2+extra m 1 ≤ (w.length:Int)+returnLower m p := by
  have := gatewayTime m hm p w g
  omega

/-- Once the gateway prefix estimate is supplied, both inequalities for the
exact anchored threshold follow on the original physical state space. -/
theorem assemble (m : Int) (hm : m ≥ 5)
    (prefixEstimate : ∀ p, valid m 1 p → p ≠ root → returnLower m p < m-2+extra m 1 → ∀ w : List Bool,
      gate m (run m 1 root w) (run m 1 p w) →
      2*m-2+extra m 1 ≤ (w.length:Int) + returnLower m p) :
    (∃ p w, Anchors m p w ∧ (w.length:Int)=4*m-4+extra m 1) ∧
      ∀ p w, Anchors m p w → 4*m-4+extra m 1 ≤ (w.length:Int) := by
  constructor
  · obtain ⟨p,w,valid,ne,e,f,l⟩ := anchor m hm
    exact ⟨p,w,⟨valid,ne,e,f⟩,l⟩
  · intro p w ⟨hp,ne,e,f⟩
    obtain ⟨safeRP,ord⟩ := rootDomain m hm p hp ne
    obtain ⟨v,r,l,ev,fv⟩ := firstCollision m hm root p safeRP ne.symm w (e.trans f.symm)
    obtain ⟨u,t,l',g,tlen⟩ := mustVisit m hm root p v safeRP ord (ev.trans fv.symm)
    have estimate : 2*m-2+extra m 1 ≤ (u.length:Int)+returnLower m p := by
      by_cases large : m-2+extra m 1 ≤ returnLower m p
      · exact prefixLarge m hm p u g large
      · exact prefixEstimate p hp ne (by omega) u g
    have returned := returnTransport m hm a0 (by simp [a0,valid,size]; omega) r
    rw [l,join,ev] at e
    rw [e] at returned
    change returnLower m p ≤ 0 + (r.length:Int) at returned
    rw [l,l',List.length_append,List.length_append]
    omega

#print axioms rayStep
#print axioms assemble
end Physical.Odd
