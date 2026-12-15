import PhysicalBase
namespace Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
theorem local_11falsefalse (m c x y : Int) (hm : m ≥ 5) (hr : m%2=1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hs : safe m 1 (false,x) (false,y)) :
    Good m 1 c (false,x) (false,y) := by
  have ht : (m-1)%2=0 := by omega
  simp [safe, valid, size, extra, hr] at hs
  simp [Good, step, size, extra, hr, ht]
  repeat' first | split | (simp [safe, valid, size, extra, hr, V] <;> repeat' first | omega | split)



end Physical
