/-
  neg_07_prop42_w8_ruebh_claimed_dominates_rcebh — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that `RU-eBH` dominates `RC-eBH` on W8 `e = (8, 4, 2), alpha = 1/10`
  (actual: `q*_2 = 1/3 < q^#_2 = 9/20`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open EClosureCert.Spec

theorem neg_07_false_ruebh_dominates_rcebh :
    RatQ.le (rcebhTail w8Alpha w8E ⟨1, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨1, by decide⟩) := by
  decide
