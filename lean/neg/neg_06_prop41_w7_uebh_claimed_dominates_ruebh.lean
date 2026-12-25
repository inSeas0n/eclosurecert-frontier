/-
  neg_06_prop41_w7_uebh_claimed_dominates_ruebh — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that `U-eBH` dominates `RU-eBH` on W7 `e = (5, 3, 1), alpha = 1/10`
  (actual: `q_U_1 = 1/5 < q*_1 = 3/10`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open EClosureCert.Spec

theorem neg_06_false_uebh_dominates_ruebh :
    RatQ.le (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩)
            (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩) := by
  decide
