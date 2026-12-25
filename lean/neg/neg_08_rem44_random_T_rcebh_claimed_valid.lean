/-
  neg_08_rem44_random_T_rcebh_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that `RC-eBH` controls selective-inference `FDR <= alpha = 1/4` under the
  Remark 4.4 random-`T` model (actual RC-eBH FDR is `5/16 > 1/4`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open EClosureCert.Core
open EClosureCert.Spec

theorem neg_08_false_rem44_rcebh_valid :
    let eState0 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => RatQ.ofInt 4 | ⟨1, _⟩ => ecTwo
    let eState1 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => ecTwo | ⟨1, _⟩ => RatQ.zero
    let fdpRc0 := rcebhCharge rem44Alpha eState0 ⟨1, by decide⟩
    let fdpRc1 := RatQ.add (rcebhCharge rem44Alpha eState1 ⟨0, by decide⟩)
                           (rcebhCharge rem44Alpha eState1 ⟨1, by decide⟩)
    let fdrRc := RatQ.add (RatQ.mul ecHalf fdpRc0) (RatQ.mul ecHalf fdpRc1)
    RatQ.le fdrRc rem44Alpha := by
  decide
