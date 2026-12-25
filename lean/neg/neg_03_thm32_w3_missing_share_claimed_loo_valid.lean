/-
  neg_03_thm32_w3_missing_share_claimed_loo_valid — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that omitting the `1/(n+1)` share (`w3NaiveLosses`, total `15/8 > 3/2`)
  preserves `LooCrcValidSpec`.
-/
import EClosureCert

open ConstellationCore
open EClosureCert.Spec

theorem neg_03_false_w3_loo_valid :
    LooCrcValidSpec w3NaiveLosses w3Alpha := by
  unfold LooCrcValidSpec
  decide
