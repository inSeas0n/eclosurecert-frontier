/-
  neg_01_thm21_w1_invalid_e_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that witness W1's invalid e-value (`E[E] = 3/2 > 1`) satisfies `ValidEValSpec`
  (risk `7/64 > 1/10`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec

theorem neg_01_false_w1_valid :
    RatQ.le (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) w1Alpha := by
  decide
