/-
  neg_02_prop22_w2_overspend_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that overspending `W > B - H` on W2 (`E[g + W] = 1`) stays `<= alpha = 1/5`.
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec

theorem neg_02_false_w2_recert_valid :
    RatQ.le (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) w2Alpha := by
  decide
