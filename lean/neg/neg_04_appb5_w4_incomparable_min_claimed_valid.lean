/-
  neg_04_appb5_w4_incomparable_min_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that the pointwise minimum `(1/2, 3/8, 1/10)` of incomparable admissible
  two-type controllers satisfies the `HLL` validity bound (`61/40 > 3/2`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open EClosureCert.Spec

theorem neg_04_false_w4_pointwise_min_valid :
    RatQ.le (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin))
            ⟨3, 2, by decide⟩ := by
  decide
