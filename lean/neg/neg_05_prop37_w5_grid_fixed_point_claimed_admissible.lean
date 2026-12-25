/-
  neg_05_prop37_w5_grid_fixed_point_claimed_admissible — Negative Control (MUST FAIL with rc=1).
  Falsely asserts that `R_grid(twoTypeEnv)` strictly improves `twoTypeEnv` on the App. B.5
  discrete grid `{1/10, 1/4, 2/5, 1/2, 1}` (it is trapped at fixed point `1/4`).
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open EClosureCert.Spec

theorem neg_05_false_grid_r_improves :
    RatQ.lt (twoTypeGridRStep twoTypeEnv).aLL twoTypeEnv.aLL := by
  decide
