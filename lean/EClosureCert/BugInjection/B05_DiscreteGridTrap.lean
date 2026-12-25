/-
  EClosureCert.BugInjection.B05_DiscreteGridTrap — BugCert Disproof B05 (Prop. 3.7 / App. B.5 / W5)
  Refutes claiming that a fixed point of restricted `R` on discrete grid `{1/10, 1/4, 2/5, 1/2, 1}`
  is pointwise admissible (stalls at `(1/2, 2/5, 1/4)`, strictly dominated by sweep `(1/2, 2/5, 1/10)`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.NonconvexAndAccounting

namespace EClosureCert.BugInjection.B05

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

def ctrlEqvBool (a b : TwoTypeCtrl) : Bool :=
  RatQ.beqRat a.aHH b.aHH && RatQ.beqRat a.aHL b.aHL && RatQ.beqRat a.aLL b.aLL

/-- Clean rule: Prop. 3.7 count-weighted sweep reaches `(1/2, 2/5, 1/10)` (strictly dominating `1/4`). -/
def b05CleanSafe (c : TwoTypeCtrl) : Bool :=
  let sw := twoTypeGridProp37Sweep c
  RatQ.bleRat sw.aLL ⟨1, 10, by decide⟩

/-- Buggy rule: claims `R_grid c = c` implies no strictly better valid grid controller exists (fails at `twoTypeEnv`). -/
def b05BuggySafe (c : TwoTypeCtrl) : Bool :=
  let rg := twoTypeGridRStep c
  let sw := twoTypeGridProp37Sweep c
  !ctrlEqvBool rg c || ctrlEqvBool rg sw

theorem b05_clean_safe_on_wB05 : b05CleanSafe twoTypeEnv = true := by cbv
theorem b05_buggy_unsafe_on_wB05 : b05BuggySafe twoTypeEnv = false := by cbv

theorem b05_nonvacuous_clean_ne_buggy : b05CleanSafe ≠ b05BuggySafe :=
  clean_ne_buggy_of_bool_witness b05CleanSafe b05BuggySafe twoTypeEnv
    b05_clean_safe_on_wB05 b05_buggy_unsafe_on_wB05

theorem b05_buggy_refutes_grid_fixed_point_admissible : ¬ (∀ c, b05BuggySafe c = true) :=
  disproof_forall_bool b05BuggySafe twoTypeEnv b05_buggy_unsafe_on_wB05

end EClosureCert.BugInjection.B05
