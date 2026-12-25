/-
  EClosureCert.BugInjection.B08_RandomTRcebhTrap — BugCert Disproof B08 (Rem. 4.4 Random-T Boundary)
  Refutes applying `RC-eBH` under selective-inference random null set `T` (`FDR = 5/16 > 1/4 = alpha`),
  while `RU-eBH` preserves exact `FDR = 1/4 <= alpha`.
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.RandomizedEbh

namespace EClosureCert.BugInjection.B08

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure RandomTCase where
  alpha : RatQ
  eState0 : Fin 2 → RatQ
  eState1 : Fin 2 → RatQ

def wB08 : RandomTCase :=
  ⟨rem44Alpha,
   (fun i => match i with | ⟨0, _⟩ => RatQ.ofInt 4 | ⟨1, _⟩ => ecTwo),
   (fun i => match i with | ⟨0, _⟩ => ecTwo | ⟨1, _⟩ => RatQ.zero)⟩

/-- Clean selective-inference rule (`RU-eBH`): preserves `FDR <= alpha` even when `T` is random. -/
def b08CleanSafe (x : RandomTCase) : Bool :=
  let f0 := boostCharge (ruebhPk (by decide : 0 < 2) x.alpha x.eState0) ⟨1, by decide⟩
  let f1 := RatQ.add (boostCharge (ruebhPk (by decide : 0 < 2) x.alpha x.eState1) ⟨0, by decide⟩)
                     (boostCharge (ruebhPk (by decide : 0 < 2) x.alpha x.eState1) ⟨1, by decide⟩)
  let fdr := RatQ.add (RatQ.mul ecHalf f0) (RatQ.mul ecHalf f1)
  RatQ.bleRat fdr x.alpha

/-- Buggy selective-inference rule (`RC-eBH` under random `T`): breaches `FDR = 5/16 > 1/4 = alpha`. -/
def b08BuggySafe (x : RandomTCase) : Bool :=
  let f0 := rcebhCharge x.alpha x.eState0 ⟨1, by decide⟩
  let f1 := RatQ.add (rcebhCharge x.alpha x.eState1 ⟨0, by decide⟩)
                     (rcebhCharge x.alpha x.eState1 ⟨1, by decide⟩)
  let fdr := RatQ.add (RatQ.mul ecHalf f0) (RatQ.mul ecHalf f1)
  RatQ.bleRat fdr x.alpha

theorem b08_clean_safe_on_wB08 : b08CleanSafe wB08 = true := by decide
theorem b08_buggy_unsafe_on_wB08 : b08BuggySafe wB08 = false := by decide

theorem b08_nonvacuous_clean_ne_buggy : b08CleanSafe ≠ b08BuggySafe :=
  clean_ne_buggy_of_bool_witness b08CleanSafe b08BuggySafe wB08
    b08_clean_safe_on_wB08 b08_buggy_unsafe_on_wB08

theorem b08_buggy_refutes_random_T_rcebh : ¬ (∀ x, b08BuggySafe x = true) :=
  disproof_forall_bool b08BuggySafe wB08 b08_buggy_unsafe_on_wB08

end EClosureCert.BugInjection.B08
