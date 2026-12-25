/-
  EClosureCert.BugInjection.B06_UebhUnusedSlack — BugCert Disproof B06 (Secs. 4.2-4.3 / W6)
  Refutes claiming `U-eBH` exhausts menu (4.4) (`e = (4, 3, 2), alpha = 1/10`: `1/5 < 3/10`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.NonconvexAndAccounting

namespace EClosureCert.BugInjection.B06

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure E3Input where
  alpha : RatQ
  e : Fin 3 → RatQ

def wB06 : E3Input := ⟨w6Alpha, w6E⟩

def b06CleanSafe (x : E3Input) : Bool :=
  let qU := uebhTail (by decide : 0 < 3) x.alpha x.e ⟨0, by decide⟩
  let qR := ruebhTail (by decide : 0 < 3) x.alpha x.e ⟨0, by decide⟩
  RatQ.bleRat qU qR

def b06BuggySafe (x : E3Input) : Bool :=
  let qU := uebhTail (by decide : 0 < 3) x.alpha x.e ⟨0, by decide⟩
  let qR := ruebhTail (by decide : 0 < 3) x.alpha x.e ⟨0, by decide⟩
  RatQ.bleRat qR qU

theorem b06_clean_safe_on_wB06 : b06CleanSafe wB06 = true := by decide
theorem b06_buggy_unsafe_on_wB06 : b06BuggySafe wB06 = false := by decide

theorem b06_nonvacuous_clean_ne_buggy : b06CleanSafe ≠ b06BuggySafe :=
  clean_ne_buggy_of_bool_witness b06CleanSafe b06BuggySafe wB06
    b06_clean_safe_on_wB06 b06_buggy_unsafe_on_wB06

theorem b06_buggy_refutes_uebh_optimality : ¬ (∀ x, b06BuggySafe x = true) :=
  disproof_forall_bool b06BuggySafe wB06 b06_buggy_unsafe_on_wB06

end EClosureCert.BugInjection.B06
