/-
  EClosureCert.BugInjection.B07_NonConvexBetaTrap — BugCert Disproof B07 (Prop. 4.2 / W8)
  Refutes naive `RC-eBH` skipping the greatest-convex-minorant hull and using raw `beta_s = alpha * m_s`
  directly (on `e = (8, 4, 2), alpha = 1/10`, raw `beta` yields non-monotone charges `c_1 = 1/10 < c_2 = 1/5`!).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.RandomizedEbh

namespace EClosureCert.BugInjection.B07

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure E3Case where
  alpha : RatQ
  e : Fin 3 → RatQ

def wB07 : E3Case := ⟨w8Alpha, w8E⟩

/-- Clean RC-eBH: greatest convex minorant `S^#` guarantees non-increasing charges `c_0 >= c_1 >= c_2 >= 0`. -/
def b07CleanSafe (x : E3Case) : Bool :=
  let c0 := rcebhCharge x.alpha x.e ⟨0, by decide⟩
  let c1 := rcebhCharge x.alpha x.e ⟨1, by decide⟩
  let c2 := rcebhCharge x.alpha x.e ⟨2, by decide⟩
  RatQ.bleRat c1 c0 && RatQ.bleRat c2 c1 && RatQ.bleRat RatQ.zero c2

/-- Buggy RC-eBH: skips convex minorant and takes raw differences `beta_r - beta_{r+1}` (violates convexity/non-increasing charges!). -/
def b07BuggySafe (x : E3Case) : Bool :=
  let c0 := RatQ.sub (rcebhBeta x.alpha x.e 0) (rcebhBeta x.alpha x.e 1)
  let c1 := RatQ.sub (rcebhBeta x.alpha x.e 1) (rcebhBeta x.alpha x.e 2)
  let c2 := RatQ.sub (rcebhBeta x.alpha x.e 2) (rcebhBeta x.alpha x.e 3)
  RatQ.bleRat c1 c0 && RatQ.bleRat c2 c1 && RatQ.bleRat RatQ.zero c2

theorem b07_clean_safe_on_wB07 : b07CleanSafe wB07 = true := by decide
theorem b07_buggy_unsafe_on_wB07 : b07BuggySafe wB07 = false := by decide

theorem b07_nonvacuous_clean_ne_buggy : b07CleanSafe ≠ b07BuggySafe :=
  clean_ne_buggy_of_bool_witness b07CleanSafe b07BuggySafe wB07
    b07_clean_safe_on_wB07 b07_buggy_unsafe_on_wB07

theorem b07_buggy_refutes_raw_beta_convexity : ¬ (∀ x, b07BuggySafe x = true) :=
  disproof_forall_bool b07BuggySafe wB07 b07_buggy_unsafe_on_wB07

end EClosureCert.BugInjection.B07
