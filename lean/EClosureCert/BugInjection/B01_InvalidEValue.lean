/-
  EClosureCert.BugInjection.B01_InvalidEValue — BugCert Disproof B01 (Thm. 2.1 / W1)
  Refutes naive certification that skips the `E_P[E] <= 1` validity gate (`E[E] = 3/2 > 1` -> `E[L] = 7/64 > 1/10`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.GeneralizedEClosure

namespace EClosureCert.BugInjection.B01

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure EMenuInput where
  alpha : RatQ
  p0 : RatQ
  p1 : RatQ
  e0 : RatQ
  e1 : RatQ
  l0 : RatQ
  l1 : RatQ

def wB01 : EMenuInput :=
  ⟨w1Alpha, ecHalf, ecHalf, RatQ.ofInt 3, RatQ.zero, ⟨7, 32, by decide⟩, RatQ.zero⟩

/-- Clean certified gate: checks both `E_P[E] <= 1` AND pointwise certification `L <= alpha * E`. -/
def b01CleanSafe (x : EMenuInput) : Bool :=
  let expE := RatQ.add (RatQ.mul x.p0 x.e0) (RatQ.mul x.p1 x.e1)
  let expL := RatQ.add (RatQ.mul x.p0 x.l0) (RatQ.mul x.p1 x.l1)
  let certOk := RatQ.bleRat x.l0 (RatQ.mul x.alpha x.e0) && RatQ.bleRat x.l1 (RatQ.mul x.alpha x.e1)
  !(RatQ.bleRat expE RatQ.one && certOk) || RatQ.bleRat expL x.alpha

/-- Buggy gate: omits `E_P[E] <= 1` and claims pointwise `L <= alpha * E` alone guarantees `E[L] <= alpha`. -/
def b01BuggySafe (x : EMenuInput) : Bool :=
  let expL := RatQ.add (RatQ.mul x.p0 x.l0) (RatQ.mul x.p1 x.l1)
  let certOk := RatQ.bleRat x.l0 (RatQ.mul x.alpha x.e0) && RatQ.bleRat x.l1 (RatQ.mul x.alpha x.e1)
  !certOk || RatQ.bleRat expL x.alpha

theorem b01_clean_safe_on_wB01 : b01CleanSafe wB01 = true := by decide
theorem b01_buggy_unsafe_on_wB01 : b01BuggySafe wB01 = false := by decide

theorem b01_nonvacuous_clean_ne_buggy : b01CleanSafe ≠ b01BuggySafe :=
  clean_ne_buggy_of_bool_witness b01CleanSafe b01BuggySafe wB01
    b01_clean_safe_on_wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_not_safe : ¬ (b01BuggySafe wB01 = true) :=
  buggy_not_safe_of_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_refutes_thm21_safety : ¬ (∀ x, b01BuggySafe x = true) :=
  disproof_forall_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

end EClosureCert.BugInjection.B01
