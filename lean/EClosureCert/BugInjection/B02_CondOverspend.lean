/-
  EClosureCert.BugInjection.B02_CondOverspend — BugCert Disproof B02 (Prop. 2.2 / W2)
  Refutes conditional recertification that omits the `W <= B - H` budget cap (`E[g + W] = 1 > 1/5`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.GeneralizedEClosure

namespace EClosureCert.BugInjection.B02

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure CondInput where
  alpha : RatQ
  p0 : RatQ
  p1 : RatQ
  g0 : RatQ
  h0 : RatQ
  b0 : RatQ
  w0 : RatQ
  g1 : RatQ
  h1 : RatQ
  b1 : RatQ
  w1 : RatQ

def wB02 : CondInput :=
  ⟨w2Alpha, ecHalf, ecHalf,
   ⟨1, 5, by decide⟩, ⟨1, 5, by decide⟩, ⟨1, 5, by decide⟩, ⟨9, 5, by decide⟩,
   RatQ.zero, RatQ.zero, ⟨1, 5, by decide⟩, RatQ.zero⟩

def b02CleanSafe (x : CondInput) : Bool :=
  let condOk := RatQ.bleRat x.w0 (RatQ.sub x.b0 x.h0) && RatQ.bleRat x.w1 (RatQ.sub x.b1 x.h1)
  let expNew := RatQ.add (RatQ.mul x.p0 (RatQ.add x.g0 x.w0)) (RatQ.mul x.p1 (RatQ.add x.g1 x.w1))
  !condOk || RatQ.bleRat expNew x.alpha

def b02BuggySafe (x : CondInput) : Bool :=
  let baseOk := RatQ.bleRat x.g0 x.h0 && RatQ.bleRat x.h0 x.b0 &&
                RatQ.bleRat x.g1 x.h1 && RatQ.bleRat x.h1 x.b1
  let expNew := RatQ.add (RatQ.mul x.p0 (RatQ.add x.g0 x.w0)) (RatQ.mul x.p1 (RatQ.add x.g1 x.w1))
  !baseOk || RatQ.bleRat expNew x.alpha

theorem b02_clean_safe_on_wB02 : b02CleanSafe wB02 = true := by decide
theorem b02_buggy_unsafe_on_wB02 : b02BuggySafe wB02 = false := by decide

theorem b02_nonvacuous_clean_ne_buggy : b02CleanSafe ≠ b02BuggySafe :=
  clean_ne_buggy_of_bool_witness b02CleanSafe b02BuggySafe wB02
    b02_clean_safe_on_wB02 b02_buggy_unsafe_on_wB02

theorem b02_buggy_refutes_prop22_safety : ¬ (∀ x, b02BuggySafe x = true) :=
  disproof_forall_bool b02BuggySafe wB02 b02_buggy_unsafe_on_wB02

end EClosureCert.BugInjection.B02
