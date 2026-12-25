/-
  EClosureCert.BugInjection.B03_MissingLOOShare — BugCert Disproof B03 (Thm. 3.2 / W3)
  Refutes naive CRC recertification omitting the `1/(n+1)` share (`T_naive = 15/8 > 3/2`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.CrcRecertification

namespace EClosureCert.BugInjection.B03

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

structure LooStepInput where
  alpha : RatQ
  r0 : RatQ
  r1 : RatQ
  r2 : RatQ
  nr0 : RatQ
  nr1 : RatQ
  nr2 : RatQ

def wB03 : LooStepInput :=
  ⟨ecHalf, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩,
   ⟨5, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨5, 8, by decide⟩⟩

def b03CleanSafe (x : LooStepInput) : Bool :=
  let bgt := RatQ.mul (RatQ.ofInt 3) x.alpha
  let delta := RatQ.sub bgt (RatQ.add (RatQ.add x.r0 x.r1) x.r2)
  let share := RatQ.mul ⟨1, 3, by decide⟩ delta
  let okStep := RatQ.bleRat (RatQ.sub x.nr0 x.r0) share &&
                RatQ.bleRat (RatQ.sub x.nr1 x.r1) share &&
                RatQ.bleRat (RatQ.sub x.nr2 x.r2) share
  let tNew := RatQ.add (RatQ.add x.nr0 x.nr1) x.nr2
  !okStep || RatQ.bleRat tNew bgt

def b03BuggySafe (x : LooStepInput) : Bool :=
  let bgt := RatQ.mul (RatQ.ofInt 3) x.alpha
  let delta := RatQ.sub bgt (RatQ.add (RatQ.add x.r0 x.r1) x.r2)
  let naiveStep := RatQ.bleRat (RatQ.sub x.nr0 x.r0) delta &&
                   RatQ.bleRat (RatQ.sub x.nr1 x.r1) delta &&
                   RatQ.bleRat (RatQ.sub x.nr2 x.r2) delta
  let tNew := RatQ.add (RatQ.add x.nr0 x.nr1) x.nr2
  !naiveStep || RatQ.bleRat tNew bgt

theorem b03_clean_safe_on_wB03 : b03CleanSafe wB03 = true := by decide
theorem b03_buggy_unsafe_on_wB03 : b03BuggySafe wB03 = false := by decide

theorem b03_nonvacuous_clean_ne_buggy : b03CleanSafe ≠ b03BuggySafe :=
  clean_ne_buggy_of_bool_witness b03CleanSafe b03BuggySafe wB03
    b03_clean_safe_on_wB03 b03_buggy_unsafe_on_wB03

theorem b03_buggy_refutes_loo_safety : ¬ (∀ x, b03BuggySafe x = true) :=
  disproof_forall_bool b03BuggySafe wB03 b03_buggy_unsafe_on_wB03

end EClosureCert.BugInjection.B03
