/-
  EClosureCert.BugInjection.B04_IncomparableMinTrap — BugCert Disproof B04 (App. B.5 / W4)
  Refutes naive pointwise-minimum merging of two incomparable valid admissible CRC controllers
  (`(1/2, 3/8, 1/8)` and `(1/2, 2/5, 1/10)` -> `HLL = 61/40 > 3/2`).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.CrcRecertification

namespace EClosureCert.BugInjection.B04

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core

def twoTypeValidBool (c : TwoTypeCtrl) : Bool :=
  let h := twoTypeH c
  let u := twoTypeU c
  let v := twoTypeV c
  let bgt : RatQ := ⟨3, 2, by decide⟩
  RatQ.bleRat (RatQ.mul (RatQ.ofInt 3) h) bgt &&
  RatQ.bleRat (RatQ.add (RatQ.mul ecTwo u) (RatQ.mul ecHalf h)) bgt &&
  RatQ.bleRat (RatQ.add u v) bgt &&
  RatQ.bleRat (RatQ.mul bgt v) bgt

structure CtrlPair where
  c1 : TwoTypeCtrl
  c2 : TwoTypeCtrl

def wB04 : CtrlPair := ⟨twoTypeLimit, twoTypeAltAdmissible⟩

/-- Clean rule: convex combination `(c1 + c2)/2` preserves validity of linear/convex CRC constraints. -/
def b04CleanSafe (p : CtrlPair) : Bool :=
  let mid : TwoTypeCtrl :=
    ⟨RatQ.mul ecHalf (RatQ.add p.c1.aHH p.c2.aHH),
     RatQ.mul ecHalf (RatQ.add p.c1.aHL p.c2.aHL),
     RatQ.mul ecHalf (RatQ.add p.c1.aLL p.c2.aLL)⟩
  !(twoTypeValidBool p.c1 && twoTypeValidBool p.c2) || twoTypeValidBool mid

/-- Buggy rule: pointwise minimum `min(c1, c2)` fails validity on incomparable admissible controllers. -/
def b04BuggySafe (p : CtrlPair) : Bool :=
  let mn : TwoTypeCtrl :=
    ⟨ecMin p.c1.aHH p.c2.aHH, ecMin p.c1.aHL p.c2.aHL, ecMin p.c1.aLL p.c2.aLL⟩
  !(twoTypeValidBool p.c1 && twoTypeValidBool p.c2) || twoTypeValidBool mn

theorem b04_clean_safe_on_wB04 : b04CleanSafe wB04 = true := by decide
theorem b04_buggy_unsafe_on_wB04 : b04BuggySafe wB04 = false := by decide

theorem b04_nonvacuous_clean_ne_buggy : b04CleanSafe ≠ b04BuggySafe :=
  clean_ne_buggy_of_bool_witness b04CleanSafe b04BuggySafe wB04
    b04_clean_safe_on_wB04 b04_buggy_unsafe_on_wB04

theorem b04_buggy_refutes_min_validity : ¬ (∀ p, b04BuggySafe p = true) :=
  disproof_forall_bool b04BuggySafe wB04 b04_buggy_unsafe_on_wB04

end EClosureCert.BugInjection.B04
