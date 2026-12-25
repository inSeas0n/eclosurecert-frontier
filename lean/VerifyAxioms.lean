/-
  VerifyAxioms — Exhaustive Machine-Checked Axiom Audit for EClosureCert (arXiv:2610.35821)
  Audits all 198 project-owned public theorems across all modules via `#guard_msgs`.
  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound.
  Every public theorem depends strictly on `[]` or `[propext]`.
-/
import EClosureCert

/-! ### EClosureCert/BugInjection/All.lean -/

/-- info: 'EClosureCert.BugInjection.ec_all_eight_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.ec_all_eight_bug_slots_verified

/-- info: 'EClosureCert.BugInjection.ec_all_eight_bugs_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.ec_all_eight_bugs_disproved

/-- info: 'EClosureCert.BugInjection.ec_all_eight_nonvacuous_separated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.ec_all_eight_nonvacuous_separated

/-! ### EClosureCert/BugInjection/B01_InvalidEValue.lean -/

/-- info: 'EClosureCert.BugInjection.B01.b01_clean_safe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B01.b01_clean_safe_on_wB01

/-- info: 'EClosureCert.BugInjection.B01.b01_buggy_unsafe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B01.b01_buggy_unsafe_on_wB01

/-- info: 'EClosureCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B01.b01_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B01.b01_buggy_not_safe

/-- info: 'EClosureCert.BugInjection.B01.b01_buggy_refutes_thm21_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B01.b01_buggy_refutes_thm21_safety

/-! ### EClosureCert/BugInjection/B02_CondOverspend.lean -/

/-- info: 'EClosureCert.BugInjection.B02.b02_clean_safe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B02.b02_clean_safe_on_wB02

/-- info: 'EClosureCert.BugInjection.B02.b02_buggy_unsafe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B02.b02_buggy_unsafe_on_wB02

/-- info: 'EClosureCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B02.b02_buggy_refutes_prop22_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B02.b02_buggy_refutes_prop22_safety

/-! ### EClosureCert/BugInjection/B03_MissingLOOShare.lean -/

/-- info: 'EClosureCert.BugInjection.B03.b03_clean_safe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B03.b03_clean_safe_on_wB03

/-- info: 'EClosureCert.BugInjection.B03.b03_buggy_unsafe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B03.b03_buggy_unsafe_on_wB03

/-- info: 'EClosureCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B03.b03_buggy_refutes_loo_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B03.b03_buggy_refutes_loo_safety

/-! ### EClosureCert/BugInjection/B04_IncomparableMinTrap.lean -/

/-- info: 'EClosureCert.BugInjection.B04.b04_clean_safe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B04.b04_clean_safe_on_wB04

/-- info: 'EClosureCert.BugInjection.B04.b04_buggy_unsafe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B04.b04_buggy_unsafe_on_wB04

/-- info: 'EClosureCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B04.b04_buggy_refutes_min_validity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B04.b04_buggy_refutes_min_validity

/-! ### EClosureCert/BugInjection/B05_DiscreteGridTrap.lean -/

/-- info: 'EClosureCert.BugInjection.B05.b05_clean_safe_on_wB05' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B05.b05_clean_safe_on_wB05

/-- info: 'EClosureCert.BugInjection.B05.b05_buggy_unsafe_on_wB05' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B05.b05_buggy_unsafe_on_wB05

/-- info: 'EClosureCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B05.b05_buggy_refutes_grid_fixed_point_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B05.b05_buggy_refutes_grid_fixed_point_admissible

/-! ### EClosureCert/BugInjection/B06_UebhUnusedSlack.lean -/

/-- info: 'EClosureCert.BugInjection.B06.b06_clean_safe_on_wB06' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B06.b06_clean_safe_on_wB06

/-- info: 'EClosureCert.BugInjection.B06.b06_buggy_unsafe_on_wB06' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B06.b06_buggy_unsafe_on_wB06

/-- info: 'EClosureCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B06.b06_buggy_refutes_uebh_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B06.b06_buggy_refutes_uebh_optimality

/-! ### EClosureCert/BugInjection/B07_NonConvexBetaTrap.lean -/

/-- info: 'EClosureCert.BugInjection.B07.b07_clean_safe_on_wB07' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B07.b07_clean_safe_on_wB07

/-- info: 'EClosureCert.BugInjection.B07.b07_buggy_unsafe_on_wB07' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B07.b07_buggy_unsafe_on_wB07

/-- info: 'EClosureCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B07.b07_buggy_refutes_raw_beta_convexity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B07.b07_buggy_refutes_raw_beta_convexity

/-! ### EClosureCert/BugInjection/B08_RandomTRcebhTrap.lean -/

/-- info: 'EClosureCert.BugInjection.B08.b08_clean_safe_on_wB08' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B08.b08_clean_safe_on_wB08

/-- info: 'EClosureCert.BugInjection.B08.b08_buggy_unsafe_on_wB08' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B08.b08_buggy_unsafe_on_wB08

/-- info: 'EClosureCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy

/-- info: 'EClosureCert.BugInjection.B08.b08_buggy_refutes_random_T_rcebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.B08.b08_buggy_refutes_random_T_rcebh

/-! ### EClosureCert/Core.lean -/

/-- info: 'EClosureCert.Core.zero_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.zero_lt_iff

/-- info: 'EClosureCert.Core.lt_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.lt_zero_iff

/-- info: 'EClosureCert.Core.le_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_zero_iff

/-- info: 'EClosureCert.Core.eqv_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.eqv_zero_iff

/-- info: 'EClosureCert.Core.ecOfNat_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecOfNat_pos

/-- info: 'EClosureCert.Core.ecOfNat_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecOfNat_nonneg

/-- info: 'EClosureCert.Core.bleRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.bleRat_true_iff

/-- info: 'EClosureCert.Core.bleRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.bleRat_false_iff

/-- info: 'EClosureCert.Core.bltRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.bltRat_true_iff

/-- info: 'EClosureCert.Core.bltRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.bltRat_false_iff

/-- info: 'EClosureCert.Core.beqRat_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.beqRat_true_iff

/-- info: 'EClosureCert.Core.ecLeOfLt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecLeOfLt

/-- info: 'EClosureCert.Core.lt_irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.lt_irrefl

/-- info: 'EClosureCert.Core.not_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.not_le_of_lt

/-- info: 'EClosureCert.Core.not_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.not_lt_of_le

/-- info: 'EClosureCert.Core.lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.lt_trans

/-- info: 'EClosureCert.Core.le_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_congr

/-- info: 'EClosureCert.Core.lt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.lt_congr

/-- info: 'EClosureCert.Core.le_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_total

/-- info: 'EClosureCert.Core.lt_or_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.lt_or_ge

/-- info: 'EClosureCert.Core.neg_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.neg_eqv_congr

/-- info: 'EClosureCert.Core.ecNegLeNeg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecNegLeNeg

/-- info: 'EClosureCert.Core.neg_lt_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.neg_lt_neg

/-- info: 'EClosureCert.Core.neg_neg_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.neg_neg_eqv

/-- info: 'EClosureCert.Core.add_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_eqv_congr

/-- info: 'EClosureCert.Core.sub_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_eqv_congr

/-- info: 'EClosureCert.Core.mul_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_eqv_congr

/-- info: 'EClosureCert.Core.add_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_zero_eqv

/-- info: 'EClosureCert.Core.zero_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.zero_add_eqv

/-- info: 'EClosureCert.Core.add_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_assoc_eqv

/-- info: 'EClosureCert.Core.add_neg_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_neg_self_eqv

/-- info: 'EClosureCert.Core.sub_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_self_eqv

/-- info: 'EClosureCert.Core.mul_one_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_one_eqv

/-- info: 'EClosureCert.Core.one_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.one_mul_eqv

/-- info: 'EClosureCert.Core.mul_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_zero_eqv

/-- info: 'EClosureCert.Core.zero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.zero_mul_eqv

/-- info: 'EClosureCert.Core.mul_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_assoc_eqv

/-- info: 'EClosureCert.Core.mul_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_neg_eqv

/-- info: 'EClosureCert.Core.neg_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.neg_mul_eqv

/-- info: 'EClosureCert.Core.mul_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_add_eqv

/-- info: 'EClosureCert.Core.add_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_mul_eqv

/-- info: 'EClosureCert.Core.mul_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_sub_eqv

/-- info: 'EClosureCert.Core.sub_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_mul_eqv

/-- info: 'EClosureCert.Core.sub_nonneg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_nonneg_iff

/-- info: 'EClosureCert.Core.sub_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_pos_iff

/-- info: 'EClosureCert.Core.sub_eqv_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_eqv_zero_iff

/-- info: 'EClosureCert.Core.add_le_add_left_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.add_le_add_left_iff

/-- info: 'EClosureCert.Core.sub_le_iff_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sub_le_iff_le_add

/-- info: 'EClosureCert.Core.le_sub_iff_add_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_sub_iff_add_le

/-- info: 'EClosureCert.Core.mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_pos

/-- info: 'EClosureCert.Core.mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_lt_mul_of_pos_left

/-- info: 'EClosureCert.Core.mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_lt_mul_of_pos_right

/-- info: 'EClosureCert.Core.le_of_mul_le_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_of_mul_le_mul_of_pos_left

/-- info: 'EClosureCert.Core.le_of_mul_le_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_of_mul_le_mul_of_pos_right

/-- info: 'EClosureCert.Core.ecPowQ_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecPowQ_nonneg

/-- info: 'EClosureCert.Core.ecOfNat_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecOfNat_add_eqv

/-- info: 'EClosureCert.Core.ecOfNat_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecOfNat_mul_eqv

/-- info: 'EClosureCert.Core.ecOfNat_le_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecOfNat_le_of_le

/-- info: 'EClosureCert.Core.ecItePos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecItePos

/-- info: 'EClosureCert.Core.ecIteNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecIteNeg

/-- info: 'EClosureCert.Core.natMin_eq_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.natMin_eq_left

/-- info: 'EClosureCert.Core.natMin_eq_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.natMin_eq_right

/-- info: 'EClosureCert.Core.ecDitePos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecDitePos

/-- info: 'EClosureCert.Core.ecDiteNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecDiteNeg

/-- info: 'EClosureCert.Core.divPos_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.divPos_mul_cancel

/-- info: 'EClosureCert.Core.mul_divPos_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.mul_divPos_cancel

/-- info: 'EClosureCert.Core.divPos_le_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.divPos_le_iff_of_pos

/-- info: 'EClosureCert.Core.le_divPos_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_divPos_iff_of_pos

/-- info: 'EClosureCert.Core.divPos_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.divPos_nonneg

/-- info: 'EClosureCert.Core.ecDivRaw_eqv_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecDivRaw_eqv_divPos

/-- info: 'EClosureCert.Core.ecDivRaw_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecDivRaw_mul_cancel

/-- info: 'EClosureCert.Core.ecDivRaw_le_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecDivRaw_le_iff_of_pos

/-- info: 'EClosureCert.Core.le_ecDivRaw_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_ecDivRaw_iff_of_pos

/-- info: 'EClosureCert.Core.ecMin_le_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecMin_le_left

/-- info: 'EClosureCert.Core.ecMin_le_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecMin_le_right

/-- info: 'EClosureCert.Core.le_ecMin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_ecMin

/-- info: 'EClosureCert.Core.ecMin_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecMin_mono

/-- info: 'EClosureCert.Core.le_ecMax_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_ecMax_left

/-- info: 'EClosureCert.Core.le_ecMax_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.le_ecMax_right

/-- info: 'EClosureCert.Core.ecMax_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ecMax_le

/-- info: 'EClosureCert.Core.sumFinRatQ_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_eqv_congr

/-- info: 'EClosureCert.Core.sumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_le_sum

/-- info: 'EClosureCert.Core.sumFinRatQ_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_zero

/-- info: 'EClosureCert.Core.sumFinRatQ_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_add

/-- info: 'EClosureCert.Core.sumFinRatQ_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_neg

/-- info: 'EClosureCert.Core.sumFinRatQ_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_sub

/-- info: 'EClosureCert.Core.sumFinRatQ_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_mul_left

/-- info: 'EClosureCert.Core.sumFinRatQ_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_mul_right

/-- info: 'EClosureCert.Core.sumFinRatQ_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_const

/-- info: 'EClosureCert.Core.sumFinRatQ_term_le_of_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_term_le_of_nonneg

/-- info: 'EClosureCert.Core.sumFinRatQ_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.sumFinRatQ_swap

/-- info: 'EClosureCert.Core.ivPoint_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ivPoint_contains

/-- info: 'EClosureCert.Core.ivAdd_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ivAdd_contains

/-- info: 'EClosureCert.Core.ivNeg_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ivNeg_contains

/-- info: 'EClosureCert.Core.ivSub_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ivSub_contains

/-- info: 'EClosureCert.Core.ivMulNonneg_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Core.ivMulNonneg_contains

/-! ### EClosureCert/Proofs/CompositionalSafety.lean -/

/-- info: 'EClosureCert.Proofs.outwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.outwardLeGate_sound

/-- info: 'EClosureCert.Proofs.checkAllUpperBounds_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.checkAllUpperBounds_sound

/-- info: 'EClosureCert.Proofs.ec09_compositional_five_pillar_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ec09_compositional_five_pillar_safety

/-- info: 'EClosureCert.Proofs.ec10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ec10_dual_tcb_dominance

/-- info: 'EClosureCert.Proofs.ec10_anti_goodhart_gaming_detected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ec10_anti_goodhart_gaming_detected

/-- info: 'EClosureCert.Proofs.pairwise_w1_to_w8_cert_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.pairwise_w1_to_w8_cert_ok

/-- info: 'EClosureCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'EClosureCert.Proofs.eclosure_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.eclosure_wire_json_lf_hygiene

/-! ### EClosureCert/Proofs/CrcRecertification.lean -/

/-- info: 'EClosureCert.Proofs.lem31_loo_validity_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lem31_loo_validity_iff

/-- info: 'EClosureCert.Proofs.thm32_equal_share_budgets_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm32_equal_share_budgets_sum

/-- info: 'EClosureCert.Proofs.thm32_equal_share_recert_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm32_equal_share_recert_valid

/-- info: 'EClosureCert.Proofs.thm32_monotone_chain_eq38' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm32_monotone_chain_eq38

/-- info: 'EClosureCert.Proofs.crcRho_add_inv_eqv_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.crcRho_add_inv_eqv_one

/-- info: 'EClosureCert.Proofs.crcRho_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.crcRho_nonneg

/-- info: 'EClosureCert.Proofs.crcInvNp1_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.crcInvNp1_pos

/-- info: 'EClosureCert.Proofs.crcInvNp1_eqv_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.crcInvNp1_eqv_divPos

/-- info: 'EClosureCert.Proofs.lemB2_prop36_convex_one_step_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemB2_prop36_convex_one_step_feasible

/-- info: 'EClosureCert.Proofs.thm35_prop36_geometric_contraction_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm35_prop36_geometric_contraction_rate

/-- info: 'EClosureCert.Proofs.thm35_fixed_point_iff_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm35_fixed_point_iff_admissible

/-- info: 'EClosureCert.Proofs.twoType_table1_exact_values' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.twoType_table1_exact_values

/-- info: 'EClosureCert.Proofs.twoType_limit_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.twoType_limit_admissible

/-- info: 'EClosureCert.Proofs.w3_missing_share_breaches_loo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w3_missing_share_breaches_loo

/-- info: 'EClosureCert.Proofs.w4_incomparable_admissible_min_breaks_HLL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w4_incomparable_admissible_min_breaks_HLL

/-! ### EClosureCert/Proofs/GeneralizedEClosure.lean -/

/-- info: 'EClosureCert.Proofs.finExp_le_of_pointwise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.finExp_le_of_pointwise

/-- info: 'EClosureCert.Proofs.finExp_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.finExp_mul_left

/-- info: 'EClosureCert.Proofs.finExp_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.finExp_add

/-- info: 'EClosureCert.Proofs.thm21_certified_selection_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_certified_selection_valid

/-- info: 'EClosureCert.Proofs.thm21_certified_menu_envelope_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_certified_menu_envelope_bound

/-- info: 'EClosureCert.Proofs.thm21_canonical_e_valid_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_canonical_e_valid_spec

/-- info: 'EClosureCert.Proofs.thm21_valid_menu_iff_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_valid_menu_iff_certified

/-- info: 'EClosureCert.Proofs.thm21_closure_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_closure_laws

/-- info: 'EClosureCert.Proofs.thm21_closure_preserves_envelope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_closure_preserves_envelope

/-- info: 'EClosureCert.Proofs.thm21_eq27_certified_fixed_point' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm21_eq27_certified_fixed_point

/-- info: 'EClosureCert.Proofs.prop22_conditional_recertification_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop22_conditional_recertification_spec

/-- info: 'EClosureCert.Proofs.prop22_recertified_evalue_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop22_recertified_evalue_valid

/-- info: 'EClosureCert.Proofs.w1_invalid_evalue_breaches_risk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w1_invalid_evalue_breaches_risk

/-- info: 'EClosureCert.Proofs.w2_overspend_breaches_recert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w2_overspend_breaches_recert

/-! ### EClosureCert/Proofs/NonconvexAndAccounting.lean -/

/-- info: 'EClosureCert.Proofs.prop37_count_weighted_update_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop37_count_weighted_update_iff

/-- info: 'EClosureCert.Proofs.prop37_sweep_budget_shrink_no_reopen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop37_sweep_budget_shrink_no_reopen

/-- info: 'EClosureCert.Proofs.w5_discrete_grid_fixed_point_trap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w5_discrete_grid_fixed_point_trap

/-- info: 'EClosureCert.Proofs.sec41_ebh_singleton_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.sec41_ebh_singleton_collapse

/-- info: 'EClosureCert.Proofs.sec43_charge_accounting_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.sec43_charge_accounting_identity

/-- info: 'EClosureCert.Proofs.sec43_expected_rejections_identities' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.sec43_expected_rejections_identities

/-- info: 'EClosureCert.Proofs.w6_uebh_unused_slack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w6_uebh_unused_slack

/-! ### EClosureCert/Proofs/RandomizedEbh.lean -/

/-- info: 'EClosureCert.Proofs.suffixSumE_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.suffixSumE_step

/-- info: 'EClosureCert.Proofs.suffixSumE_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.suffixSumE_end

/-- info: 'EClosureCert.Proofs.sumFinRatQ_telescope' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.sumFinRatQ_telescope

/-- info: 'EClosureCert.Proofs.ruebhUncapped_diff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ruebhUncapped_diff

/-- info: 'EClosureCert.Proofs.ecMin_one_sub_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ecMin_one_sub_le

/-- info: 'EClosureCert.Proofs.lemC1_prop41_ruebh_valid_and_tails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC1_prop41_ruebh_valid_and_tails

/-- info: 'EClosureCert.Proofs.prop41_ruebh_dominates_uebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop41_ruebh_dominates_uebh

/-- info: 'EClosureCert.Proofs.prop41_ruebh_stochastically_largest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop41_ruebh_stochastically_largest

/-- info: 'EClosureCert.Proofs.lemC4_minorant_charges_nonneg_antitone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC4_minorant_charges_nonneg_antitone

/-- info: 'EClosureCert.Proofs.lemC4_slopes_antitone_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC4_slopes_antitone_trans

/-- info: 'EClosureCert.Proofs.minorant_scaled_le_phi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.minorant_scaled_le_phi

/-- info: 'EClosureCert.Proofs.minorant_vertex_eq_phi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.minorant_vertex_eq_phi

/-- info: 'EClosureCert.Proofs.lemC6_slope_difference_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC6_slope_difference_bound

/-- info: 'EClosureCert.Proofs.prop42_rcebh_all_subsets_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_all_subsets_valid

/-- info: 'EClosureCert.Proofs.prop42_rcebh_dominates_ruebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_dominates_ruebh

/-- info: 'EClosureCert.Proofs.subset_suffix_intersection_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.subset_suffix_intersection_ge

/-- info: 'EClosureCert.Proofs.prop42_rcebh_lp_duality_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_lp_duality_optimality

/-- info: 'EClosureCert.Proofs.w7_ruebh_strictly_dominates_uebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w7_ruebh_strictly_dominates_uebh

/-- info: 'EClosureCert.Proofs.w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap

/-- info: 'EClosureCert.Proofs.rem44_random_T_rcebh_fails_while_ruebh_holds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.rem44_random_T_rcebh_fails_while_ruebh_holds

/-! ### EClosureCert.lean -/

/-- info: 'EClosureCert.eclosurecert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.eclosurecert_wire_json_lf_hygiene

/-- info: 'EClosureCert.eclosurecert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.eclosurecert_frontier_complete_pack
