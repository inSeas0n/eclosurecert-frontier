/-
  EClosureCert.Proofs.GeneralizedEClosure — Pillar 1 Proofs (Thm. 2.1, Prop. 2.2, W1, W2)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.GeneralizedEClosure

namespace EClosureCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec
open EClosureCert.Core

/-! ### 1. Finite-Support Expectation Monotonicity & Linearity -/

theorem finExp_le_of_pointwise {m : Nat} (P : FinDist m) {f g : Fin m → RatQ}
    (hle : ∀ x : Fin m, RatQ.le (f x) (g x)) :
    RatQ.le (finExp P f) (finExp P g) :=
  sumFinRatQ_le_sum (fun x => RatQ.mul_le_mul_of_nonneg_left (hle x) (P.nonneg x))

theorem finExp_mul_left {m : Nat} (P : FinDist m) (c : RatQ) (f : Fin m → RatQ) :
    RatQ.eqv (finExp P (fun x => RatQ.mul c (f x))) (RatQ.mul c (finExp P f)) := by
  unfold finExp
  refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun x => ?_)) (sumFinRatQ_mul_left c _)
  refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv (P.prob x) c (f x))) ?_
  refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv (P.prob x) c) (RatQ.eqv_refl (f x))) ?_
  exact mul_assoc_eqv c (P.prob x) (f x)

theorem finExp_add {m : Nat} (P : FinDist m) (f g : Fin m → RatQ) :
    RatQ.eqv (finExp P (fun x => RatQ.add (f x) (g x)))
             (RatQ.add (finExp P f) (finExp P g)) := by
  unfold finExp
  refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun x => mul_add_eqv (P.prob x) (f x) (g x))) ?_
  exact sumFinRatQ_add _ _

/-! ### 2. Theorem 2.1 — Generalized e-Closure Validity, Correspondence & Closure Laws -/

/-- Theorem 2.1 (Eq. 2.1 & Eq. 2.6): Every selection from certified menu `C_alpha(E)` controls
    every state-risk expected loss at level `alpha_t(s)`. -/
theorem thm21_certified_selection_valid {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (hValid : IsValidECollection dp E)
    (sel : Fin m → A) (hSel : ∀ x, certMenu dp E x (sel x)) :
    ∀ s t (P : FinDist m), dp.inClass s P →
      RatQ.le (finExp P (fun x => dp.loss s t (sel x) x)) (dp.alpha s t) := by
  intro s t P hP
  have hpt : ∀ x, RatQ.le (dp.loss s t (sel x) x) (RatQ.mul (dp.alpha s t) (E s t x)) :=
    fun x => hSel x s t
  have h1 := finExp_le_of_pointwise P hpt
  have h2 := le_congr (RatQ.eqv_refl _) (finExp_mul_left P (dp.alpha s t) (E s t)) h1
  have h3 := RatQ.mul_le_mul_of_nonneg_left (hValid.2 s t P hP) (ecLeOfLt (dp.alpha_pos s t))
  exact RatQ.le_trans h2 (le_congr (RatQ.eqv_refl _) (mul_one_eqv (dp.alpha s t)) h3)

/-- Theorem 2.1 (Eq. 2.6 supremum form): Any envelope `g` of `C_alpha(E)` obeys `E_P[g] <= alpha`. -/
theorem thm21_certified_menu_envelope_bound {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (hValid : IsValidECollection dp E)
    (g : S → T → Fin m → RatQ) (hEnv : IsMenuEnvelope dp (certMenu dp E) g) :
    ∀ s t (P : FinDist m), dp.inClass s P →
      RatQ.le (finExp P (g s t)) (dp.alpha s t) := by
  intro s t P hP
  have hgLe : ∀ x, RatQ.le (g s t x) (RatQ.mul (dp.alpha s t) (E s t x)) :=
    fun x => hEnv.2.2 s t x (RatQ.mul (dp.alpha s t) (E s t x)) (fun a ha => ha s t)
  have h1 := finExp_le_of_pointwise P hgLe
  have h2 := le_congr (RatQ.eqv_refl _) (finExp_mul_left P (dp.alpha s t) (E s t)) h1
  have h3 := RatQ.mul_le_mul_of_nonneg_left (hValid.2 s t P hP) (ecLeOfLt (dp.alpha_pos s t))
  exact RatQ.le_trans h2 (le_congr (RatQ.eqv_refl _) (mul_one_eqv (dp.alpha s t)) h3)

/-- Tier-1 ValidEValSpec bridge: canonical e-values of any valid menu satisfy `ValidEValSpec`. -/
theorem thm21_canonical_e_valid_spec {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hValid : IsValidMenu dp M g) (s : S) (t : T) (P : FinDist m) (hP : dp.inClass s P) :
    ValidEValSpec P.prob (canonicalE dp g s t) := by
  refine ⟨fun x => ⟨P.nonneg x, divPos_nonneg (hValid.1.1 s t x) (dp.alpha_pos s t)⟩,
          P.sum_one, ?_⟩
  have hmul : RatQ.eqv (RatQ.mul (dp.alpha s t) (finExp P (canonicalE dp g s t)))
                       (finExp P (g s t)) := by
    refine RatQ.eqv_trans (RatQ.eqv_symm (finExp_mul_left P (dp.alpha s t) (canonicalE dp g s t))) ?_
    unfold finExp canonicalE
    exact sumFinRatQ_eqv_congr (fun x =>
      mul_eqv_congr (RatQ.eqv_refl (P.prob x)) (mul_divPos_cancel (g s t x) (dp.alpha s t) (dp.alpha_pos s t)))
  have hle : RatQ.le (RatQ.mul (dp.alpha s t) (finExp P (canonicalE dp g s t)))
                     (RatQ.mul (dp.alpha s t) RatQ.one) :=
    le_congr (RatQ.eqv_symm hmul) (RatQ.eqv_symm (mul_one_eqv (dp.alpha s t))) (hValid.2 s t P hP)
  exact le_of_mul_le_mul_of_pos_left hle (dp.alpha_pos s t)

/-- Theorem 2.1 (Equivalence): Menu `M` with envelope `g` is valid iff `M ⊆ C_alpha(E)`
    for some valid e-collection `E` (discharging `CertifiedActionSpec`). -/
theorem thm21_valid_menu_iff_certified {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hEnv : IsMenuEnvelope dp M g) :
    IsValidMenu dp M g ↔
      ∃ E : S → T → Fin m → RatQ,
        IsValidECollection dp E ∧
        ∀ x a, M x a → CertifiedActionSpec (fun s t => dp.loss s t a x) dp.alpha (fun s t => E s t x) := by
  constructor
  · intro hVal
    refine ⟨canonicalE dp g, ⟨?_, ?_⟩, ?_⟩
    · intro s t x
      exact divPos_nonneg (hEnv.1 s t x) (dp.alpha_pos s t)
    · intro s t P hP
      exact (thm21_canonical_e_valid_spec dp M g hVal s t P hP).2.2
    · intro x a ha s t
      have hga : RatQ.le (dp.loss s t a x) (g s t x) := hEnv.2.1 s t x a ha
      exact le_congr (RatQ.eqv_refl _)
        (RatQ.eqv_symm (mul_divPos_cancel (g s t x) (dp.alpha s t) (dp.alpha_pos s t))) hga
  · rintro ⟨E, hEVal, hSub⟩
    refine ⟨hEnv, ?_⟩
    intro s t P hP
    have hgLe : ∀ x, RatQ.le (g s t x) (RatQ.mul (dp.alpha s t) (E s t x)) :=
      fun x => hEnv.2.2 s t x (RatQ.mul (dp.alpha s t) (E s t x)) (fun a ha => hSub x a ha s t)
    have h1 := finExp_le_of_pointwise P hgLe
    have h2 := le_congr (RatQ.eqv_refl _) (finExp_mul_left P (dp.alpha s t) (E s t)) h1
    have h3 := RatQ.mul_le_mul_of_nonneg_left (hEVal.2 s t P hP) (ecLeOfLt (dp.alpha_pos s t))
    exact RatQ.le_trans h2 (le_congr (RatQ.eqv_refl _) (mul_one_eqv (dp.alpha s t)) h3)

/-- Theorem 2.1 (Eq. 2.5): Loss closure `menuClosure` is extensive, monotone & idempotent
    (discharging Tier-1 `EClosureLawsSpec`). -/
theorem thm21_closure_laws {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A) :
    EClosureLawsSpec (menuClosure dp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M x a ha s t u hu
    exact hu a ha
  · intro M1 M2 hSub x a ha s t u hu
    exact ha s t u (fun a' ha' => hu a' (hSub x a' ha'))
  · intro M x a
    constructor
    · intro ha s t u hu
      exact ha s t u (fun a' ha' => ha' s t u hu)
    · intro ha s t u hu
      exact ha s t u (fun a' ha' => hu a' (fun s' t' u' hu' => hu' a' ha'))

/-- Theorem 2.1: Loss closure preserves every menu envelope. -/
theorem thm21_closure_preserves_envelope {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hEnv : IsMenuEnvelope dp M g) :
    IsMenuEnvelope dp (menuClosure dp M) g := by
  refine ⟨hEnv.1, ?_, ?_⟩
  · intro s t x a ha
    exact ha s t (g s t x) (fun a' ha' => hEnv.2.1 s t x a' ha')
  · intro s t x u hu
    exact hEnv.2.2 s t x u (fun a ha => hu a (fun s' t' u' hu' => hu' a ha))

/-- Theorem 2.1 (Eq. 2.7): If `M = C_alpha(E)` with envelope `g`, then `M = C_alpha(E^M)`. -/
theorem thm21_eq27_certified_fixed_point {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hEq : ∀ x a, M x a ↔ certMenu dp E x a)
    (hEnv : IsMenuEnvelope dp M g) :
    ∀ x a, M x a ↔ certMenu dp (canonicalE dp g) x a := by
  intro x a
  constructor
  · intro ha s t
    exact le_congr (RatQ.eqv_refl _)
      (RatQ.eqv_symm (mul_divPos_cancel (g s t x) (dp.alpha s t) (dp.alpha_pos s t)))
      (hEnv.2.1 s t x a ha)
  · intro hc
    apply (hEq x a).mpr
    intro s t
    have hga : RatQ.le (dp.loss s t a x) (g s t x) :=
      le_congr (RatQ.eqv_refl _)
        (mul_divPos_cancel (g s t x) (dp.alpha s t) (dp.alpha_pos s t)) (hc s t)
    have hgE : RatQ.le (g s t x) (RatQ.mul (dp.alpha s t) (E s t x)) :=
      hEnv.2.2 s t x (RatQ.mul (dp.alpha s t) (E s t x)) (fun a' ha' => ((hEq x a').mp ha') s t)
    exact RatQ.le_trans hga hgE

/-! ### 3. Proposition 2.2 — Conditional Recertification -/

/-- Proposition 2.2 (Eqs. 2.8-2.9): Conditional recertification spends `W <= B - H` without
    exceeding risk budget `alpha` (discharging Tier-1 `CondRecertSpec`). -/
theorem prop22_conditional_recertification_spec {k : Nat}
    (pV gCond hBound bBound wCond : Fin k → RatQ) (alpha : RatQ) :
    CondRecertSpec pV gCond hBound bBound wCond alpha := by
  intro hp hg hw hb
  have hpt : ∀ v : Fin k, RatQ.le (RatQ.add (gCond v) (wCond v)) (bBound v) := by
    intro v
    have h1 := RatQ.add_le_add (hg v).1 (hw v).2
    have hr : RatQ.eqv (RatQ.add (hBound v) (RatQ.sub (bBound v) (hBound v))) (bBound v) := by
      refine RatQ.eqv_trans (RatQ.add_comm_eqv (hBound v) (RatQ.sub (bBound v) (hBound v))) ?_
      unfold RatQ.sub
      refine RatQ.eqv_trans (add_assoc_eqv (bBound v) (RatQ.neg (hBound v)) (hBound v)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (hBound v)) (hBound v)) (add_neg_self_eqv (hBound v)))) ?_
      exact add_zero_eqv (bBound v)
    exact le_congr (RatQ.eqv_refl _) hr h1
  have hsum := sumFinRatQ_le_sum (fun v => RatQ.mul_le_mul_of_nonneg_left (hpt v) (hp v))
  exact RatQ.le_trans hsum hb

/-- Proposition 2.2: On any `CondRecertModel`, `(g + W) / alpha` satisfies `ValidEValSpec`
    and its recertified upper bound dominates baseline `g`. -/
theorem prop22_recertified_evalue_valid {k : Nat} (m : CondRecertModel k) :
    ValidEValSpec m.pV.prob
      (fun v => RatQ.divPos (RatQ.add (m.gCond v) (m.wCond v)) m.alpha m.alpha_pos) ∧
    (∀ v : Fin k, RatQ.le (m.gCond v) (RatQ.add (m.gCond v) (m.wCond v))) := by
  refine ⟨⟨fun v => ⟨m.pV.nonneg v,
            divPos_nonneg (le_congr (add_zero_eqv RatQ.zero) (RatQ.eqv_refl _)
              (RatQ.add_le_add (m.g_nonneg v) (m.w_nonneg v))) m.alpha_pos⟩,
           m.pV.sum_one, ?_⟩, ?_⟩
  · have hbound : RatQ.le (finExp m.pV (fun v => RatQ.add (m.gCond v) (m.wCond v))) m.alpha :=
      prop22_conditional_recertification_spec m.pV.prob m.gCond m.hBound m.bBound m.wCond m.alpha
        m.pV.nonneg (fun v => ⟨m.g_le_h v, m.h_le_b v⟩)
        (fun v => ⟨m.w_nonneg v, m.w_le_slack v⟩) m.b_exp_le_alpha
    have hmul : RatQ.eqv
        (RatQ.mul m.alpha (finExp m.pV (fun v => RatQ.divPos (RatQ.add (m.gCond v) (m.wCond v)) m.alpha m.alpha_pos)))
        (finExp m.pV (fun v => RatQ.add (m.gCond v) (m.wCond v))) := by
      refine RatQ.eqv_trans (RatQ.eqv_symm (finExp_mul_left m.pV m.alpha _)) ?_
      unfold finExp
      exact sumFinRatQ_eqv_congr (fun v =>
        mul_eqv_congr (RatQ.eqv_refl (m.pV.prob v)) (mul_divPos_cancel _ m.alpha m.alpha_pos))
    have hle := le_congr (RatQ.eqv_symm hmul) (RatQ.eqv_symm (mul_one_eqv m.alpha)) hbound
    exact le_of_mul_le_mul_of_pos_left hle m.alpha_pos
  · intro v
    exact le_congr (add_zero_eqv (m.gCond v)) (RatQ.eqv_refl _)
      (RatQ.add_le_add (RatQ.le_refl (m.gCond v)) (m.w_nonneg v))

/-! ### 4. Concrete Sharpness Witnesses W1 & W2 (Exact Match to Z3 `EC01`/`EC02`) -/

/-- Witness W1: Invalid e-value (`E[E] = 3/2 > 1`) permits certified action with `E[L] = 7/64 > 1/10`. -/
theorem w1_invalid_evalue_breaches_risk :
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Evals i))) ⟨3, 2, by decide⟩ ∧
    RatQ.lt RatQ.one (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Evals i))) ∧
    (∀ i : Fin 2, RatQ.le (w1Losses i) (RatQ.mul w1Alpha (w1Evals i))) ∧
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) ⟨7, 64, by decide⟩ ∧
    RatQ.lt w1Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro i
  cases i using Fin.cases with
  | zero => decide
  | succ j =>
    cases j using Fin.cases with
    | zero => decide
    | succ k => exact False.elim (Nat.not_lt_zero _ k.isLt)

/-- Witness W2: Overspending `W > B - H` yields `E[g + W] = 1 > 1/5 = alpha`. -/
theorem w2_overspend_breaches_recert :
    RatQ.lt (RatQ.sub (w2B ⟨0, by decide⟩) (w2H ⟨0, by decide⟩)) (w2W ⟨0, by decide⟩) ∧
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) RatQ.one ∧
    RatQ.lt w2Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) := by
  exact ⟨by decide, by decide, by decide⟩

end EClosureCert.Proofs
