/-
  EClosureCert.Proofs.CrcRecertification — Pillar 2 Proofs (Lem. 3.1, Thm. 3.2, Lem. B.2,
  Thm. 3.5, Prop. 3.6, Table 1 Two-Type Exact Recurrence, W3, W4)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.CrcRecertification

namespace EClosureCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec
open EClosureCert.Core

/-! ### 1. Lemma 3.1 & Theorem 3.2 — Exact LOO Validity & Equal-Share Recertification -/

/-- Lemma 3.1 (Eq. 3.5): Uniform-permutation risk `T_A(S)/(n+1) <= alpha` iff `LooCrcValidSpec`. -/
theorem lem31_loo_validity_iff {n : Nat} (losses : Fin (n + 1) → RatQ) (alpha : RatQ) :
    RatQ.le (RatQ.divPos (crcTotalLoss losses) (ecOfNat (n + 1)) (ecOfNat_pos (n + 1) (Nat.zero_lt_succ n)))
            alpha ↔
    LooCrcValidSpec losses alpha := by
  unfold crcTotalLoss LooCrcValidSpec
  rw [divPos_le_iff_of_pos _ _ _ (ecOfNat_pos (n + 1) (Nat.zero_lt_succ n))]
  constructor
  · intro h
    exact le_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv alpha (ecOfNat (n + 1))) h
  · intro h
    exact le_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv (ecOfNat (n + 1)) alpha) h

/-- Eq. 3.6: Equal-share recertified budgets sum identically to `(n + 1) * alpha`. -/
theorem thm32_equal_share_budgets_sum {n : Nat} (r : Fin (n + 1) → RatQ) (alpha : RatQ) :
    RatQ.eqv (sumFinRatQ (crcEqualBudget r alpha)) (RatQ.mul (ecOfNat (n + 1)) alpha) := by
  unfold crcEqualBudget crcEqualShare crcUnusedBudget crcTotalLoss
  have hpos := ecOfNat_pos (n + 1) (Nat.zero_lt_succ n)
  refine RatQ.eqv_trans (sumFinRatQ_add r (fun _ => _)) ?_
  refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (sumFinRatQ_const (n + 1) _)) ?_
  refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (mul_divPos_cancel _ (ecOfNat (n + 1)) hpos)) ?_
  refine RatQ.eqv_trans (RatQ.add_comm_eqv _ _) ?_
  unfold RatQ.sub
  refine RatQ.eqv_trans (add_assoc_eqv _ (RatQ.neg (sumFinRatQ r)) (sumFinRatQ r)) ?_
  refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
    (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) ?_
  exact add_zero_eqv _

/-- Theorem 3.2 (Eq. 3.7): Any controller whose held-out losses increase by at most
    `Delta_A(S)/(n+1)` preserves exact LOO validity `T_{RA}(S) <= (n + 1) * alpha`. -/
theorem thm32_equal_share_recert_valid {n : Nat}
    (rA rNew : Fin (n + 1) → RatQ) (alpha : RatQ)
    (hStep : ∀ i : Fin (n + 1), RatQ.le (RatQ.sub (rNew i) (rA i)) (crcEqualShare rA alpha)) :
    LooCrcValidSpec rNew alpha := by
  unfold LooCrcValidSpec
  have hpt : ∀ i : Fin (n + 1), RatQ.le (rNew i) (crcEqualBudget rA alpha i) := by
    intro i
    have hi := (sub_le_iff_le_add (rNew i) (rA i) (crcEqualShare rA alpha)).mp (hStep i)
    exact le_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv (crcEqualShare rA alpha) (rA i)) hi
  exact RatQ.le_trans (sumFinRatQ_le_sum hpt)
    (RatQ.le_of_eqv (thm32_equal_share_budgets_sum rA alpha))

/-- Theorem 3.2 (Eq. 3.8): Abstract monotone iteration chain `A^(k+1) <= A^(k) <= A_env <= A_CRC`. -/
theorem thm32_monotone_chain_eq38 {Ctrl : Type}
    (leCtrl : Ctrl → Ctrl → Prop)
    (leTrans : ∀ a b c, leCtrl a b → leCtrl b c → leCtrl a c)
    (leRefl : ∀ a, leCtrl a a)
    (valid : Ctrl → Prop)
    (R : Ctrl → Ctrl)
    (hRValid : ∀ A, valid A → valid (R A))
    (hRLe : ∀ A, valid A → leCtrl (R A) A)
    (aEnv aCrc : Ctrl)
    (hEnvValid : valid aEnv)
    (hEnvLeCrc : leCtrl aEnv aCrc) :
    let iter : Nat → Ctrl := fun k => Nat.rec aEnv (fun _ cur => R cur) k
    ∀ k : Nat, valid (iter k) ∧ leCtrl (iter (k + 1)) (iter k) ∧
      leCtrl (iter k) aEnv ∧ leCtrl (iter k) aCrc := by
  intro iter k
  induction k with
  | zero =>
    exact ⟨hEnvValid, hRLe aEnv hEnvValid, leRefl aEnv, hEnvLeCrc⟩
  | succ m ih =>
    have hvNext : valid (iter (m + 1)) := hRValid (iter m) ih.1
    have hStep : leCtrl (iter (m + 2)) (iter (m + 1)) := hRLe (iter (m + 1)) hvNext
    have hToEnv : leCtrl (iter (m + 1)) aEnv := leTrans _ _ _ ih.2.1 ih.2.2.1
    have hToCrc : leCtrl (iter (m + 1)) aCrc := leTrans _ _ _ hToEnv hEnvLeCrc
    exact ⟨hvNext, hStep, hToEnv, hToCrc⟩

/-! ### 2. Lemma B.2, Theorem 3.5 & Proposition 3.6 — Convex Contraction `rho = n/(n+1)` -/

theorem crcRho_add_inv_eqv_one (n : Nat) :
    RatQ.eqv (RatQ.add (crcRho n) (crcInvNp1 n)) RatQ.one := by
  unfold crcRho crcInvNp1
  show ((n : Int) * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((1 : Nat) : Int) =
       1 * (((n + 1) * (n + 1) : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.natCast_mul, Int.one_mul, Int.one_mul,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem crcRho_nonneg (n : Nat) : RatQ.le RatQ.zero (crcRho n) := by
  rw [RatQ.zero_le_iff]
  exact Int.natCast_nonneg n

theorem crcInvNp1_pos (n : Nat) : RatQ.lt RatQ.zero (crcInvNp1 n) := by
  rw [zero_lt_iff]
  exact (by decide : (0 : Int) < 1)

theorem crcInvNp1_eqv_divPos (n : Nat) (x : RatQ) :
    RatQ.eqv (RatQ.mul (crcInvNp1 n) x)
             (RatQ.divPos x (ecOfNat (n + 1)) (ecOfNat_pos (n + 1) (Nat.zero_lt_succ n))) := by
  have hpos := ecOfNat_pos (n + 1) (Nat.zero_lt_succ n)
  have h1 : RatQ.eqv (RatQ.mul (crcInvNp1 n) (ecOfNat (n + 1))) RatQ.one := by
    unfold crcInvNp1 ecOfNat RatQ.ofInt
    show (1 * ((n + 1 : Nat) : Int)) * ((1 : Nat) : Int) = 1 * (((n + 1) * 1 : Nat) : Int)
    rw [Int.one_mul, Int.one_mul, Nat.mul_one, Int.natCast_one, Int.mul_one]
  have hprod : RatQ.eqv
      (RatQ.mul (RatQ.mul (crcInvNp1 n) x) (ecOfNat (n + 1)))
      (RatQ.mul (RatQ.divPos x (ecOfNat (n + 1)) hpos) (ecOfNat (n + 1))) := by
    refine RatQ.eqv_trans ?_ (RatQ.eqv_symm (divPos_mul_cancel x (ecOfNat (n + 1)) hpos))
    refine RatQ.eqv_trans (mul_assoc_eqv (crcInvNp1 n) x (ecOfNat (n + 1))) ?_
    refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv x (ecOfNat (n + 1)))) ?_
    refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv (crcInvNp1 n) (ecOfNat (n + 1)) x)) ?_
    refine RatQ.eqv_trans (mul_eqv_congr h1 (RatQ.eqv_refl x)) ?_
    exact one_mul_eqv x
  exact RatQ.le_antisymm_eqv
    (le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv hprod) hpos)
    (le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv (RatQ.eqv_symm hprod)) hpos)

/-- Lemma B.2 & Proposition 3.6 (Eq. 3.10): For arbitrary risk index `T` and convex non-increasing
    losses on `[lamLo, lamHi]`, if `C <= A` are both jointly valid on augmented sample `S`, then
    the interpolated action `a = rho * A + C/(n+1)` is feasible in Eq. (3.12) for every risk `t`. -/
theorem lemB2_prop36_convex_one_step_feasible {n : Nat} {Z T : Type}
    (F : ConvexLossFamily Z T)
    (z : Fin (n + 1) → Z) (aAct cAct : Fin (n + 1) → RatQ)
    (hDom : ∀ i, RatQ.le F.lamLo (cAct i) ∧ RatQ.le (cAct i) (aAct i) ∧ RatQ.le (aAct i) F.lamHi)
    (hValidC : ∀ t : T, LooCrcValidSpec (fun i => F.loss t (z i) (cAct i)) (F.alpha t))
    (idx : Fin (n + 1)) (t : T) :
    RatQ.le
      (RatQ.sub (F.loss t (z idx) (crcInterp n (aAct idx) (cAct idx)))
                (F.loss t (z idx) (aAct idx)))
      (crcEqualShare (fun i => F.loss t (z i) (aAct i)) (F.alpha t)) := by
  let rA : Fin (n + 1) → RatQ := fun i => F.loss t (z i) (aAct i)
  let rC : Fin (n + 1) → RatQ := fun i => F.loss t (z i) (cAct i)
  -- Each held-out diff `rC i - rA i >= 0` because `cAct i <= aAct i` and loss is non-increasing
  have hdiff_nn : ∀ i : Fin (n + 1), RatQ.le RatQ.zero (RatQ.sub (rC i) (rA i)) := by
    intro i
    exact (sub_nonneg_iff (rC i) (rA i)).mpr (F.nonincreasing t (z i) (cAct i) (aAct i) (hDom i).2.1)
  -- Held-out diff at `idx` <= sum of diffs = T_C - T_A <= Delta_A
  have hdiff_le_sum : RatQ.le (RatQ.sub (rC idx) (rA idx))
      (sumFinRatQ (fun i => RatQ.sub (rC i) (rA i))) :=
    sumFinRatQ_term_le_of_nonneg (fun i => RatQ.sub (rC i) (rA i)) hdiff_nn idx
  have hsum_le_delta : RatQ.le (sumFinRatQ (fun i => RatQ.sub (rC i) (rA i)))
      (crcUnusedBudget rA (F.alpha t)) := by
    unfold crcUnusedBudget crcTotalLoss
    have hsub : RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (rC i) (rA i)))
                         (RatQ.sub (sumFinRatQ rC) (sumFinRatQ rA)) := sumFinRatQ_sub rC rA
    exact le_congr (RatQ.eqv_symm hsub) (RatQ.eqv_refl _)
      (RatQ.add_le_add (hValidC t) (RatQ.le_refl (RatQ.neg (sumFinRatQ rA))))
  have hdiff_le_delta : RatQ.le (RatQ.sub (rC idx) (rA idx)) (crcUnusedBudget rA (F.alpha t)) :=
    RatQ.le_trans hdiff_le_sum hsum_le_delta
  -- Convexity: `l(z, interp) <= rho * l(z, a) + (1/(n+1)) * l(z, c)`
  -- Subtracting `l(z, a) = (rho + 1/(n+1)) * l(z, a)` gives `(1/(n+1)) * (l(z, c) - l(z, a))`
  have hconv := F.convex_interp n t (z idx) (aAct idx) (cAct idx)
    (hDom idx).1 (hDom idx).2.1 (hDom idx).2.2
  have hsub_conv : RatQ.le
      (RatQ.sub (F.loss t (z idx) (crcInterp n (aAct idx) (cAct idx))) (rA idx))
      (RatQ.mul (crcInvNp1 n) (RatQ.sub (rC idx) (rA idx))) := by
    have hrhs_eqv : RatQ.eqv
        (RatQ.sub (RatQ.add (RatQ.mul (crcRho n) (rA idx)) (RatQ.mul (crcInvNp1 n) (rC idx))) (rA idx))
        (RatQ.mul (crcInvNp1 n) (RatQ.sub (rC idx) (rA idx))) := by
      have h1 : RatQ.eqv (rA idx) (RatQ.add (RatQ.mul (crcRho n) (rA idx)) (RatQ.mul (crcInvNp1 n) (rA idx))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (one_mul_eqv (rA idx)))
          (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (crcRho_add_inv_eqv_one n)) (RatQ.eqv_refl (rA idx)))
            (add_mul_eqv (crcRho n) (crcInvNp1 n) (rA idx)))
      have h2 : RatQ.eqv
          (RatQ.add (RatQ.mul (crcInvNp1 n) (RatQ.sub (rC idx) (rA idx))) (rA idx))
          (RatQ.add (RatQ.mul (crcRho n) (rA idx)) (RatQ.mul (crcInvNp1 n) (rC idx))) := by
        refine RatQ.eqv_trans (add_eqv_congr (mul_sub_eqv (crcInvNp1 n) (rC idx) (rA idx)) h1) ?_
        unfold RatQ.sub
        let x := RatQ.mul (crcInvNp1 n) (rC idx)
        let y := RatQ.mul (crcInvNp1 n) (rA idx)
        let w := RatQ.mul (crcRho n) (rA idx)
        refine RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) (RatQ.add w y)) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl x)
          (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv w y))
            (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg y) y w))
              (RatQ.eqv_trans (add_eqv_congr
                (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y)) (RatQ.eqv_refl w))
                (zero_add_eqv w))))) ?_
        exact RatQ.add_comm_eqv x w
      exact (sub_eqv_zero_iff _ _).mp (by
        have hstep := add_eqv_congr (RatQ.eqv_symm h2) (RatQ.eqv_refl (RatQ.neg (rA idx)))
        -- Direct check via `le_antisymm_eqv` using `sub_le_iff_le_add`
        have hle1 : RatQ.le
            (RatQ.sub (RatQ.add (RatQ.mul (crcRho n) (rA idx)) (RatQ.mul (crcInvNp1 n) (rC idx))) (rA idx))
            (RatQ.mul (crcInvNp1 n) (RatQ.sub (rC idx) (rA idx))) :=
          (sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h2))
        have hle2 : RatQ.le
            (RatQ.mul (crcInvNp1 n) (RatQ.sub (rC idx) (rA idx)))
            (RatQ.sub (RatQ.add (RatQ.mul (crcRho n) (rA idx)) (RatQ.mul (crcInvNp1 n) (rC idx))) (rA idx)) :=
          (le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv h2)
        exact (sub_eqv_zero_iff _ _).mpr (RatQ.le_antisymm_eqv hle1 hle2))
    exact le_congr (RatQ.eqv_refl _) hrhs_eqv
      (RatQ.add_le_add hconv (RatQ.le_refl (RatQ.neg (rA idx))))
  have hscaled := RatQ.mul_le_mul_of_nonneg_left hdiff_le_delta (ecLeOfLt (crcInvNp1_pos n))
  have hshare : RatQ.eqv (RatQ.mul (crcInvNp1 n) (crcUnusedBudget rA (F.alpha t)))
                         (crcEqualShare rA (F.alpha t)) :=
    crcInvNp1_eqv_divPos n (crcUnusedBudget rA (F.alpha t))
  exact RatQ.le_trans hsub_conv (le_congr (RatQ.eqv_refl _) hshare hscaled)

/-- Theorem 3.5 & Proposition 3.6 (Eq. 3.9): Geometric contraction rate `rho^k` for arbitrary `n, k`
    (discharging Tier-1 `ConvexContractionRateSpec`). -/
theorem thm35_prop36_geometric_contraction_rate (n : Nat) (aSeq : Nat → RatQ)
    (aInf lamLo lamHi : RatQ)
    (hDom : RatQ.le lamLo aInf ∧ RatQ.le (aSeq 0) lamHi)
    (hGeInf : ∀ k, RatQ.le aInf (aSeq k))
    (hContract : ∀ k, RatQ.le (aSeq (k + 1)) (crcInterp n (aSeq k) aInf)) :
    ∀ k : Nat, ConvexContractionRateSpec (aSeq k) aInf (aSeq 0) lamLo lamHi (ecPowQ (crcRho n) k) := by
  intro k
  have hstep_gap : ∀ m, RatQ.le (RatQ.sub (aSeq (m + 1)) aInf)
      (RatQ.mul (crcRho n) (RatQ.sub (aSeq m) aInf)) := by
    intro m
    have hc := hContract m
    have hdiff : RatQ.eqv (RatQ.sub (crcInterp n (aSeq m) aInf) aInf)
                          (RatQ.mul (crcRho n) (RatQ.sub (aSeq m) aInf)) := by
      have h1 : RatQ.eqv aInf (RatQ.add (RatQ.mul (crcRho n) aInf) (RatQ.mul (crcInvNp1 n) aInf)) :=
        RatQ.eqv_trans (RatQ.eqv_symm (one_mul_eqv aInf))
          (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (crcRho_add_inv_eqv_one n)) (RatQ.eqv_refl aInf))
            (add_mul_eqv (crcRho n) (crcInvNp1 n) aInf))
      have h2 : RatQ.eqv
          (RatQ.add (RatQ.mul (crcRho n) (RatQ.sub (aSeq m) aInf)) aInf)
          (crcInterp n (aSeq m) aInf) := by
        unfold crcInterp
        refine RatQ.eqv_trans (add_eqv_congr (mul_sub_eqv (crcRho n) (aSeq m) aInf) h1) ?_
        unfold RatQ.sub
        let x := RatQ.mul (crcRho n) (aSeq m)
        let y := RatQ.mul (crcRho n) aInf
        let w := RatQ.mul (crcInvNp1 n) aInf
        refine RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) (RatQ.add y w)) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl x)
          (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg y) y w))
            (RatQ.eqv_trans (add_eqv_congr
              (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y)) (RatQ.eqv_refl w))
              (zero_add_eqv w)))) ?_
        exact RatQ.eqv_refl _
      exact RatQ.le_antisymm_eqv
        ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h2)))
        ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv h2))
    exact le_congr (RatQ.eqv_refl _) hdiff
      (RatQ.add_le_add hc (RatQ.le_refl (RatQ.neg aInf)))
  have hmain : RatQ.le (RatQ.sub (aSeq k) aInf)
      (RatQ.mul (ecPowQ (crcRho n) k) (RatQ.sub (aSeq 0) aInf)) := by
    induction k with
    | zero =>
      exact RatQ.le_of_eqv (RatQ.eqv_symm (one_mul_eqv _))
    | succ m ih =>
      have h1 := hstep_gap m
      have h2 := RatQ.mul_le_mul_of_nonneg_left ih (crcRho_nonneg n)
      exact RatQ.le_trans h1 (le_congr (RatQ.eqv_refl _)
        (RatQ.eqv_symm (mul_assoc_eqv (crcRho n) (ecPowQ (crcRho n) m) (RatQ.sub (aSeq 0) aInf))) h2)
  have hspan : RatQ.le (RatQ.sub (aSeq 0) aInf) (RatQ.sub lamHi lamLo) :=
    RatQ.add_le_add hDom.2 (ecNegLeNeg hDom.1)
  have hpow_nn := ecPowQ_nonneg (crcRho_nonneg n) k
  exact ⟨(sub_nonneg_iff (aSeq k) aInf).mpr (hGeInf k),
         hmain,
         RatQ.le_trans hmain (RatQ.mul_le_mul_of_nonneg_left hspan hpow_nn)⟩

/-- Theorem 3.5 (Fixed-point <=> Admissibility): Under convex one-step contraction `R A <= rho A + C/(n+1)`,
    a valid controller `A` is pointwise admissible iff `R A = A`. -/
theorem thm35_fixed_point_iff_admissible (n : Nat) {D : Type}
    (valid : (D → RatQ) → Prop)
    (R : (D → RatQ) → (D → RatQ))
    (A : D → RatQ) (_hValidA : valid A)
    (hRValid : valid (R A))
    (hRLe : ∀ d, RatQ.le (R A d) (A d))
    (hLemB2 : ∀ C, valid C → (∀ d, RatQ.le (C d) (A d)) →
      ∀ d, RatQ.le (R A d) (crcInterp n (A d) (C d))) :
    (∀ C, valid C → (∀ d, RatQ.le (C d) (A d)) → ∀ d, RatQ.eqv (C d) (A d)) ↔
    (∀ d, RatQ.eqv (R A d) (A d)) := by
  constructor
  · intro hAdm
    exact hAdm (R A) hRValid hRLe
  · intro hFix C hValidC hCLe d
    have h1 := hLemB2 C hValidC hCLe d
    have h2 : RatQ.le (A d) (crcInterp n (A d) (C d)) :=
      le_congr (hFix d) (RatQ.eqv_refl _) h1
    -- `A d = (rho + 1/(n+1)) A d <= rho A d + (1/(n+1)) C d` => `(1/(n+1)) A d <= (1/(n+1)) C d` => `A d <= C d`
    have hA_split : RatQ.eqv (A d) (RatQ.add (RatQ.mul (crcRho n) (A d)) (RatQ.mul (crcInvNp1 n) (A d))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (one_mul_eqv (A d)))
        (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (crcRho_add_inv_eqv_one n)) (RatQ.eqv_refl (A d)))
          (add_mul_eqv (crcRho n) (crcInvNp1 n) (A d)))
    have h3 : RatQ.le (RatQ.mul (crcInvNp1 n) (A d)) (RatQ.mul (crcInvNp1 n) (C d)) :=
      (add_le_add_left_iff _ _ (RatQ.mul (crcRho n) (A d))).mp
        (le_congr hA_split (RatQ.eqv_refl _) h2)
    have hALeC : RatQ.le (A d) (C d) := le_of_mul_le_mul_of_pos_left h3 (crcInvNp1_pos n)
    exact RatQ.le_antisymm_eqv (hCLe d) hALeC

/-! ### 3. Two-Type Example (Table 1 & App. B.5), Exact Recurrence, W3 & W4 -/

theorem twoType_table1_exact_values :
    twoTypeValid twoTypeCrc ∧
    twoTypeValid twoTypeEnv ∧
    twoTypeValid twoTypeLimit ∧
    twoTypeValid twoTypeAltAdmissible ∧
    RatQ.eqv (twoTypeIter 1).aHH ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 1).aHL ⟨23, 60, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 1).aLL ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aHH ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aHL ⟨17, 45, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aLL ⟨31, 180, by decide⟩ := by
  unfold twoTypeValid
  exact ⟨by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact two-type limit `(1/2, 3/8, 1/8)` is pointwise admissible under Eq. (B.4). -/
theorem twoType_limit_admissible (C : TwoTypeCtrl) (hVal : twoTypeValid C)
    (hLe : RatQ.le C.aHH twoTypeLimit.aHH ∧ RatQ.le C.aHL twoTypeLimit.aHL ∧ RatQ.le C.aLL twoTypeLimit.aLL) :
    RatQ.eqv C.aHH twoTypeLimit.aHH ∧ RatQ.eqv C.aHL twoTypeLimit.aHL ∧ RatQ.eqv C.aLL twoTypeLimit.aLL := by
  rcases hVal with ⟨_, _, _, _, _, _, hHHH, hHHL, hHLL, _⟩
  -- `h = 1 - aHH >= 1/2` and `3 h <= 3/2` => `h <= 1/2` => `aHH >= 1/2`
  have hh_ge : RatQ.le ⟨1, 2, by decide⟩ (twoTypeH C) := by
    have h1 := RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hLe.1)
    exact le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one twoTypeLimit.aHH) ⟨1, 2, by decide⟩)
      (RatQ.eqv_refl _) h1
  have hh_le : RatQ.le (twoTypeH C) ⟨1, 2, by decide⟩ :=
    le_of_mul_le_mul_of_pos_left
      (le_congr (RatQ.eqv_refl _) (by decide : RatQ.eqv ⟨3, 2, by decide⟩ (RatQ.mul (RatQ.ofInt 3) ⟨1, 2, by decide⟩)) hHHH)
      (by decide : RatQ.lt RatQ.zero (RatQ.ofInt 3))
  have hh_eqv : RatQ.eqv (twoTypeH C) ⟨1, 2, by decide⟩ := RatQ.le_antisymm_eqv hh_le hh_ge
  have haHH_eqv : RatQ.eqv C.aHH twoTypeLimit.aHH := by
    have hge : RatQ.le twoTypeLimit.aHH C.aHH := by
      have hsub := RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hh_le)
      have hl : RatQ.eqv (RatQ.sub RatQ.one (twoTypeH C)) C.aHH := by
        unfold twoTypeH
        have hsum : RatQ.eqv (RatQ.add C.aHH (RatQ.sub RatQ.one C.aHH)) RatQ.one := by
          unfold RatQ.sub
          refine RatQ.eqv_trans (RatQ.add_comm_eqv C.aHH (RatQ.add RatQ.one (RatQ.neg C.aHH))) ?_
          refine RatQ.eqv_trans (add_assoc_eqv RatQ.one (RatQ.neg C.aHH) C.aHH) ?_
          refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
            (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg C.aHH) C.aHH) (add_neg_self_eqv C.aHH))) ?_
          exact add_zero_eqv RatQ.one
        exact RatQ.le_antisymm_eqv
          ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hsum)))
          ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hsum))
      exact le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one ⟨1, 2, by decide⟩) twoTypeLimit.aHH) hl hsub
    exact RatQ.le_antisymm_eqv hLe.1 hge
  -- Next `u = 1 - aHL >= 5/8` and `2u + h/2 <= 3/2` with `h = 1/2` => `2u <= 5/4` => `u <= 5/8`
  have hu_ge : RatQ.le ⟨5, 8, by decide⟩ (twoTypeU C) :=
    le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one twoTypeLimit.aHL) ⟨5, 8, by decide⟩)
      (RatQ.eqv_refl _) (RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hLe.2.1))
  have h2u_le : RatQ.le (RatQ.mul ecTwo (twoTypeU C)) ⟨5, 4, by decide⟩ := by
    have hsub := le_congr
      (add_eqv_congr (RatQ.eqv_refl _) (mul_eqv_congr (RatQ.eqv_refl ecHalf) hh_eqv))
      (RatQ.eqv_refl _) hHHL
    have hsub2 := (le_sub_iff_add_le _ _ _).mpr hsub
    exact le_congr (RatQ.eqv_refl _)
      (by decide : RatQ.eqv (RatQ.sub ⟨3, 2, by decide⟩ (RatQ.mul ecHalf ⟨1, 2, by decide⟩)) ⟨5, 4, by decide⟩)
      hsub2
  have hu_le : RatQ.le (twoTypeU C) ⟨5, 8, by decide⟩ :=
    le_of_mul_le_mul_of_pos_left
      (le_congr (RatQ.eqv_refl _) (by decide : RatQ.eqv ⟨5, 4, by decide⟩ (RatQ.mul ecTwo ⟨5, 8, by decide⟩)) h2u_le)
      (by decide : RatQ.lt RatQ.zero ecTwo)
  have hu_eqv : RatQ.eqv (twoTypeU C) ⟨5, 8, by decide⟩ := RatQ.le_antisymm_eqv hu_le hu_ge
  -- Finally `v = 1 - aLL >= 7/8` and `u + v <= 3/2` with `u = 5/8` => `v <= 7/8`
  have hv_ge : RatQ.le ⟨7, 8, by decide⟩ (twoTypeV C) :=
    le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one twoTypeLimit.aLL) ⟨7, 8, by decide⟩)
      (RatQ.eqv_refl _) (RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hLe.2.2))
  have hv_le : RatQ.le (twoTypeV C) ⟨7, 8, by decide⟩ := by
    have h1 := le_congr (add_eqv_congr hu_eqv (RatQ.eqv_refl _)) (RatQ.eqv_refl _) hHLL
    have h2 := le_congr (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _) h1
    exact le_congr (RatQ.eqv_refl _)
      (by decide : RatQ.eqv (RatQ.sub ⟨3, 2, by decide⟩ ⟨5, 8, by decide⟩) ⟨7, 8, by decide⟩)
      ((le_sub_iff_add_le _ _ _).mpr h2)
  have h1_sub_inv : ∀ x : RatQ, RatQ.eqv (RatQ.sub RatQ.one (RatQ.sub RatQ.one x)) x := by
    intro x
    have hsum : RatQ.eqv (RatQ.add x (RatQ.sub RatQ.one x)) RatQ.one := by
      unfold RatQ.sub
      refine RatQ.eqv_trans (RatQ.add_comm_eqv x (RatQ.add RatQ.one (RatQ.neg x))) ?_
      refine RatQ.eqv_trans (add_assoc_eqv RatQ.one (RatQ.neg x) x) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg x) x) (add_neg_self_eqv x))) ?_
      exact add_zero_eqv RatQ.one
    exact RatQ.le_antisymm_eqv
      ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hsum)))
      ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hsum))
  have haHL_eqv : RatQ.eqv C.aHL twoTypeLimit.aHL :=
    RatQ.le_antisymm_eqv hLe.2.1
      (le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one ⟨5, 8, by decide⟩) twoTypeLimit.aHL)
        (h1_sub_inv C.aHL) (RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hu_le)))
  have haLL_eqv : RatQ.eqv C.aLL twoTypeLimit.aLL :=
    RatQ.le_antisymm_eqv hLe.2.2
      (le_congr (by decide : RatQ.eqv (RatQ.sub RatQ.one ⟨7, 8, by decide⟩) twoTypeLimit.aLL)
        (h1_sub_inv C.aLL) (RatQ.add_le_add (RatQ.le_refl RatQ.one) (ecNegLeNeg hv_le)))
  exact ⟨haHH_eqv, haHL_eqv, haLL_eqv⟩

/-- Witness W3: Omitting `1/(n+1)` equal share breaches LOO budget `15/8 > 3/2`. -/
theorem w3_missing_share_breaches_loo :
    LooCrcValidSpec w3BaseLosses w3Alpha ∧
    RatQ.eqv (crcTotalLoss w3BaseLosses) ⟨3, 4, by decide⟩ ∧
    RatQ.eqv (crcUnusedBudget w3BaseLosses w3Alpha) ⟨3, 4, by decide⟩ ∧
    (∀ i : Fin 3, RatQ.le (RatQ.sub (w3NaiveLosses i) (w3BaseLosses i))
                          (crcUnusedBudget w3BaseLosses w3Alpha)) ∧
    RatQ.eqv (crcTotalLoss w3NaiveLosses) ⟨15, 8, by decide⟩ ∧
    ¬ LooCrcValidSpec w3NaiveLosses w3Alpha := by
  unfold LooCrcValidSpec
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro i
  cases i using Fin.cases with
  | zero => decide
  | succ j =>
    cases j using Fin.cases with
    | zero => decide
    | succ k =>
      cases k using Fin.cases with
      | zero => decide
      | succ l => exact False.elim (Nat.not_lt_zero _ l.isLt)

/-- Witness W4 (App. B.5): Pointwise minimum of incomparable admissible `(1/2, 3/8, 1/8)` and
    `(1/2, 2/5, 1/10)` violates `HLL` (`61/40 > 3/2`). -/
theorem w4_incomparable_admissible_min_breaks_HLL :
    twoTypeValid twoTypeLimit ∧
    twoTypeValid twoTypeAltAdmissible ∧
    RatQ.lt twoTypeLimit.aHL twoTypeAltAdmissible.aHL ∧
    RatQ.lt twoTypeAltAdmissible.aLL twoTypeLimit.aLL ∧
    RatQ.eqv (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin))
             ⟨61, 40, by decide⟩ ∧
    RatQ.lt ⟨3, 2, by decide⟩ (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin)) ∧
    ¬ twoTypeValid twoTypePointwiseMin := by
  refine ⟨by unfold twoTypeValid; decide, by unfold twoTypeValid; decide,
          by decide, by decide, by decide, by decide, ?_⟩
  intro hv
  have hHLL : RatQ.le (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin))
                      ⟨3, 2, by decide⟩ := hv.2.2.2.2.2.2.2.2.1
  exact not_le_of_lt (by decide : RatQ.lt ⟨3, 2, by decide⟩
    (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin))) hHLL

end EClosureCert.Proofs
