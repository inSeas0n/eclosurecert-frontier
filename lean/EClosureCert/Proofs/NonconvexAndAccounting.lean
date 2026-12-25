/-
  EClosureCert.Proofs.NonconvexAndAccounting — Pillar 3 Proofs (Prop. 3.7, App. B.5 W5,
  Secs. 4.1-4.3 Accounting Identity & W6)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.NonconvexAndAccounting

namespace EClosureCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec
open EClosureCert.Core

/-! ### 1. Proposition 3.7 — Count-Weighted Nonconvex Update & Appendix B.5 Grid Trap -/

/-- Proposition 3.7 (Eq. 3.13): Lowering a single multiset entry `A(D)` to `a` preserves
    LOO validity `T_A + (nu + 1)(lNew - lOld) <= (n + 1) alpha` iff `NonconvexCountUpdateSpec`
    (no convexity required). -/
theorem prop37_count_weighted_update_iff {n : Nat} (nu : Nat)
    (tOld lNew lOld alpha : RatQ) :
    RatQ.le (RatQ.add tOld (RatQ.mul (ecOfNat (nu + 1)) (RatQ.sub lNew lOld)))
            (RatQ.mul (ecOfNat (n + 1)) alpha) ↔
    NonconvexCountUpdateSpec nu lNew lOld
      (RatQ.sub (RatQ.mul (ecOfNat (n + 1)) alpha) tOld) := by
  unfold NonconvexCountUpdateSpec ecOfNat
  rw [le_sub_iff_add_le]
  constructor
  · intro h
    exact le_congr (RatQ.add_comm_eqv tOld _) (RatQ.eqv_refl _) h
  · intro h
    exact le_congr (RatQ.add_comm_eqv _ tOld) (RatQ.eqv_refl _) h

/-- Proposition 3.7 (Sweep invariance): Shrinking budget `delta' <= delta` never opens a
    previously infeasible candidate `a` at an already-visited multiset. -/
theorem prop37_sweep_budget_shrink_no_reopen (nu : Nat) (lNew lOld delta delta' : RatQ)
    (hShrink : RatQ.le delta' delta)
    (hFailBefore : ¬ NonconvexCountUpdateSpec nu lNew lOld delta) :
    ¬ NonconvexCountUpdateSpec nu lNew lOld delta' := by
  intro hPassAfter
  exact hFailBefore (RatQ.le_trans hPassAfter hShrink)

/-- Witness W5 (App. B.5): On grid `{1/10, 1/4, 2/5, 1/2, 1}`, `(1/2, 2/5, 1/4)` is a fixed
    point of `R_grid`, yet `Prop. 3.7` sweep reaches valid strictly dominating `(1/2, 2/5, 1/10)`
    in 1 pass (beating `R`'s continuous lower bound `1/5`). -/
theorem w5_discrete_grid_fixed_point_trap :
    let rGrid := twoTypeGridRStep twoTypeEnv
    let sweep := twoTypeGridProp37Sweep twoTypeEnv
    RatQ.eqv rGrid.aHH twoTypeEnv.aHH ∧
    RatQ.eqv rGrid.aHL twoTypeEnv.aHL ∧
    RatQ.eqv rGrid.aLL twoTypeEnv.aLL ∧
    RatQ.eqv sweep.aHH twoTypeAltAdmissible.aHH ∧
    RatQ.eqv sweep.aHL twoTypeAltAdmissible.aHL ∧
    RatQ.eqv sweep.aLL twoTypeAltAdmissible.aLL ∧
    twoTypeValid sweep ∧
    RatQ.lt sweep.aLL b5LowerLL ∧
    RatQ.lt sweep.aLL twoTypeEnv.aLL := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
         by unfold twoTypeValid; decide, by decide, by decide⟩

/-! ### 2. Sections 4.1-4.3 — e-BH Singleton Collapse & Exact Charge Accounting -/

/-- Section 4.1: All `2^K` subset constraints `sum_{j in T} c_j <= sum_{j in T} b_j`
    collapse to the `K` singleton inequalities `c_j <= b_j`. -/
theorem sec41_ebh_singleton_collapse {K : Nat} (c b : Fin K → RatQ) :
    (∀ ind : Fin K → RatQ,
      (∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) →
      RatQ.le (sumFinRatQ (fun i => RatQ.mul (ind i) (c i)))
              (sumFinRatQ (fun i => RatQ.mul (ind i) (b i)))) ↔
    (∀ i : Fin K, RatQ.le (c i) (b i)) := by
  constructor
  · intro hall j
    let ind : Fin K → RatQ := fun i => if i = j then RatQ.one else RatQ.zero
    have hbin : ∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one := by
      intro i
      unfold ind
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hsum_single : ∀ (f : Fin K → RatQ),
        RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (ind i) (f i))) (f j) := by
      intro f
      have hgen : ∀ (n : Nat) (g : Fin n → RatQ) (t : Nat) (ht : t < n),
          RatQ.eqv (sumFinRatQ (fun i : Fin n =>
            RatQ.mul (if i.val = t then RatQ.one else RatQ.zero) (g i))) (g ⟨t, ht⟩) := by
        intro n
        induction n with
        | zero => intro _ _ ht; exact False.elim (Nat.not_lt_zero _ ht)
        | succ m ih =>
          intro g t ht
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
          | inl hlt =>
            have hne : ¬ (m = t) := Nat.ne_of_gt hlt
            have hlast : RatQ.eqv (RatQ.mul (if m = t then RatQ.one else RatQ.zero) (g ⟨m, Nat.lt_succ_self m⟩))
                                  RatQ.zero := by
              rw [ecIteNeg hne]
              exact zero_mul_eqv _
            refine RatQ.eqv_trans (add_eqv_congr (ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t hlt) hlast) ?_
            exact add_zero_eqv _
          | inr heq =>
            have hpre : RatQ.eqv
                (sumFinRatQ (fun i : Fin m =>
                  RatQ.mul (if i.val = t then RatQ.one else RatQ.zero) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                RatQ.zero := by
              refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun i => ?_)) (sumFinRatQ_zero m)
              have hne : ¬ (i.val = t) := fun h => Nat.ne_of_lt i.isLt (h.trans heq)
              rw [ecIteNeg hne]
              exact zero_mul_eqv _
            have hlast : RatQ.eqv
                (RatQ.mul (if m = t then RatQ.one else RatQ.zero) (g ⟨m, Nat.lt_succ_self m⟩))
                (g ⟨t, ht⟩) := by
              rw [ecItePos heq.symm]
              have hfin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨t, ht⟩ := Fin.ext heq.symm
              rw [hfin]
              exact one_mul_eqv _
            exact RatQ.eqv_trans (add_eqv_congr hpre hlast) (zero_add_eqv _)
      have hcongr : RatQ.eqv
          (sumFinRatQ (fun i => RatQ.mul (ind i) (f i)))
          (sumFinRatQ (fun i => RatQ.mul (if i.val = j.val then RatQ.one else RatQ.zero) (f i))) := by
        refine sumFinRatQ_eqv_congr (fun i => ?_)
        unfold ind
        cases Decidable.em (i = j) with
        | inl heq =>
          rw [ecItePos heq, ecItePos (congrArg Fin.val heq)]
          exact RatQ.eqv_refl _
        | inr hne =>
          have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
          rw [ecIteNeg hne, ecIteNeg hne_val]
          exact RatQ.eqv_refl _
      exact RatQ.eqv_trans hcongr (hgen K f j.val j.isLt)
    exact le_congr (hsum_single c) (hsum_single b) (hall ind hbin)
  · intro hpt ind hbin
    refine sumFinRatQ_le_sum (fun i => ?_)
    cases hbin i with
    | inl hz =>
      rw [hz]
      exact le_congr (RatQ.eqv_symm (zero_mul_eqv _)) (RatQ.eqv_symm (zero_mul_eqv _))
        (RatQ.le_refl RatQ.zero)
    | inr ho =>
      rw [ho]
      exact RatQ.mul_le_mul_of_nonneg_left (hpt i) ((RatQ.zero_le_iff RatQ.one).mpr (by decide))

/-- Exact count of `j : Fin n` with `r < j.val ∧ j.val ≤ k` equals `min n (k + 1) - min n (r + 1)`. -/
private theorem sumFinRatQ_count_between_gen (n r k : Nat) (hrk : r ≤ k) :
    RatQ.eqv
      (sumFinRatQ (fun j : Fin n => if r < j.val ∧ j.val ≤ k then RatQ.one else RatQ.zero))
      (ecOfNat (Nat.min n (k + 1) - Nat.min n (r + 1))) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ m ih =>
    cases Decidable.em (r < m ∧ m ≤ k) with
    | inl hmem =>
      have hlast : RatQ.eqv (if r < m ∧ m ≤ k then RatQ.one else RatQ.zero) RatQ.one := by
        rw [ecItePos hmem]; exact RatQ.eqv_refl _
      have hnat : Nat.min (m + 1) (k + 1) - Nat.min (m + 1) (r + 1) =
                  (Nat.min m (k + 1) - Nat.min m (r + 1)) + 1 := by
        have h1 : m + 1 ≤ k + 1 := Nat.succ_le_succ hmem.2
        have h2 : m ≤ k + 1 := Nat.le_succ_of_le hmem.2
        have h3 : r + 1 ≤ m := hmem.1
        have h4 : r + 1 ≤ m + 1 := Nat.le_succ_of_le hmem.1
        rw [natMin_eq_left h1, natMin_eq_left h2, natMin_eq_right h3, natMin_eq_right h4]
        exact Nat.succ_sub h3
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv _ 1)) ?_
      rw [hnat]
      exact RatQ.eqv_refl _
    | inr hnot =>
      have hlast : RatQ.eqv (if r < m ∧ m ≤ k then RatQ.one else RatQ.zero) RatQ.zero := by
        rw [ecIteNeg hnot]; exact RatQ.eqv_refl _
      have hnat : Nat.min (m + 1) (k + 1) - Nat.min (m + 1) (r + 1) =
                  Nat.min m (k + 1) - Nat.min m (r + 1) := by
        cases Decidable.em (r < m) with
        | inl hrm =>
          have hgt : k < m := Nat.lt_of_not_ge (fun hmk => hnot ⟨hrm, hmk⟩)
          have h1 : k + 1 ≤ m := hgt
          have h2 : k + 1 ≤ m + 1 := Nat.le_succ_of_le h1
          have h3 : r + 1 ≤ m := hrm
          have h4 : r + 1 ≤ m + 1 := Nat.le_succ_of_le h3
          rw [natMin_eq_right h1, natMin_eq_right h2, natMin_eq_right h3, natMin_eq_right h4]
        | inr hnrm =>
          have hmr : m ≤ r := Nat.le_of_not_lt hnrm
          have h1 : m ≤ r + 1 := Nat.le_succ_of_le hmr
          have h2 : m + 1 ≤ r + 1 := Nat.succ_le_succ hmr
          have h3 : m ≤ k + 1 := Nat.le_trans h1 (Nat.succ_le_succ hrk)
          have h4 : m + 1 ≤ k + 1 := Nat.le_trans h2 (Nat.succ_le_succ hrk)
          rw [natMin_eq_left h1, natMin_eq_left h2, natMin_eq_left h3, natMin_eq_left h4,
              Nat.sub_self, Nat.sub_self]
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (add_zero_eqv _) ?_
      rw [hnat]
      exact RatQ.eqv_refl _

/-- Helper: `sum_{j : Fin K} (if r < j then if j <= k then c else 0 else 0) = (k - r) * c` for `r <= k < K`. -/
private theorem sumFinRatQ_gt_le_const (K r k : Nat) (hk : k < K) (hrk : r ≤ k) (c : RatQ) :
    RatQ.eqv
      (sumFinRatQ (fun j : Fin K => if r < j.val then (if j.val ≤ k then c else RatQ.zero) else RatQ.zero))
      (RatQ.mul (ecOfNat (k - r)) c) := by
  have h1 : RatQ.eqv
      (sumFinRatQ (fun j : Fin K => if r < j.val then (if j.val ≤ k then c else RatQ.zero) else RatQ.zero))
      (sumFinRatQ (fun j : Fin K =>
        RatQ.mul (if r < j.val ∧ j.val ≤ k then RatQ.one else RatQ.zero) c)) := by
    refine sumFinRatQ_eqv_congr (fun j => ?_)
    cases Decidable.em (r < j.val) with
    | inl hgt =>
      cases Decidable.em (j.val ≤ k) with
      | inl hle =>
        rw [ecItePos hgt, ecItePos hle, ecItePos ⟨hgt, hle⟩]
        exact RatQ.eqv_symm (one_mul_eqv c)
      | inr hnle =>
        rw [ecItePos hgt, ecIteNeg hnle, ecIteNeg (fun h => hnle h.2)]
        exact RatQ.eqv_symm (zero_mul_eqv c)
    | inr hngt =>
      rw [ecIteNeg hngt, ecIteNeg (fun h => hngt h.1)]
      exact RatQ.eqv_symm (zero_mul_eqv c)
  have h2 := RatQ.eqv_trans h1 (sumFinRatQ_mul_right _ c)
  have hcnt := sumFinRatQ_count_between_gen K r k hrk
  have hmin : Nat.min K (k + 1) - Nat.min K (r + 1) = k - r := by
    rw [natMin_eq_right hk, natMin_eq_right (Nat.le_trans (Nat.succ_le_succ hrk) hk)]
    exact Nat.succ_sub_succ k r
  rw [hmin] at hcnt
  exact RatQ.eqv_trans h2 (mul_eqv_congr hcnt (RatQ.eqv_refl c))

/-- Section 4.3 (Exact Charge Accounting Identity — arbitrary `K`, arbitrary `r`):
    `P(kappa >= r + 1) = (r + 1) * c_{[r+1]}(p) + sum_{j > r} c_{[j+1]}(p)`
    (discharging Tier-1 `ChargeAccountingSpec`). -/
theorem sec43_charge_accounting_identity {K : Nat} (pk : Fin K → RatQ) (r : Fin K) :
    ChargeAccountingSpec
      (boostTail pk r)
      (ecOfNat (r.val + 1))
      (boostCharge pk r)
      (sumFinRatQ (fun j : Fin K => if r.val < j.val then boostCharge pk j else RatQ.zero)) := by
  unfold ChargeAccountingSpec boostTail boostCharge
  let term : Fin K → RatQ := fun k =>
    RatQ.divPos (pk k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val))
  have hfirst : RatQ.eqv
      (RatQ.mul (ecOfNat (r.val + 1))
        (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then term k else RatQ.zero)))
      (sumFinRatQ (fun k : Fin K =>
        if r.val ≤ k.val then RatQ.mul (ecOfNat (r.val + 1)) (term k) else RatQ.zero)) := by
    refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left (ecOfNat (r.val + 1)) _)) ?_
    refine sumFinRatQ_eqv_congr (fun k => ?_)
    cases Decidable.em (r.val ≤ k.val) with
    | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_refl _
    | inr h => rw [ecIteNeg h, ecIteNeg h]; exact mul_zero_eqv _
  have hsecond_in : RatQ.eqv
      (sumFinRatQ (fun j : Fin K =>
        if r.val < j.val then sumFinRatQ (fun k : Fin K => if j.val ≤ k.val then term k else RatQ.zero)
        else RatQ.zero))
      (sumFinRatQ (fun j : Fin K =>
        sumFinRatQ (fun k : Fin K =>
          if r.val < j.val then (if j.val ≤ k.val then term k else RatQ.zero) else RatQ.zero))) := by
    refine sumFinRatQ_eqv_congr (fun j => ?_)
    cases Decidable.em (r.val < j.val) with
    | inl h =>
      rw [ecItePos h]
      refine sumFinRatQ_eqv_congr (fun k => ?_)
      rw [ecItePos h]; exact RatQ.eqv_refl _
    | inr h =>
      rw [ecIteNeg h]
      refine RatQ.eqv_symm (RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun k => ?_)) (sumFinRatQ_zero K))
      rw [ecIteNeg h]; exact RatQ.eqv_refl _
  have hsecond : RatQ.eqv
      (sumFinRatQ (fun j : Fin K =>
        if r.val < j.val then sumFinRatQ (fun k : Fin K => if j.val ≤ k.val then term k else RatQ.zero)
        else RatQ.zero))
      (sumFinRatQ (fun k : Fin K =>
        if r.val ≤ k.val then RatQ.mul (ecOfNat (k.val - r.val)) (term k) else RatQ.zero)) := by
    refine RatQ.eqv_trans hsecond_in (RatQ.eqv_trans (sumFinRatQ_swap _) (sumFinRatQ_eqv_congr (fun k => ?_)))
    cases Decidable.em (r.val ≤ k.val) with
    | inl hle =>
      rw [ecItePos hle]
      exact sumFinRatQ_gt_le_const K r.val k.val k.isLt hle (term k)
    | inr hnle =>
      rw [ecIteNeg hnle]
      refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun j => ?_)) (sumFinRatQ_zero K)
      cases Decidable.em (r.val < j.val) with
      | inl hgt =>
        have hjk : ¬ (j.val ≤ k.val) := fun h => hnle (Nat.le_trans (Nat.le_of_lt hgt) h)
        rw [ecItePos hgt, ecIteNeg hjk]; exact RatQ.eqv_refl _
      | inr hngt =>
        rw [ecIteNeg hngt]; exact RatQ.eqv_refl _
  have hrhs_comb : RatQ.eqv
      (RatQ.add
        (RatQ.mul (ecOfNat (r.val + 1))
          (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then term k else RatQ.zero)))
        (sumFinRatQ (fun j : Fin K =>
          if r.val < j.val then sumFinRatQ (fun k : Fin K => if j.val ≤ k.val then term k else RatQ.zero)
          else RatQ.zero)))
      (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then pk k else RatQ.zero)) := by
    refine RatQ.eqv_trans (add_eqv_congr hfirst hsecond) ?_
    refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_add _ _)) ?_
    refine sumFinRatQ_eqv_congr (fun k => ?_)
    cases Decidable.em (r.val ≤ k.val) with
    | inl hle =>
      rw [ecItePos hle, ecItePos hle, ecItePos hle]
      have hsum_nat : (r.val + 1) + (k.val - r.val) = k.val + 1 := by
        rw [Nat.add_comm r.val 1, Nat.add_assoc, Nat.add_sub_of_le hle, Nat.add_comm]
      refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv _ _ (term k))) ?_
      refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv (r.val + 1) (k.val - r.val))) (RatQ.eqv_refl _)) ?_
      rw [hsum_nat]
      exact mul_divPos_cancel (pk k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val))
    | inr hnle =>
      rw [ecIteNeg hnle, ecIteNeg hnle, ecIteNeg hnle]
      exact add_zero_eqv RatQ.zero
  exact RatQ.eqv_symm hrhs_comb

/-- Helper: `sum_{r : Fin n} (if r <= k then 1 else 0) = min n (k + 1)`. -/
private theorem sumFinRatQ_le_count (n k : Nat) :
    RatQ.eqv
      (sumFinRatQ (fun r : Fin n => if r.val ≤ k then RatQ.one else RatQ.zero))
      (ecOfNat (Nat.min n (k + 1))) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ m ih =>
    cases Decidable.em (m ≤ k) with
    | inl h =>
      have hlast : RatQ.eqv (if m ≤ k then RatQ.one else RatQ.zero) RatQ.one := by
        rw [ecItePos h]; exact RatQ.eqv_refl _
      have hnat : Nat.min (m + 1) (k + 1) = Nat.min m (k + 1) + 1 := by
        rw [natMin_eq_left (Nat.succ_le_succ h), natMin_eq_left (Nat.le_succ_of_le h)]
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv _ 1)) ?_
      rw [hnat]; exact RatQ.eqv_refl _
    | inr h =>
      have hlast : RatQ.eqv (if m ≤ k then RatQ.one else RatQ.zero) RatQ.zero := by
        rw [ecIteNeg h]; exact RatQ.eqv_refl _
      have hnat : Nat.min (m + 1) (k + 1) = Nat.min m (k + 1) := by
        have hkm : k + 1 ≤ m := Nat.lt_of_not_ge h
        rw [natMin_eq_right (Nat.le_succ_of_le hkm), natMin_eq_right hkm]
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (add_zero_eqv _) ?_
      rw [hnat]; exact RatQ.eqv_refl _

/-- Helper: `sum_{r : Fin n} (if r <= k then 2*r + 1 else 0) = (min n (k + 1))^2`. -/
private theorem sumFinRatQ_odd_sum (n k : Nat) :
    RatQ.eqv
      (sumFinRatQ (fun r : Fin n => if r.val ≤ k then ecOfNat (2 * r.val + 1) else RatQ.zero))
      (ecOfNat (Nat.min n (k + 1) * Nat.min n (k + 1))) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ m ih =>
    cases Decidable.em (m ≤ k) with
    | inl h =>
      have hlast : RatQ.eqv (if m ≤ k then ecOfNat (2 * m + 1) else RatQ.zero) (ecOfNat (2 * m + 1)) := by
        rw [ecItePos h]; exact RatQ.eqv_refl _
      have hm : Nat.min m (k + 1) = m := natMin_eq_left (Nat.le_succ_of_le h)
      have hmp : Nat.min (m + 1) (k + 1) = m + 1 := natMin_eq_left (Nat.succ_le_succ h)
      have hsq : m * m + (2 * m + 1) = (m + 1) * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul,
            Nat.add_assoc m m 1, ← Nat.add_assoc (m * m) m (m + 1)]
      rw [hm] at ih
      rw [hmp]
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv (m * m) (2 * m + 1))) ?_
      rw [hsq]; exact RatQ.eqv_refl _
    | inr h =>
      have hlast : RatQ.eqv (if m ≤ k then ecOfNat (2 * m + 1) else RatQ.zero) RatQ.zero := by
        rw [ecIteNeg h]; exact RatQ.eqv_refl _
      have hnat : Nat.min (m + 1) (k + 1) = Nat.min m (k + 1) := by
        have hkm : k + 1 ≤ m := Nat.lt_of_not_ge h
        rw [natMin_eq_right (Nat.le_succ_of_le hkm), natMin_eq_right hkm]
      refine RatQ.eqv_trans (add_eqv_congr ih hlast) ?_
      refine RatQ.eqv_trans (add_zero_eqv _) ?_
      rw [hnat]; exact RatQ.eqv_refl _

/-- Section 4.3 & 4.4: `E[kappa] = sum_r P(kappa >= r+1) = sum_r (2r + 1) c_{[r+1]}(p)`
    and `= S_1 + 2 * sum_{s >= 2} S_s` for arbitrary `K : Nat`. -/
theorem sec43_expected_rejections_identities {K : Nat} (pk : Fin K → RatQ) :
    RatQ.eqv (boostExpRej pk) (sumFinRatQ (boostTail pk)) ∧
    RatQ.eqv (boostExpRej pk)
      (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1)) (boostCharge pk r))) ∧
    RatQ.eqv (boostExpRej pk)
      (sumFinRatQ (fun s : Fin K =>
        RatQ.mul (if s.val = 0 then RatQ.one else ecTwo) (boostCumCharge pk s))) := by
  have htail : RatQ.eqv (sumFinRatQ (boostTail pk)) (boostExpRej pk) := by
    unfold boostTail boostExpRej
    refine RatQ.eqv_trans (sumFinRatQ_swap _) (sumFinRatQ_eqv_congr (fun k => ?_))
    have hmul : RatQ.eqv
        (sumFinRatQ (fun r : Fin K => if r.val ≤ k.val then pk k else RatQ.zero))
        (sumFinRatQ (fun r : Fin K => RatQ.mul (if r.val ≤ k.val then RatQ.one else RatQ.zero) (pk k))) := by
      refine sumFinRatQ_eqv_congr (fun r => ?_)
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_symm (one_mul_eqv _)
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_symm (zero_mul_eqv _)
    have hcnt := sumFinRatQ_le_count K k.val
    have hmin : Nat.min K (k.val + 1) = k.val + 1 := natMin_eq_right k.isLt
    rw [hmin] at hcnt
    exact RatQ.eqv_trans hmul (RatQ.eqv_trans (sumFinRatQ_mul_right _ (pk k))
      (mul_eqv_congr hcnt (RatQ.eqv_refl _)))
  have hodd : RatQ.eqv
      (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1)) (boostCharge pk r)))
      (boostExpRej pk) := by
    unfold boostCharge boostExpRej
    let term : Fin K → RatQ := fun k =>
      RatQ.divPos (pk k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val))
    have hin : RatQ.eqv
        (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1))
          (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then term k else RatQ.zero))))
        (sumFinRatQ (fun r : Fin K => sumFinRatQ (fun k : Fin K =>
          RatQ.mul (if r.val ≤ k.val then ecOfNat (2 * r.val + 1) else RatQ.zero) (term k)))) := by
      refine sumFinRatQ_eqv_congr (fun r => ?_)
      refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left _ _)) (sumFinRatQ_eqv_congr (fun k => ?_))
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_refl _
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_trans (mul_zero_eqv _) (RatQ.eqv_symm (zero_mul_eqv _))
    refine RatQ.eqv_trans hin (RatQ.eqv_trans (sumFinRatQ_swap _) (sumFinRatQ_eqv_congr (fun k => ?_)))
    have h1 := sumFinRatQ_mul_right (fun r : Fin K => if r.val ≤ k.val then ecOfNat (2 * r.val + 1) else RatQ.zero) (term k)
    have hsq := sumFinRatQ_odd_sum K k.val
    have hmin : Nat.min K (k.val + 1) = k.val + 1 := natMin_eq_right k.isLt
    rw [hmin] at hsq
    refine RatQ.eqv_trans h1 (RatQ.eqv_trans (mul_eqv_congr hsq (RatQ.eqv_refl _)) ?_)
    refine RatQ.eqv_trans (mul_eqv_congr (ecOfNat_mul_eqv (k.val + 1) (k.val + 1)) (RatQ.eqv_refl _)) ?_
    refine RatQ.eqv_trans (mul_assoc_eqv (ecOfNat (k.val + 1)) (ecOfNat (k.val + 1)) (term k)) ?_
    exact mul_eqv_congr (RatQ.eqv_refl _)
      (mul_divPos_cancel (pk k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val)))
  have hcum : RatQ.eqv
      (sumFinRatQ (fun s : Fin K =>
        RatQ.mul (if s.val = 0 then RatQ.one else ecTwo) (boostCumCharge pk s)))
      (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1)) (boostCharge pk r))) := by
    unfold boostCumCharge
    have hin : RatQ.eqv
        (sumFinRatQ (fun s : Fin K => RatQ.mul (if s.val = 0 then RatQ.one else ecTwo)
          (sumFinRatQ (fun r : Fin K => if s.val ≤ r.val then boostCharge pk r else RatQ.zero))))
        (sumFinRatQ (fun s : Fin K => sumFinRatQ (fun r : Fin K =>
          RatQ.mul (if s.val ≤ r.val then (if s.val = 0 then RatQ.one else ecTwo) else RatQ.zero)
                   (boostCharge pk r)))) := by
      refine sumFinRatQ_eqv_congr (fun s => ?_)
      refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left _ _)) (sumFinRatQ_eqv_congr (fun r => ?_))
      cases Decidable.em (s.val ≤ r.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_refl _
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_trans (mul_zero_eqv _) (RatQ.eqv_symm (zero_mul_eqv _))
    refine RatQ.eqv_trans hin (RatQ.eqv_trans (sumFinRatQ_swap _) (sumFinRatQ_eqv_congr (fun r => ?_)))
    refine RatQ.eqv_trans (sumFinRatQ_mul_right _ (boostCharge pk r)) (mul_eqv_congr ?_ (RatQ.eqv_refl _))
    have hw : ∀ (n k : Nat), k < n →
        RatQ.eqv
          (sumFinRatQ (fun s : Fin n => if s.val ≤ k then (if s.val = 0 then RatQ.one else ecTwo) else RatQ.zero))
          (ecOfNat (2 * k + 1)) := by
      intro n
      induction n with
      | zero => intro _ hk; exact False.elim (Nat.not_lt_zero _ hk)
      | succ m ih =>
        intro k hk
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | inl hlt =>
          have hnot : ¬ (m ≤ k) := Nat.not_le_of_gt hlt
          have hlast : RatQ.eqv (if m ≤ k then (if m = 0 then RatQ.one else ecTwo) else RatQ.zero) RatQ.zero := by
            rw [ecIteNeg hnot]; exact RatQ.eqv_refl _
          refine RatQ.eqv_trans (add_eqv_congr (ih k hlt) hlast) ?_
          exact add_zero_eqv _
        | inr heq =>
          cases m with
          | zero =>
            have hk0 : k = 0 := heq
            rw [hk0]
            exact zero_add_eqv RatQ.one
          | succ m' =>
            have hkm : k = m' + 1 := heq
            have hpre_congr : RatQ.eqv
                (sumFinRatQ (fun s : Fin (m' + 1) =>
                  if s.val ≤ k then (if s.val = 0 then RatQ.one else ecTwo) else RatQ.zero))
                (sumFinRatQ (fun s : Fin (m' + 1) =>
                  if s.val ≤ m' then (if s.val = 0 then RatQ.one else ecTwo) else RatQ.zero)) := by
              refine sumFinRatQ_eqv_congr (fun s => ?_)
              have h1 : s.val ≤ m' := Nat.le_of_lt_succ s.isLt
              have h2 : s.val ≤ k := hkm.symm ▸ Nat.le_succ_of_le h1
              rw [ecItePos h2, ecItePos h1]
              exact RatQ.eqv_refl _
            have hpre := RatQ.eqv_trans hpre_congr (ih m' (Nat.lt_succ_self m'))
            have hlast : RatQ.eqv
                (if m' + 1 ≤ k then (if m' + 1 = 0 then RatQ.one else ecTwo) else RatQ.zero) ecTwo := by
              rw [ecItePos (Nat.le_of_eq hkm.symm), ecIteNeg (Nat.succ_ne_zero m')]
              exact RatQ.eqv_refl _
            refine RatQ.eqv_trans (add_eqv_congr hpre hlast) ?_
            have h2nat : RatQ.eqv ecTwo (ecOfNat 2) := RatQ.eqv_refl _
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) h2nat) ?_
            refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv (2 * m' + 1) 2)) ?_
            have hmath : 2 * m' + 1 + 2 = 2 * k + 1 := by
              rw [hkm, Nat.mul_add, Nat.mul_one, Nat.add_assoc (2 * m') 1 2,
                  Nat.add_comm 1 2, ← Nat.add_assoc]
            rw [hmath]; exact RatQ.eqv_refl _
    exact hw K r.val r.isLt
  exact ⟨RatQ.eqv_symm htail, RatQ.eqv_symm hodd, RatQ.eqv_symm (RatQ.eqv_trans hcum hodd)⟩

/-- Witness W6: On `e = (4, 3, 2), alpha = 1/10, K = 3`, `U-eBH` leaves strict unused slack
    (`q_U_1 = 1/5 < q*_1 = 3/10`). -/
theorem w6_uebh_unused_slack :
    RatQ.eqv (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ⟨3, 10, by decide⟩ ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) := by
  exact ⟨by decide, by decide, by decide⟩

end EClosureCert.Proofs
