/-
  EClosureCert.Proofs.RandomizedEbh — Pillar 4 Proofs (Prop. 4.1, Lem. C.1,
  Lemmas C.4-C.6, Prop. 4.2 Validity/Dominance/LP-Duality, W7, W8 & Rem. 4.4 Random-T Trap)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.GeneralizedEClosure
import EClosureCert.Spec.RandomizedEbh
import EClosureCert.Proofs.NonconvexAndAccounting

namespace EClosureCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec
open EClosureCert.Core

/-! ### 1. Exact Helpers for Suffix Sums, Telescoping & RU-eBH (Lem. C.1 & Prop. 4.1) -/

/-- Split a suffix sum at its head: `suffixSumE e s = e s + suffixSumE e (s + 1)` for `s < K`. -/
theorem suffixSumE_step {K : Nat} (e : Fin K → RatQ) (s : Fin K) :
    RatQ.eqv (suffixSumE e s.val) (RatQ.add (e s) (suffixSumE e (s.val + 1))) := by
  unfold suffixSumE
  have hsingle : ∀ (n : Nat) (f : Fin n → RatQ) (t : Nat) (ht : t < n),
      RatQ.eqv
        (sumFinRatQ (fun j : Fin n => if t ≤ j.val then f j else RatQ.zero))
        (RatQ.add (f ⟨t, ht⟩) (sumFinRatQ (fun j : Fin n => if t + 1 ≤ j.val then f j else RatQ.zero))) := by
    intro n
    induction n with
    | zero => intro _ _ ht; exact False.elim (Nat.not_lt_zero _ ht)
    | succ m ih =>
      intro f t ht
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
      | inl hlt =>
        have h1 : t ≤ m := Nat.le_of_lt hlt
        have h2 : t + 1 ≤ m := hlt
        have hstep := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) t hlt
        have hlast1 : RatQ.eqv (if t ≤ m then f ⟨m, Nat.lt_succ_self m⟩ else RatQ.zero) (f ⟨m, Nat.lt_succ_self m⟩) := by
          rw [ecItePos h1]; exact RatQ.eqv_refl _
        have hlast2 : RatQ.eqv (f ⟨m, Nat.lt_succ_self m⟩) (if t + 1 ≤ m then f ⟨m, Nat.lt_succ_self m⟩ else RatQ.zero) := by
          rw [ecItePos h2]; exact RatQ.eqv_refl _
        refine RatQ.eqv_trans (add_eqv_congr hstep hlast1) ?_
        refine RatQ.eqv_trans (add_assoc_eqv _ _ _) ?_
        exact add_eqv_congr (RatQ.eqv_refl _) (add_eqv_congr (RatQ.eqv_refl _) hlast2)
      | inr heq =>
        have hpre1 : RatQ.eqv
            (sumFinRatQ (fun j : Fin m => if t ≤ j.val then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else RatQ.zero))
            RatQ.zero := by
          refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun j => ?_)) (sumFinRatQ_zero m)
          rw [ecIteNeg (Nat.not_le_of_gt (heq ▸ j.isLt))]; exact RatQ.eqv_refl _
        have hpre2 : RatQ.eqv
            (sumFinRatQ (fun j : Fin m => if t + 1 ≤ j.val then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else RatQ.zero))
            RatQ.zero := by
          refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun j => ?_)) (sumFinRatQ_zero m)
          rw [ecIteNeg (Nat.not_le_of_gt (Nat.lt_succ_of_lt (heq ▸ j.isLt)))]; exact RatQ.eqv_refl _
        have hlast1 : RatQ.eqv (if t ≤ m then f ⟨m, Nat.lt_succ_self m⟩ else RatQ.zero) (f ⟨t, ht⟩) := by
          rw [ecItePos (Nat.le_of_eq heq)]
          have hf : f ⟨m, Nat.lt_succ_self m⟩ = f ⟨t, ht⟩ := congrArg f (Fin.ext heq.symm)
          rw [hf]; exact RatQ.eqv_refl _
        have hlast2 : RatQ.eqv (if t + 1 ≤ m then f ⟨m, Nat.lt_succ_self m⟩ else RatQ.zero) RatQ.zero := by
          rw [ecIteNeg (Nat.not_le_of_gt (heq ▸ Nat.lt_succ_self t))]; exact RatQ.eqv_refl _
        refine RatQ.eqv_trans (add_eqv_congr hpre1 hlast1) ?_
        refine RatQ.eqv_trans (zero_add_eqv _) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_zero_eqv _)) ?_
        exact add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.eqv_trans (add_eqv_congr hpre2 hlast2) (add_zero_eqv _)))
  exact hsingle K e s.val s.isLt

theorem suffixSumE_end {K : Nat} (e : Fin K → RatQ) :
    RatQ.eqv (suffixSumE e K) RatQ.zero := by
  unfold suffixSumE
  refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun j => ?_)) (sumFinRatQ_zero K)
  rw [ecIteNeg (Nat.not_le_of_gt j.isLt)]
  exact RatQ.eqv_refl _

/-- Telescoping sum for any `f : Nat → RatQ` with `f K = 0`:
    `sum_{k >= r} (f k - f (k + 1)) = f r` for `r < K`. -/
theorem sumFinRatQ_telescope (K : Nat) (f : Nat → RatQ) (hEnd : RatQ.eqv (f K) RatQ.zero) :
    ∀ (r : Nat), r ≤ K →
      RatQ.eqv
        (sumFinRatQ (fun k : Fin K => if r ≤ k.val then RatQ.sub (f k.val) (f (k.val + 1)) else RatQ.zero))
        (f r) := by
  induction K with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.le_zero.mp hr
    rw [hr0]
    exact RatQ.eqv_symm hEnd
  | succ m ih =>
    intro r hr
    cases Nat.lt_or_eq_of_le hr with
    | inl hlt =>
      -- Shift `f` to `g i = f i - f (m+1)`? Even simpler: sum over `0..m-1` + term `m`!
      -- Let `g i := if i = m then 0 else ...` No: direct telescoping on `f`:
      -- `sum_{k < m, r <= k} (f k - f (k+1)) + (f m - f (m+1)) = (f r - f m) + (f m - 0) = f r`!
      -- Let's prove `sum_{k : Fin n, r <= k} (f k - f (k+1)) = f r - f n` for ALL `n`, `r <= n`!
      have hgen : ∀ (n : Nat) (r0 : Nat), r0 ≤ n →
          RatQ.eqv
            (sumFinRatQ (fun k : Fin n => if r0 ≤ k.val then RatQ.sub (f k.val) (f (k.val + 1)) else RatQ.zero))
            (RatQ.sub (f r0) (f n)) := by
        intro n
        induction n with
        | zero =>
          intro r0 hr0
          have h0 : r0 = 0 := Nat.le_zero.mp hr0
          rw [h0]
          exact RatQ.eqv_symm (sub_self_eqv (f 0))
        | succ t iht =>
          intro r0 hr0
          cases Nat.lt_or_eq_of_le hr0 with
          | inl hlt0 =>
            have hle_t : r0 ≤ t := Nat.le_of_lt_succ hlt0
            have hpre := iht r0 hle_t
            have hlast : RatQ.eqv (if r0 ≤ t then RatQ.sub (f t) (f (t + 1)) else RatQ.zero)
                                  (RatQ.sub (f t) (f (t + 1))) := by
              rw [ecItePos hle_t]; exact RatQ.eqv_refl _
            refine RatQ.eqv_trans (add_eqv_congr hpre hlast) ?_
            -- `(f r0 - f t) + (f t - f (t+1)) = f r0 - f (t+1)`
            unfold RatQ.sub
            refine RatQ.eqv_trans (add_assoc_eqv (f r0) (RatQ.neg (f t)) (RatQ.add (f t) (RatQ.neg (f (t + 1))))) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
              (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (f t)) (f t) (RatQ.neg (f (t + 1)))))
                (RatQ.eqv_trans (add_eqv_congr
                  (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (f t)) (f t)) (add_neg_self_eqv (f t))) (RatQ.eqv_refl _))
                  (zero_add_eqv _)))) ?_
            exact RatQ.eqv_refl _
          | inr heq0 =>
            have hpre : RatQ.eqv
                (sumFinRatQ (fun k : Fin t => if r0 ≤ k.val then RatQ.sub (f k.val) (f (k.val + 1)) else RatQ.zero))
                RatQ.zero := by
              refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun k => ?_)) (sumFinRatQ_zero t)
              rw [ecIteNeg (Nat.not_le_of_gt (heq0 ▸ Nat.lt_succ_of_lt k.isLt))]; exact RatQ.eqv_refl _
            have hlast : RatQ.eqv (if r0 ≤ t then RatQ.sub (f t) (f (t + 1)) else RatQ.zero) RatQ.zero := by
              rw [ecIteNeg (Nat.not_le_of_gt (heq0 ▸ Nat.lt_succ_self t))]; exact RatQ.eqv_refl _
            refine RatQ.eqv_trans (add_eqv_congr hpre hlast) ?_
            refine RatQ.eqv_trans (add_zero_eqv RatQ.zero) ?_
            rw [heq0]
            exact RatQ.eqv_symm (sub_self_eqv (f (t + 1)))
      refine RatQ.eqv_trans (hgen (m + 1) r hr) ?_
      refine RatQ.eqv_trans (sub_eqv_congr (RatQ.eqv_refl _) hEnd) ?_
      unfold RatQ.sub
      exact add_zero_eqv (f r)
    | inr heq =>
      have hpre : RatQ.eqv
          (sumFinRatQ (fun k : Fin (m + 1) => if r ≤ k.val then RatQ.sub (f k.val) (f (k.val + 1)) else RatQ.zero))
          RatQ.zero := by
        refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun k => ?_)) (sumFinRatQ_zero (m + 1))
        rw [ecIteNeg (Nat.not_le_of_gt (heq ▸ k.isLt))]; exact RatQ.eqv_refl _
      have heq' : r = m + 1 := heq
      rw [heq'] at hpre ⊢
      exact RatQ.eqv_trans hpre (RatQ.eqv_symm hEnd)

/-- Exact difference of adjacent uncapped RU-eBH terms:
    `a_k - a_{k+1} = (alpha / K) * (k + 1) * (e_k - e_{k+1})` (with `a_K = 0, e_K = 0`). -/
theorem ruebhUncapped_diff {K : Nat} (hK : 0 < K) (alpha : RatQ) (e : Fin K → RatQ)
    (k : Fin K) :
    let scale := RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)
    let aNext := if h : k.val + 1 < K then ruebhUncapped hK alpha e ⟨k.val + 1, h⟩ else RatQ.zero
    let eNext := if h : k.val + 1 < K then e ⟨k.val + 1, h⟩ else RatQ.zero
    RatQ.eqv (RatQ.sub (ruebhUncapped hK alpha e k) aNext)
             (RatQ.mul scale (RatQ.mul (ecOfNat (k.val + 1)) (RatQ.sub (e k) eNext))) := by
  intro scale aNext eNext
  unfold ruebhUncapped
  cases h : Decidable.em (k.val + 1 < K) with
  | inl hlt =>
    have haNext : aNext = RatQ.mul scale (RatQ.add (RatQ.mul (ecOfNat (k.val + 2)) (e ⟨k.val + 1, hlt⟩))
                                                   (suffixSumE e (k.val + 2))) := by
      unfold aNext ruebhUncapped
      split
      · rfl
      · next hnot => exact False.elim (hnot hlt)
    have heNext : eNext = e ⟨k.val + 1, hlt⟩ := by
      unfold eNext
      split
      · rfl
      · next hnot => exact False.elim (hnot hlt)
    rw [haNext, heNext]
    refine RatQ.eqv_trans (RatQ.eqv_symm (mul_sub_eqv scale _ _)) ?_
    refine mul_eqv_congr (RatQ.eqv_refl scale) ?_
    -- `(k+1)*e_k + suffixSumE (k+1) - ((k+2)*e_{k+1} + suffixSumE (k+2)) = (k+1)*(e_k - e_{k+1})`
    have hstep := suffixSumE_step e ⟨k.val + 1, hlt⟩
    let ek := e k
    let ek1 := e ⟨k.val + 1, hlt⟩
    let suf := suffixSumE e (k.val + 2)
    have hgoal_add : RatQ.eqv
        (RatQ.add (RatQ.mul (ecOfNat (k.val + 1)) (RatQ.sub ek ek1))
                  (RatQ.add (RatQ.mul (ecOfNat (k.val + 2)) ek1) suf))
        (RatQ.add (RatQ.mul (ecOfNat (k.val + 1)) ek) (RatQ.add ek1 suf)) := by
      have hk2 : RatQ.eqv (RatQ.mul (ecOfNat (k.val + 2)) ek1)
                          (RatQ.add (RatQ.mul (ecOfNat (k.val + 1)) ek1) ek1) := by
        refine RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv (k.val + 1) 1) (RatQ.eqv_refl ek1)) ?_
        refine RatQ.eqv_trans (add_mul_eqv (ecOfNat (k.val + 1)) RatQ.one ek1) ?_
        exact add_eqv_congr (RatQ.eqv_refl _) (one_mul_eqv ek1)
      let x := RatQ.mul (ecOfNat (k.val + 1)) ek
      let y := RatQ.mul (ecOfNat (k.val + 1)) ek1
      refine RatQ.eqv_trans (add_eqv_congr (mul_sub_eqv (ecOfNat (k.val + 1)) ek ek1)
        (add_eqv_congr hk2 (RatQ.eqv_refl suf))) ?_
      unfold RatQ.sub
      refine RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) (RatQ.add (RatQ.add y ek1) suf)) ?_
      refine add_eqv_congr (RatQ.eqv_refl x) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (add_assoc_eqv y ek1 suf)) ?_
      refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg y) y (RatQ.add ek1 suf))) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg y) y) (add_neg_self_eqv y)) (RatQ.eqv_refl _)) ?_
      exact zero_add_eqv _
    have hgoal_lhs : RatQ.eqv
        (RatQ.add (RatQ.mul (ecOfNat (k.val + 1)) ek) (suffixSumE e (k.val + 1)))
        (RatQ.add (RatQ.mul (ecOfNat (k.val + 1)) ek) (RatQ.add ek1 suf)) :=
      add_eqv_congr (RatQ.eqv_refl _) hstep
    have hcomb := RatQ.eqv_trans hgoal_add (RatQ.eqv_symm hgoal_lhs)
    exact RatQ.le_antisymm_eqv
      ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hcomb)))
      ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hcomb))
  | inr hnlt =>
    have hk_last : k.val + 1 = K := Nat.le_antisymm k.isLt (Nat.le_of_not_lt hnlt)
    have haNext : aNext = RatQ.zero := by
      unfold aNext
      split
      · next hlt => exact False.elim (hnlt hlt)
      · rfl
    have heNext : eNext = RatQ.zero := by
      unfold eNext
      split
      · next hlt => exact False.elim (hnlt hlt)
      · rfl
    rw [haNext, heNext]
    have hsuf0 : RatQ.eqv (suffixSumE e (k.val + 1)) RatQ.zero := by
      rw [hk_last]; exact suffixSumE_end e
    refine RatQ.eqv_trans (add_zero_eqv _) ?_
    refine mul_eqv_congr (RatQ.eqv_refl scale) ?_
    refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hsuf0) ?_
    refine RatQ.eqv_trans (add_zero_eqv _) ?_
    exact mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (add_zero_eqv (e k)))

/-- `min(1, x) - min(1, y) <= x - y` whenever `y <= x`. -/
theorem ecMin_one_sub_le {x y : RatQ} (h : RatQ.le y x) :
    RatQ.le (RatQ.sub (ecMin RatQ.one x) (ecMin RatQ.one y)) (RatQ.sub x y) := by
  unfold ecMin
  cases h1 : RatQ.bleRat RatQ.one x with
  | true =>
    have h1x : RatQ.le RatQ.one x := (bleRat_true_iff RatQ.one x).mp h1
    cases h2 : RatQ.bleRat RatQ.one y with
    | true =>
      exact le_congr (RatQ.eqv_symm (sub_self_eqv RatQ.one)) (RatQ.eqv_refl _)
        ((sub_nonneg_iff x y).mpr h)
    | false =>
      exact RatQ.add_le_add h1x (RatQ.le_refl (RatQ.neg y))
  | false =>
    have hx1 : RatQ.lt x RatQ.one := (bleRat_false_iff RatQ.one x).mp h1
    have hy1 : RatQ.lt y RatQ.one := RatQ.lt_of_le_of_lt h hx1
    have h2 : RatQ.bleRat RatQ.one y = false := (bleRat_false_iff RatQ.one y).mpr hy1
    rw [h2]
    exact RatQ.le_refl _

/-- Lemma C.1 & Proposition 4.1(i): For arbitrary `K > 0`, ordered nonnegative `e`, and `alpha > 0`,
    `ruebhPk` is nonnegative, sums to `<= 1`, has exact tails `ruebhTail`, and satisfies menu (4.4). -/
theorem lemC1_prop41_ruebh_valid_and_tails {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e) :
    (∀ k : Fin K, RatQ.le RatQ.zero (ruebhPk hK alpha e k)) ∧
    RatQ.le (sumFinRatQ (ruebhPk hK alpha e)) RatQ.one ∧
    (∀ r : Fin K, RatQ.eqv (boostTail (ruebhPk hK alpha e) r) (ruebhTail hK alpha e r)) ∧
    InEbhMenu hK alpha e (ruebhPk hK alpha e) := by
  let scale := RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)
  have hScaleNN : RatQ.le RatQ.zero scale :=
    divPos_nonneg (ecLeOfLt hAlpha) (ecOfNat_pos K hK)
  let qExt : Nat → RatQ := fun i =>
    if h : i < K then ruebhTail hK alpha e ⟨i, h⟩ else RatQ.zero
  let aExt : Nat → RatQ := fun i =>
    if h : i < K then ruebhUncapped hK alpha e ⟨i, h⟩ else RatQ.zero
  let eExt : Nat → RatQ := fun i =>
    if h : i < K then e ⟨i, h⟩ else RatQ.zero
  have ha_ge : ∀ k : Fin K, RatQ.le (aExt (k.val + 1)) (aExt k.val) := by
    intro k
    have hdiff := ruebhUncapped_diff hK alpha e k
    have hed : RatQ.le RatQ.zero (RatQ.sub (e k) (eExt (k.val + 1))) := by
      unfold eExt
      split
      · next hlt => exact (sub_nonneg_iff _ _).mpr (hOrd.2 k ⟨k.val + 1, hlt⟩ (Nat.le_succ k.val))
      · exact (sub_nonneg_iff _ _).mpr (hOrd.1 k)
    have hprod_nn : RatQ.le RatQ.zero (RatQ.mul scale (RatQ.mul (ecOfNat (k.val + 1)) (RatQ.sub (e k) (eExt (k.val + 1))))) :=
      RatQ.mul_nonneg hScaleNN (RatQ.mul_nonneg (ecOfNat_nonneg (k.val + 1)) hed)
    have ha_k : aExt k.val = ruebhUncapped hK alpha e k := by
      unfold aExt; exact ecDitePos k.isLt
    rw [ha_k]
    exact (sub_nonneg_iff _ _).mp (le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hdiff) hprod_nn)
  have hq_ge : ∀ k : Fin K, RatQ.le (qExt (k.val + 1)) (qExt k.val) := by
    intro k
    have hqk : qExt k.val = ecMin RatQ.one (aExt k.val) := by
      unfold qExt aExt ruebhTail
      rw [ecDitePos k.isLt, ecDitePos k.isLt]
    have hqk1 : RatQ.eqv (qExt (k.val + 1)) (ecMin RatQ.one (aExt (k.val + 1))) := by
      unfold qExt aExt ruebhTail
      cases Decidable.em (k.val + 1 < K) with
      | inl hlt => rw [ecDitePos hlt, ecDitePos hlt]; exact RatQ.eqv_refl _
      | inr hnlt =>
        rw [ecDiteNeg hnlt, ecDiteNeg hnlt]
        exact RatQ.eqv_symm (RatQ.le_antisymm_eqv (ecMin_le_right RatQ.one RatQ.zero)
          (le_ecMin ((RatQ.zero_le_iff RatQ.one).mpr (by decide)) (RatQ.le_refl RatQ.zero)))
    rw [hqk]
    exact le_congr (RatQ.eqv_symm hqk1) (RatQ.eqv_refl _)
      (ecMin_mono (RatQ.le_refl RatQ.one) (ha_ge k))
  have hpk_eq : ∀ k : Fin K, RatQ.eqv (ruebhPk hK alpha e k) (RatQ.sub (qExt k.val) (qExt (k.val + 1))) := by
    intro k
    unfold ruebhPk qExt
    rw [ecDitePos k.isLt]
    cases Decidable.em (k.val + 1 < K) with
    | inl hlt => rw [ecDitePos hlt, ecDitePos hlt]; exact RatQ.eqv_refl _
    | inr hnlt => rw [ecDiteNeg hnlt, ecDiteNeg hnlt]; exact RatQ.eqv_symm (add_zero_eqv _)
  have hpk_nn : ∀ k : Fin K, RatQ.le RatQ.zero (ruebhPk hK alpha e k) := by
    intro k
    exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (hpk_eq k)) ((sub_nonneg_iff _ _).mpr (hq_ge k))
  have hqEnd : RatQ.eqv (qExt K) RatQ.zero := by
    unfold qExt; rw [ecDiteNeg (Nat.lt_irrefl K)]; exact RatQ.eqv_refl _
  have htails : ∀ r : Fin K, RatQ.eqv (boostTail (ruebhPk hK alpha e) r) (ruebhTail hK alpha e r) := by
    intro r
    unfold boostTail
    have h1 : RatQ.eqv
        (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then ruebhPk hK alpha e k else RatQ.zero))
        (sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then RatQ.sub (qExt k.val) (qExt (k.val + 1)) else RatQ.zero)) := by
      refine sumFinRatQ_eqv_congr (fun k => ?_)
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact hpk_eq k
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_refl _
    have htele := sumFinRatQ_telescope K qExt hqEnd r.val (Nat.le_of_lt r.isLt)
    have hqr : qExt r.val = ruebhTail hK alpha e r := by
      unfold qExt; exact ecDitePos r.isLt
    rw [hqr] at htele
    exact RatQ.eqv_trans h1 htele
  have hsum_le1 : RatQ.le (sumFinRatQ (ruebhPk hK alpha e)) RatQ.one := by
    have h0 := htails ⟨0, hK⟩
    have h0eq : RatQ.eqv (boostTail (ruebhPk hK alpha e) ⟨0, hK⟩) (sumFinRatQ (ruebhPk hK alpha e)) := by
      unfold boostTail
      refine sumFinRatQ_eqv_congr (fun k => ?_)
      rw [ecItePos (Nat.zero_le k.val)]; exact RatQ.eqv_refl _
    exact le_congr (RatQ.eqv_trans (RatQ.eqv_symm h0) h0eq) (RatQ.eqv_refl _)
      (ecMin_le_left RatQ.one _)
  have hmenu : InEbhMenu hK alpha e (ruebhPk hK alpha e) := by
    intro r
    unfold boostCharge
    have hterm : ∀ k : Fin K,
        RatQ.le
          (RatQ.divPos (ruebhPk hK alpha e k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val)))
          (RatQ.mul scale (RatQ.sub (eExt k.val) (eExt (k.val + 1)))) := by
      intro k
      have hkpos := ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val)
      rw [divPos_le_iff_of_pos _ _ _ hkpos]
      have hmin_diff := ecMin_one_sub_le (ha_ge k)
      have hq1 : RatQ.eqv (qExt k.val) (ecMin RatQ.one (aExt k.val)) := by
        unfold qExt aExt ruebhTail; rw [ecDitePos k.isLt, ecDitePos k.isLt]; exact RatQ.eqv_refl _
      have hq2 : RatQ.eqv (qExt (k.val + 1)) (ecMin RatQ.one (aExt (k.val + 1))) := by
        unfold qExt aExt ruebhTail
        cases Decidable.em (k.val + 1 < K) with
        | inl hlt => rw [ecDitePos hlt, ecDitePos hlt]; exact RatQ.eqv_refl _
        | inr hnlt =>
          rw [ecDiteNeg hnlt, ecDiteNeg hnlt]
          exact RatQ.eqv_symm (RatQ.le_antisymm_eqv (ecMin_le_right RatQ.one RatQ.zero)
            (le_ecMin ((RatQ.zero_le_iff RatQ.one).mpr (by decide)) (RatQ.le_refl RatQ.zero)))
      have hstep1 : RatQ.le (ruebhPk hK alpha e k) (RatQ.sub (aExt k.val) (aExt (k.val + 1))) :=
        le_congr (RatQ.eqv_trans (sub_eqv_congr (RatQ.eqv_symm hq1) (RatQ.eqv_symm hq2)) (RatQ.eqv_symm (hpk_eq k)))
          (RatQ.eqv_refl _) hmin_diff
      have ha_k : aExt k.val = ruebhUncapped hK alpha e k := by
        unfold aExt; exact ecDitePos k.isLt
      have he_k : eExt k.val = e k := by
        unfold eExt; exact ecDitePos k.isLt
      rw [ha_k] at hstep1
      rw [he_k]
      have hdiff := ruebhUncapped_diff hK alpha e k
      have hcomm : RatQ.eqv
          (RatQ.mul scale (RatQ.mul (ecOfNat (k.val + 1)) (RatQ.sub (e k) (eExt (k.val + 1)))))
          (RatQ.mul (RatQ.mul scale (RatQ.sub (e k) (eExt (k.val + 1)))) (ecOfNat (k.val + 1))) := by
        refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl scale) (RatQ.mul_comm_eqv _ _)) ?_
        exact RatQ.eqv_symm (mul_assoc_eqv scale _ _)
      exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_trans hdiff hcomm) hstep1
    have hsum_le : RatQ.le
        (sumFinRatQ (fun k : Fin K =>
          if r.val ≤ k.val then
            RatQ.divPos (ruebhPk hK alpha e k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val))
          else RatQ.zero))
        (sumFinRatQ (fun k : Fin K =>
          if r.val ≤ k.val then RatQ.mul scale (RatQ.sub (eExt k.val) (eExt (k.val + 1))) else RatQ.zero)) := by
      refine sumFinRatQ_le_sum (fun k => ?_)
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact hterm k
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.le_refl RatQ.zero
    have hpull : RatQ.eqv
        (sumFinRatQ (fun k : Fin K =>
          if r.val ≤ k.val then RatQ.mul scale (RatQ.sub (eExt k.val) (eExt (k.val + 1))) else RatQ.zero))
        (RatQ.mul scale (sumFinRatQ (fun k : Fin K =>
          if r.val ≤ k.val then RatQ.sub (eExt k.val) (eExt (k.val + 1)) else RatQ.zero))) := by
      refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun k => ?_)) (sumFinRatQ_mul_left scale _)
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_refl _
      | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_symm (mul_zero_eqv scale)
    have heEnd : RatQ.eqv (eExt K) RatQ.zero := by
      unfold eExt; rw [ecDiteNeg (Nat.lt_irrefl K)]; exact RatQ.eqv_refl _
    have heTele := sumFinRatQ_telescope K eExt heEnd r.val (Nat.le_of_lt r.isLt)
    have her : eExt r.val = e r := by
      unfold eExt; exact ecDitePos r.isLt
    rw [her] at heTele
    exact le_congr (RatQ.eqv_refl _)
      (RatQ.eqv_trans hpull (mul_eqv_congr (RatQ.eqv_refl scale) heTele)) hsum_le
  exact ⟨hpk_nn, hsum_le1, htails, hmenu⟩

/-- Proposition 4.1(ii): For ordered nonnegative `e`, `k * e_k <= r * e_r + sum_{j>r} e_j`
    for all `k >= r`, hence `uebhTail <= ruebhTail` everywhere (discharging `RuebhOptimalSpec`). -/
theorem prop41_ruebh_dominates_uebh {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e) :
    RuebhOptimalSpec
      (ruebhTail hK alpha e)
      (uebhTail hK alpha e)
      (boostCharge (ruebhPk hK alpha e))
      (fun r => RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)) (e r)) := by
  have hC1 := lemC1_prop41_ruebh_valid_and_tails hK alpha hAlpha e hOrd
  refine ⟨hC1.2.2.2, ?_⟩
  intro r
  unfold uebhTail ruebhTail ruebhUncapped
  refine ecMin_mono (RatQ.le_refl RatQ.one) ?_
  refine RatQ.mul_le_mul_of_nonneg_left ?_ (divPos_nonneg (ecLeOfLt hAlpha) (ecOfNat_pos K hK))
  -- Prove `suffixMaxKEAux e idx rem <= (r + 1) * e r + suffixSumE e (r + 1)` for all `r.val <= idx`
  unfold suffixMaxKE
  have hbound : ∀ (rem idx : Nat), r.val ≤ idx →
      RatQ.le (suffixMaxKEAux e idx rem)
              (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e r)) (suffixSumE e (r.val + 1))) := by
    intro rem
    induction rem with
    | zero =>
      intro idx _
      show RatQ.le RatQ.zero
        (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e r)) (suffixSumE e (r.val + 1)))
      exact le_congr (add_zero_eqv RatQ.zero) (RatQ.eqv_refl _)
        (RatQ.add_le_add (RatQ.mul_nonneg (ecOfNat_nonneg _) (hOrd.1 r))
          (sumFinRatQ_nonneg (fun j => by
            cases Decidable.em (r.val + 1 ≤ j.val) with
            | inl h => rw [ecItePos h]; exact hOrd.1 j
            | inr h => rw [ecIteNeg h]; exact RatQ.le_refl RatQ.zero)))
    | succ m ih =>
      intro idx hri
      show RatQ.le
        (if h : idx < K then
          let term := RatQ.mul (ecOfNat (idx + 1)) (e ⟨idx, h⟩)
          if idx + 1 < K then ecMax term (suffixMaxKEAux e (idx + 1) m) else term
        else RatQ.zero)
        (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e r)) (suffixSumE e (r.val + 1)))
      cases Decidable.em (idx < K) with
      | inr hnlt =>
        rw [ecDiteNeg hnlt]
        exact le_congr (add_zero_eqv RatQ.zero) (RatQ.eqv_refl _)
          (RatQ.add_le_add (RatQ.mul_nonneg (ecOfNat_nonneg _) (hOrd.1 r))
            (sumFinRatQ_nonneg (fun j => by
              cases Decidable.em (r.val + 1 ≤ j.val) with
              | inl h => rw [ecItePos h]; exact hOrd.1 j
              | inr h => rw [ecIteNeg h]; exact RatQ.le_refl RatQ.zero)))
      | inl hlt_k =>
        rw [ecDitePos hlt_k]
        have hterm_le : RatQ.le (RatQ.mul (ecOfNat (idx + 1)) (e ⟨idx, hlt_k⟩))
            (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e r)) (suffixSumE e (r.val + 1))) := by
          have hsplit : (r.val + 1) + (idx - r.val) = idx + 1 := by
            rw [Nat.add_comm r.val 1, Nat.add_assoc, Nat.add_sub_of_le hri, Nat.add_comm]
          have hmul_split : RatQ.eqv (RatQ.mul (ecOfNat (idx + 1)) (e ⟨idx, hlt_k⟩))
              (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e ⟨idx, hlt_k⟩))
                        (RatQ.mul (ecOfNat (idx - r.val)) (e ⟨idx, hlt_k⟩))) := by
            rw [← hsplit]
            exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv (r.val + 1) (idx - r.val)) (RatQ.eqv_refl _))
              (add_mul_eqv _ _ _)
          have hp1 : RatQ.le (RatQ.mul (ecOfNat (r.val + 1)) (e ⟨idx, hlt_k⟩))
                             (RatQ.mul (ecOfNat (r.val + 1)) (e r)) :=
            RatQ.mul_le_mul_of_nonneg_left (hOrd.2 r ⟨idx, hlt_k⟩ hri) (ecOfNat_nonneg _)
          have hp2 : RatQ.le (RatQ.mul (ecOfNat (idx - r.val)) (e ⟨idx, hlt_k⟩))
                             (suffixSumE e (r.val + 1)) := by
            unfold suffixSumE
            have hcnt : RatQ.eqv (RatQ.mul (ecOfNat (idx - r.val)) (e ⟨idx, hlt_k⟩))
                (sumFinRatQ (fun j : Fin K =>
                  if r.val < j.val then (if j.val ≤ idx then e ⟨idx, hlt_k⟩ else RatQ.zero) else RatQ.zero)) := by
              have hc : RatQ.eqv
                  (sumFinRatQ (fun j : Fin K =>
                    if r.val < j.val then (if j.val ≤ idx then e ⟨idx, hlt_k⟩ else RatQ.zero) else RatQ.zero))
                  (sumFinRatQ (fun j : Fin K =>
                    RatQ.mul (if r.val < j.val ∧ j.val ≤ idx then RatQ.one else RatQ.zero) (e ⟨idx, hlt_k⟩))) := by
                refine sumFinRatQ_eqv_congr (fun j => ?_)
                cases Decidable.em (r.val < j.val) with
                | inl h1 =>
                  cases Decidable.em (j.val ≤ idx) with
                  | inl h2 => rw [ecItePos h1, ecItePos h2, ecItePos ⟨h1, h2⟩]; exact RatQ.eqv_symm (one_mul_eqv _)
                  | inr h2 => rw [ecItePos h1, ecIteNeg h2, ecIteNeg (fun c => h2 c.2)]; exact RatQ.eqv_symm (zero_mul_eqv _)
                | inr h1 => rw [ecIteNeg h1, ecIteNeg (fun c => h1 c.1)]; exact RatQ.eqv_symm (zero_mul_eqv _)
              have hsum_ind : ∀ (n : Nat),
                  RatQ.eqv
                    (sumFinRatQ (fun j : Fin n => if r.val < j.val ∧ j.val ≤ idx then RatQ.one else RatQ.zero))
                    (ecOfNat (Nat.min n (idx + 1) - Nat.min n (r.val + 1))) := by
                intro n
                induction n with
                | zero => exact RatQ.eqv_refl RatQ.zero
                | succ t iht =>
                  cases Decidable.em (r.val < t ∧ t ≤ idx) with
                  | inl h =>
                    have hlast : RatQ.eqv (if r.val < t ∧ t ≤ idx then RatQ.one else RatQ.zero) RatQ.one := by
                      rw [ecItePos h]; exact RatQ.eqv_refl _
                    have hnat : Nat.min (t + 1) (idx + 1) - Nat.min (t + 1) (r.val + 1) =
                                (Nat.min t (idx + 1) - Nat.min t (r.val + 1)) + 1 := by
                      rw [natMin_eq_left (Nat.succ_le_succ h.2), natMin_eq_left (Nat.le_succ_of_le h.2),
                          natMin_eq_right h.1, natMin_eq_right (Nat.le_succ_of_le h.1)]
                      exact Nat.succ_sub h.1
                    refine RatQ.eqv_trans (add_eqv_congr iht hlast) ?_
                    refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv _ 1)) ?_
                    rw [hnat]; exact RatQ.eqv_refl _
                  | inr h =>
                    have hlast : RatQ.eqv (if r.val < t ∧ t ≤ idx then RatQ.one else RatQ.zero) RatQ.zero := by
                      rw [ecIteNeg h]; exact RatQ.eqv_refl _
                    have hnat : Nat.min (t + 1) (idx + 1) - Nat.min (t + 1) (r.val + 1) =
                                Nat.min t (idx + 1) - Nat.min t (r.val + 1) := by
                      cases Decidable.em (r.val < t) with
                      | inl hrt =>
                        have hgt : idx + 1 ≤ t := Nat.lt_of_not_ge (fun hti => h ⟨hrt, hti⟩)
                        rw [natMin_eq_right hgt, natMin_eq_right (Nat.le_succ_of_le hgt),
                            natMin_eq_right hrt, natMin_eq_right (Nat.le_succ_of_le hrt)]
                      | inr hnrt =>
                        have htr : t ≤ r.val := Nat.le_of_not_lt hnrt
                        rw [natMin_eq_left (Nat.le_succ_of_le htr), natMin_eq_left (Nat.succ_le_succ htr),
                            natMin_eq_left (Nat.le_trans (Nat.le_succ_of_le htr) (Nat.succ_le_succ hri)),
                            natMin_eq_left (Nat.le_trans (Nat.succ_le_succ htr) (Nat.succ_le_succ hri)),
                            Nat.sub_self, Nat.sub_self]
                    refine RatQ.eqv_trans (add_eqv_congr iht hlast) ?_
                    refine RatQ.eqv_trans (add_zero_eqv _) ?_
                    rw [hnat]; exact RatQ.eqv_refl _
              have hsi := hsum_ind K
              have hmin : Nat.min K (idx + 1) - Nat.min K (r.val + 1) = idx - r.val := by
                rw [natMin_eq_right hlt_k, natMin_eq_right (Nat.le_trans (Nat.succ_le_succ hri) hlt_k)]
                exact Nat.succ_sub_succ idx r.val
              rw [hmin] at hsi
              exact RatQ.eqv_symm (RatQ.eqv_trans hc
                (RatQ.eqv_trans (sumFinRatQ_mul_right _ _) (mul_eqv_congr hsi (RatQ.eqv_refl _))))
            refine le_congr (RatQ.eqv_symm hcnt) (RatQ.eqv_refl _) (sumFinRatQ_le_sum (fun j => ?_))
            cases Decidable.em (r.val < j.val) with
            | inl h1 =>
              rw [ecItePos h1, ecItePos (Nat.succ_le_of_lt h1)]
              cases Decidable.em (j.val ≤ idx) with
              | inl h2 => rw [ecItePos h2]; exact hOrd.2 j ⟨idx, hlt_k⟩ h2
              | inr h2 => rw [ecIteNeg h2]; exact hOrd.1 j
            | inr h1 =>
              have h1' : ¬ (r.val + 1 ≤ j.val) := h1
              rw [ecIteNeg h1, ecIteNeg h1']
              exact RatQ.le_refl RatQ.zero
          exact le_congr (RatQ.eqv_symm hmul_split) (RatQ.eqv_refl _) (RatQ.add_le_add hp1 hp2)
        cases Decidable.em (idx + 1 < K) with
        | inl hnext =>
          rw [ecItePos hnext]
          exact ecMax_le hterm_le (ih (idx + 1) (Nat.le_succ_of_le hri))
        | inr hnonext =>
          rw [ecIteNeg hnonext]
          exact hterm_le
  exact hbound (K - r.val) r.val (Nat.le_refl r.val)

/-- Proposition 4.1(iii): Every boosting rule `p` in menu (4.4) is stochastically dominated by RU-eBH. -/
theorem prop41_ruebh_stochastically_largest {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (e : Fin K → RatQ) (p : BoostingDist K) (hMenu : InEbhMenu hK alpha e p.pk) (r : Fin K) :
    RatQ.le (boostTail p.pk r) (ruebhTail hK alpha e r) := by
  unfold ruebhTail
  apply le_ecMin
  · -- `boostTail p.pk r <= sum pk <= p0 + sum pk = 1`
    have hle_sum : RatQ.le (boostTail p.pk r) (sumFinRatQ p.pk) := by
      unfold boostTail
      refine sumFinRatQ_le_sum (fun k => ?_)
      cases Decidable.em (r.val ≤ k.val) with
      | inl h => rw [ecItePos h]; exact RatQ.le_refl _
      | inr h => rw [ecIteNeg h]; exact p.pk_nonneg k
    have hsum_le1 : RatQ.le (sumFinRatQ p.pk) RatQ.one :=
      le_congr (zero_add_eqv _) p.sum_one (RatQ.add_le_add p.p0_nonneg (RatQ.le_refl _))
    exact RatQ.le_trans hle_sum hsum_le1
  · -- By exact charge accounting identity `boostTail p.pk r = (r+1)*c_r + sum_{j>r} c_j <= a_r`
    have hacc := sec43_charge_accounting_identity p.pk r
    unfold ChargeAccountingSpec at hacc
    let scale := RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)
    have h1 : RatQ.le (RatQ.mul (ecOfNat (r.val + 1)) (boostCharge p.pk r))
                      (RatQ.mul (ecOfNat (r.val + 1)) (RatQ.mul scale (e r))) :=
      RatQ.mul_le_mul_of_nonneg_left (hMenu r) (ecOfNat_nonneg _)
    have h2 : RatQ.le
        (sumFinRatQ (fun j : Fin K => if r.val < j.val then boostCharge p.pk j else RatQ.zero))
        (sumFinRatQ (fun j : Fin K => if r.val + 1 ≤ j.val then RatQ.mul scale (e j) else RatQ.zero)) := by
      refine sumFinRatQ_le_sum (fun j => ?_)
      cases Decidable.em (r.val < j.val) with
      | inl h => rw [ecItePos h, ecItePos (Nat.succ_le_of_lt h)]; exact hMenu j
      | inr h =>
        have h' : ¬ (r.val + 1 ≤ j.val) := h
        rw [ecIteNeg h, ecIteNeg h']; exact RatQ.le_refl RatQ.zero
    have hsum := RatQ.add_le_add h1 h2
    have hrhs_eq : RatQ.eqv
        (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (RatQ.mul scale (e r)))
          (sumFinRatQ (fun j : Fin K => if r.val + 1 ≤ j.val then RatQ.mul scale (e j) else RatQ.zero)))
        (ruebhUncapped hK alpha e r) := by
      unfold ruebhUncapped suffixSumE
      have ha : RatQ.eqv (RatQ.mul (ecOfNat (r.val + 1)) (RatQ.mul scale (e r)))
                         (RatQ.mul scale (RatQ.mul (ecOfNat (r.val + 1)) (e r))) := by
        refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ scale _)) ?_
        refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv _ scale) (RatQ.eqv_refl _)) ?_
        exact mul_assoc_eqv scale _ _
      have hb : RatQ.eqv
          (sumFinRatQ (fun j : Fin K => if r.val + 1 ≤ j.val then RatQ.mul scale (e j) else RatQ.zero))
          (RatQ.mul scale (sumFinRatQ (fun j : Fin K => if r.val + 1 ≤ j.val then e j else RatQ.zero))) := by
        refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun j => ?_)) (sumFinRatQ_mul_left scale _)
        cases Decidable.em (r.val + 1 ≤ j.val) with
        | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_refl _
        | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_symm (mul_zero_eqv scale)
      exact RatQ.eqv_trans (add_eqv_congr ha hb) (RatQ.eqv_symm (mul_add_eqv scale _ _))
    exact le_congr (RatQ.eqv_symm hacc) hrhs_eq hsum

/-! ### 2. Lemmas C.4, C.5, C.6 & Proposition 4.2 — RC-eBH Minorant, All `2^K-1` Subsets & LP Duality -/

/-- Helper: in any convex sequence `S` on `{0..K}` with `S K = 0` and `S >= 0`, slopes
    `c_r = S r - S (r + 1)` are non-increasing and nonnegative (Lemma C.4). -/
theorem lemC4_minorant_charges_nonneg_antitone {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) :
    (∀ r : Nat, r + 1 < K →
      RatQ.le (RatQ.sub (S (r + 1)) (S (r + 2))) (RatQ.sub (S r) (S (r + 1)))) ∧
    (∀ r : Nat, r < K → RatQ.le RatQ.zero (RatQ.sub (S r) (S (r + 1)))) := by
  have hconv : ∀ r : Nat, r + 1 < K →
      RatQ.le (RatQ.sub (S (r + 1)) (S (r + 2))) (RatQ.sub (S r) (S (r + 1))) :=
    fun r hr => hM.convex r hr
  have hge_last : ∀ (d r : Nat), r + d = K → r < K →
      RatQ.le RatQ.zero (RatQ.sub (S r) (S (r + 1))) := by
    intro d
    induction d with
    | zero => intro r heq hlt; exact False.elim (Nat.lt_irrefl K (heq ▸ hlt))
    | succ d' ih =>
      intro r heq hlt
      cases d' with
      | zero =>
        have hr1 : r + 1 = K := heq
        have hnn : RatQ.le RatQ.zero (S r) := hM.nonneg r (Nat.le_of_lt hlt)
        have hEnd : RatQ.eqv (S (r + 1)) RatQ.zero := hr1 ▸ hM.at_end
        exact le_congr (RatQ.eqv_refl _)
          (RatQ.eqv_symm (RatQ.eqv_trans (sub_eqv_congr (RatQ.eqv_refl _) hEnd) (add_zero_eqv _))) hnn
      | succ d'' =>
        have hstep_eq : r + 1 + (d'' + 1) = K := by
          rw [Nat.add_assoc, Nat.add_comm 1 (d'' + 1), ← Nat.add_assoc]; exact heq
        have hr1_lt : r + 1 < K := hstep_eq ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ d'')
        have hnext := ih (r + 1) hstep_eq hr1_lt
        exact RatQ.le_trans hnext (hconv r hr1_lt)
  exact ⟨hconv, fun r hr => hge_last (K - r) r (Nat.add_sub_of_le (Nat.le_of_lt hr)) hr⟩

/-- Transitive monotonicity of slopes `c_r >= c_{r'}` for `r <= r' < K`. -/
theorem lemC4_slopes_antitone_trans {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) :
    ∀ (d r : Nat), r + d < K →
      RatQ.le (RatQ.sub (S (r + d)) (S (r + d + 1))) (RatQ.sub (S r) (S (r + 1))) := by
  intro d
  induction d with
  | zero => intro r _; exact RatQ.le_refl _
  | succ m ih =>
    intro r hr
    have hstep := hM.convex (r + m) hr
    exact RatQ.le_trans hstep (ih r (Nat.lt_of_succ_lt hr))

/-- Sum of `c_i` over `w <= i < v` is `S w - S v >= (v - w) * c_v` when `w <= v < K`. -/
private theorem convex_secant_ge_right_slope {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S)
    (w v : Nat) (hwv : w ≤ v) (hv : v < K) :
    RatQ.le (RatQ.mul (ecOfNat (v - w)) (RatQ.sub (S v) (S (v + 1))))
            (RatQ.sub (S w) (S v)) := by
  have hgen : ∀ (d : Nat), w + d ≤ v →
      RatQ.le (RatQ.mul (ecOfNat d) (RatQ.sub (S v) (S (v + 1))))
              (RatQ.sub (S w) (S (w + d))) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact le_congr (RatQ.eqv_symm (zero_mul_eqv _)) (RatQ.eqv_symm (sub_self_eqv (S w)))
        (RatQ.le_refl RatQ.zero)
    | succ m ih =>
      intro hle
      have hwm_le : w + m ≤ v := Nat.le_of_succ_le hle
      have h1 := ih hwm_le
      have hidx : (w + m) + (v - (w + m)) = v := Nat.add_sub_of_le hwm_le
      have h2 := lemC4_slopes_antitone_trans alpha e S hM (v - (w + m)) (w + m) (hidx.symm ▸ hv)
      rw [hidx] at h2
      have hadd := RatQ.add_le_add h1 h2
      have hl : RatQ.eqv
          (RatQ.add (RatQ.mul (ecOfNat m) (RatQ.sub (S v) (S (v + 1)))) (RatQ.sub (S v) (S (v + 1))))
          (RatQ.mul (ecOfNat (m + 1)) (RatQ.sub (S v) (S (v + 1)))) := by
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (one_mul_eqv _))) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv (ecOfNat m) RatQ.one _)) ?_
        exact mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv m 1)) (RatQ.eqv_refl _)
      have hr : RatQ.eqv
          (RatQ.add (RatQ.sub (S w) (S (w + m))) (RatQ.sub (S (w + m)) (S (w + m + 1))))
          (RatQ.sub (S w) (S (w + (m + 1)))) := by
        unfold RatQ.sub
        refine RatQ.eqv_trans (add_assoc_eqv (S w) (RatQ.neg (S (w + m))) (RatQ.add (S (w + m)) (RatQ.neg (S (w + m + 1))))) ?_
        refine add_eqv_congr (RatQ.eqv_refl _) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (S (w + m))) (S (w + m)) _)) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _)) (RatQ.eqv_refl _)) ?_
        exact zero_add_eqv _
      exact le_congr hl hr hadd
  have heq : w + (v - w) = v := Nat.add_sub_of_le hwv
  have hres := hgen (v - w) (Nat.le_of_eq heq)
  rw [heq] at hres
  exact hres

/-- Linear piece identity: if `S t - S (t + 1) = gamma` for `v <= t < w`, then `S r = S w + (w - r) * gamma`. -/
private theorem linear_piece_value (S : Nat → RatQ) (v w : Nat) (gamma : RatQ)
    (hLin : ∀ t, v ≤ t → t < w → RatQ.eqv (RatQ.sub (S t) (S (t + 1))) gamma) :
    ∀ (d r : Nat), v ≤ r → r + d = w →
      RatQ.eqv (S r) (RatQ.add (S w) (RatQ.mul (ecOfNat d) gamma)) := by
  intro d
  induction d with
  | zero =>
    intro r _ heq
    have hrw : r = w := heq
    rw [hrw]
    exact RatQ.eqv_symm (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (zero_mul_eqv gamma)) (add_zero_eqv _))
  | succ m ih =>
    intro r hvr heq
    have hrlt : r < w := heq ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)
    have hstep := hLin r hvr hrlt
    have heq' : r + 1 + m = w := by
      rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]; exact heq
    have hnext := ih (r + 1) (Nat.le_succ_of_le hvr) heq'
    -- `S r = (S r - S (r+1)) + S (r+1) = gamma + (S w + m * gamma) = S w + (m + 1) * gamma`
    have hsr : RatQ.eqv (S r) (RatQ.add (RatQ.sub (S r) (S (r + 1))) (S (r + 1))) := by
      unfold RatQ.sub
      refine RatQ.eqv_symm (RatQ.eqv_trans (add_assoc_eqv (S r) (RatQ.neg (S (r + 1))) (S (r + 1))) ?_)
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) ?_
      exact add_zero_eqv (S r)
    refine RatQ.eqv_trans hsr (RatQ.eqv_trans (add_eqv_congr hstep hnext) ?_)
    refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv gamma (S w) (RatQ.mul (ecOfNat m) gamma))) ?_
    refine RatQ.eqv_trans (add_eqv_congr (RatQ.add_comm_eqv gamma (S w)) (RatQ.eqv_refl _)) ?_
    refine RatQ.eqv_trans (add_assoc_eqv (S w) gamma (RatQ.mul (ecOfNat m) gamma)) ?_
    refine add_eqv_congr (RatQ.eqv_refl (S w)) ?_
    refine RatQ.eqv_trans (RatQ.add_comm_eqv gamma _) ?_
    refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (one_mul_eqv gamma))) ?_
    refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv (ecOfNat m) RatQ.one gamma)) ?_
    exact mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv m 1)) (RatQ.eqv_refl gamma)

/-- Bound `(K - s) * S s <= alpha * suffixSumE e s` for all `s <= K`. -/
theorem minorant_scaled_le_phi {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) (s : Nat) (hs : s ≤ K) :
    RatQ.le (RatQ.mul (ecOfNat (K - s)) (S s)) (RatQ.mul alpha (suffixSumE e s)) := by
  cases Nat.lt_or_eq_of_le hs with
  | inl hlt =>
    have hle_beta := hM.le_beta s hs
    have hle_am : RatQ.le (S s) (RatQ.mul alpha (tailMean e ⟨s, hlt⟩)) := by
      unfold rcebhBeta at hle_beta
      rw [ecDitePos hlt] at hle_beta
      cases Decidable.em (s = 0) with
      | inl h0 => rw [ecItePos h0] at hle_beta; exact RatQ.le_trans hle_beta (ecMin_le_right _ _)
      | inr h0 => rw [ecIteNeg h0] at hle_beta; exact hle_beta
    have hpos := ecOfNat_pos (K - s) (Nat.sub_pos_of_lt hlt)
    have hscaled := RatQ.mul_le_mul_of_nonneg_left hle_am (ecLeOfLt hpos)
    have hrhs : RatQ.eqv (RatQ.mul (ecOfNat (K - s)) (RatQ.mul alpha (tailMean e ⟨s, hlt⟩)))
                         (RatQ.mul alpha (suffixSumE e s)) := by
      unfold tailMean
      refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ alpha _)) ?_
      refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv _ alpha) (RatQ.eqv_refl _)) ?_
      refine RatQ.eqv_trans (mul_assoc_eqv alpha _ _) ?_
      exact mul_eqv_congr (RatQ.eqv_refl alpha) (mul_divPos_cancel (suffixSumE e s) (ecOfNat (K - s)) hpos)
    exact le_congr (RatQ.eqv_refl _) hrhs hscaled
  | inr heq =>
    rw [heq, Nat.sub_self]
    exact le_congr (RatQ.eqv_symm (zero_mul_eqv _))
      (RatQ.eqv_symm (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl alpha) (suffixSumE_end e)) (mul_zero_eqv alpha)))
      (RatQ.le_refl RatQ.zero)

/-- Vertex equality `(K - s) * S s = alpha * suffixSumE e s` for any vertex `1 <= s <= K`. -/
theorem minorant_vertex_eq_phi {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) (s : Nat) (hs1 : 1 ≤ s) (hsK : s ≤ K)
    (hVert : RatQ.eqv (S s) (rcebhBeta alpha e s)) :
    RatQ.eqv (RatQ.mul (ecOfNat (K - s)) (S s)) (RatQ.mul alpha (suffixSumE e s)) := by
  cases Nat.lt_or_eq_of_le hsK with
  | inl hlt =>
    have hbeta : rcebhBeta alpha e s = RatQ.mul alpha (tailMean e ⟨s, hlt⟩) := by
      unfold rcebhBeta
      rw [ecDitePos hlt, ecIteNeg (Nat.ne_of_gt hs1)]
    rw [hbeta] at hVert
    have hpos := ecOfNat_pos (K - s) (Nat.sub_pos_of_lt hlt)
    refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) hVert) ?_
    unfold tailMean
    refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ alpha _)) ?_
    refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv _ alpha) (RatQ.eqv_refl _)) ?_
    refine RatQ.eqv_trans (mul_assoc_eqv alpha _ _) ?_
    exact mul_eqv_congr (RatQ.eqv_refl alpha) (mul_divPos_cancel (suffixSumE e s) (ecOfNat (K - s)) hpos)
  | inr heq =>
    rw [heq, Nat.sub_self]
    exact RatQ.eqv_trans (zero_mul_eqv _)
      (RatQ.eqv_symm (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl alpha) (suffixSumE_end e)) (mul_zero_eqv alpha)))

/-- Ordered `e`: `alpha * suffixSumE e r - alpha * suffixSumE e w <= (w - r) * alpha * e r`. -/
private theorem phi_diff_le_span {K : Nat} (alpha : RatQ) (hAlpha : RatQ.le RatQ.zero alpha)
    (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e) (r w : Nat) (hrw : r < w) (hw : w ≤ K) :
    RatQ.le (RatQ.sub (RatQ.mul alpha (suffixSumE e r)) (RatQ.mul alpha (suffixSumE e w)))
            (RatQ.mul (ecOfNat (w - r)) (RatQ.mul alpha (e ⟨r, Nat.lt_of_lt_of_le hrw hw⟩))) := by
  have hrK : r < K := Nat.lt_of_lt_of_le hrw hw
  have hgen : ∀ (d : Nat), r + d ≤ K →
      RatQ.le (RatQ.sub (suffixSumE e r) (suffixSumE e (r + d)))
              (RatQ.mul (ecOfNat d) (e ⟨r, hrK⟩)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact le_congr (RatQ.eqv_symm (sub_self_eqv _)) (RatQ.eqv_symm (zero_mul_eqv _))
        (RatQ.le_refl RatQ.zero)
    | succ m ih =>
      intro hle
      have hrmK : r + m < K := hle
      have h1 := ih (Nat.le_of_lt hrmK)
      have hstep := suffixSumE_step e ⟨r + m, hrmK⟩
      have hdiff_step : RatQ.eqv (RatQ.sub (suffixSumE e (r + m)) (suffixSumE e (r + m + 1)))
                                 (e ⟨r + m, hrmK⟩) := by
        exact RatQ.le_antisymm_eqv
          ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv hstep))
          ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hstep)))
      have h2 : RatQ.le (RatQ.sub (suffixSumE e (r + m)) (suffixSumE e (r + m + 1))) (e ⟨r, hrK⟩) :=
        le_congr (RatQ.eqv_symm hdiff_step) (RatQ.eqv_refl _)
          (hOrd.2 ⟨r, hrK⟩ ⟨r + m, hrmK⟩ (Nat.le_add_right r m))
      have hadd := RatQ.add_le_add h1 h2
      have hl : RatQ.eqv
          (RatQ.add (RatQ.sub (suffixSumE e r) (suffixSumE e (r + m)))
                    (RatQ.sub (suffixSumE e (r + m)) (suffixSumE e (r + m + 1))))
          (RatQ.sub (suffixSumE e r) (suffixSumE e (r + (m + 1)))) := by
        unfold RatQ.sub
        refine RatQ.eqv_trans (add_assoc_eqv _ (RatQ.neg (suffixSumE e (r + m))) _) ?_
        refine add_eqv_congr (RatQ.eqv_refl _) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg (suffixSumE e (r + m))) _ _)) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _)) (RatQ.eqv_refl _)) ?_
        exact zero_add_eqv _
      have hr : RatQ.eqv
          (RatQ.add (RatQ.mul (ecOfNat m) (e ⟨r, hrK⟩)) (e ⟨r, hrK⟩))
          (RatQ.mul (ecOfNat (m + 1)) (e ⟨r, hrK⟩)) := by
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (one_mul_eqv _))) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv (ecOfNat m) RatQ.one _)) ?_
        exact mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv m 1)) (RatQ.eqv_refl _)
      exact le_congr hl hr hadd
  have heq : r + (w - r) = w := Nat.add_sub_of_le (Nat.le_of_lt hrw)
  have hd := hgen (w - r) (heq.symm ▸ hw)
  rw [heq] at hd
  have hsc := RatQ.mul_le_mul_of_nonneg_left hd hAlpha
  have hl := mul_sub_eqv alpha (suffixSumE e r) (suffixSumE e w)
  have hr : RatQ.eqv (RatQ.mul alpha (RatQ.mul (ecOfNat (w - r)) (e ⟨r, hrK⟩)))
                     (RatQ.mul (ecOfNat (w - r)) (RatQ.mul alpha (e ⟨r, hrK⟩))) := by
    refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv alpha _ _)) ?_
    refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv alpha _) (RatQ.eqv_refl _)) ?_
    exact mul_assoc_eqv _ alpha _
  exact le_congr hl hr hsc

/-- Lemma C.6 (Exact Pure-Init Proof for Arbitrary `K : Nat`):
    For `0 <= r < r' < K`, `(K - 1 - r) * (c_r - c_{r'}) <= alpha * (e_r - e_{r'})`. -/
theorem lemC6_slope_difference_bound {K : Nat} (alpha : RatQ) (hAlpha : RatQ.lt RatQ.zero alpha)
    (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S)
    (r r' : Fin K) (hrr' : r.val < r'.val) :
    let c : Nat → RatQ := fun i => RatQ.sub (S i) (S (i + 1))
    RatQ.le (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub (c r.val) (c r'.val)))
            (RatQ.mul alpha (RatQ.sub (e r) (e r'))) := by
  intro c
  rcases hM.vertex_span r.val r.isLt with ⟨v0, w, hv0r, hrw, hwK, _, hwVert, hLinR⟩
  have hcr_eq : RatQ.eqv (c r.val) (c v0) := hLinR r.val hv0r hrw
  cases Decidable.em (r'.val < w) with
  | inl hr'w =>
    have hcr'_eq : RatQ.eqv (c r'.val) (c v0) := hLinR r'.val (Nat.le_trans hv0r (Nat.le_of_lt hrr')) hr'w
    have hzero : RatQ.eqv (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub (c r.val) (c r'.val))) RatQ.zero := by
      refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (sub_eqv_congr hcr_eq hcr'_eq) (sub_self_eqv _))) (mul_zero_eqv _)
    have hrhs_nn : RatQ.le RatQ.zero (RatQ.mul alpha (RatQ.sub (e r) (e r'))) :=
      RatQ.mul_nonneg (ecLeOfLt hAlpha) ((sub_nonneg_iff _ _).mpr (hOrd.2 r r' (Nat.le_of_lt hrr')))
    exact le_congr (RatQ.eqv_symm hzero) (RatQ.eqv_refl _) hrhs_nn
  | inr hnot_r'w =>
    have hwr' : w ≤ r'.val := Nat.le_of_not_lt hnot_r'w
    rcases hM.vertex_span r'.val r'.isLt with ⟨v, w', hvr', hr'w', _, hvVert, _, hLinR'⟩
    -- Note `w <= v`: if `v < w` then since `v <= r'` and `w <= r'`, `w` lies strictly inside `(v, w')`?
    -- Actually, we can choose `v >= w` OR prove directly: if `v < w`, then `S` is linear on `[v, w']`
    -- covering `w <= r' < w'`, wait: `S` could have collinear vertices, so let's check whether `v < w`:
    -- If `v < w`, then `c v = c (w - 1) = c v0 = c r`, wait `v <= w - 1 < w` and `v <= w - 1 < w'`!
    -- So `c r' = c v = c (w - 1) = c r`, hence `c r - c r' = 0`! AMAZING!
    cases Decidable.em (w ≤ v) with
    | inr hvw =>
      have hv_lt_w : v < w := Nat.lt_of_not_ge hvw
      have hcr'_eq_cv : RatQ.eqv (c r'.val) (c v) := hLinR' r'.val hvr' hr'w'
      -- Take `t := max v0 v`: `v0 <= t < w` AND `v <= t < w'` (since `v < w <= r' < w'` and `v0 <= r < w <= r' < w'`)
      let t := Nat.max v0 v
      have hv0_lt_w : v0 < w := Nat.lt_of_le_of_lt hv0r hrw
      have hmax1 : t < w := Nat.max_lt.mpr ⟨hv0_lt_w, hv_lt_w⟩
      have hmax2 : t < w' := Nat.lt_of_lt_of_le hmax1 (Nat.le_trans hwr' (Nat.le_of_lt hr'w'))
      have ht1 : RatQ.eqv (c t) (c v0) := hLinR t (Nat.le_max_left v0 v) hmax1
      have ht2 : RatQ.eqv (c t) (c v) := hLinR' t (Nat.le_max_right v0 v) hmax2
      have hcr_eq_cr' : RatQ.eqv (c r.val) (c r'.val) :=
        RatQ.eqv_trans hcr_eq (RatQ.eqv_trans (RatQ.eqv_symm ht1) (RatQ.eqv_trans ht2 (RatQ.eqv_symm hcr'_eq_cv)))
      have hzero : RatQ.eqv (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub (c r.val) (c r'.val))) RatQ.zero :=
        RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) ((sub_eqv_zero_iff _ _).mpr hcr_eq_cr')) (mul_zero_eqv _)
      have hrhs_nn : RatQ.le RatQ.zero (RatQ.mul alpha (RatQ.sub (e r) (e r'))) :=
        RatQ.mul_nonneg (ecLeOfLt hAlpha) ((sub_nonneg_iff _ _).mpr (hOrd.2 r r' (Nat.le_of_lt hrr')))
      exact le_congr (RatQ.eqv_symm hzero) (RatQ.eqv_refl _) hrhs_nn
    | inl hwv =>
      -- Main case: `1 <= w <= v <= r' < K`!
      let g := c r.val
      let g' := c r'.val
      have hg_nn : RatQ.le RatQ.zero g := (lemC4_minorant_charges_nonneg_antitone alpha e S hM).2 r.val r.isLt
      have hg'_nn : RatQ.le RatQ.zero g' := (lemC4_minorant_charges_nonneg_antitone alpha e S hM).2 r'.val r'.isLt
      have hcv_eq_g' : RatQ.eqv (c v) g' := RatQ.eqv_symm (hLinR' r'.val hvr' hr'w')
      -- Bound 1: `alpha * e_r >= (K - r) * g + S w` (multiply by `w - r > 0` to avoid division!)
      have hSr_lin : RatQ.eqv (S r.val) (RatQ.add (S w) (RatQ.mul (ecOfNat (w - r.val)) g)) := by
        have hlin_g : ∀ t, v0 ≤ t → t < w → RatQ.eqv (RatQ.sub (S t) (S (t + 1))) g :=
          fun t ht1 ht2 => RatQ.eqv_trans (hLinR t ht1 ht2) (RatQ.eqv_symm hcr_eq)
        exact linear_piece_value S v0 w g hlin_g (w - r.val) r.val hv0r (Nat.add_sub_of_le (Nat.le_of_lt hrw))
      have hPhi_r := minorant_scaled_le_phi alpha e S hM r.val (Nat.le_of_lt r.isLt)
      have hw1 : 1 ≤ w := Nat.lt_of_le_of_lt (Nat.zero_le r.val) hrw
      have hPhi_w := minorant_vertex_eq_phi alpha e S w hw1 hwK hwVert
      have hPhi_diff := phi_diff_le_span alpha (ecLeOfLt hAlpha) e hOrd r.val w hrw hwK
      -- `(w - r) * ((K - r) * g + S w) = (K - r) * S r - (K - w) * S w <= Phi_r - Phi_w <= (w - r) * alpha * e_r`
      have hB1_scaled : RatQ.le
          (RatQ.mul (ecOfNat (w - r.val)) (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w)))
          (RatQ.mul (ecOfNat (w - r.val)) (RatQ.mul alpha (e r))) := by
        have hId1 : RatQ.eqv
            (RatQ.sub (RatQ.mul (ecOfNat (K - r.val)) (S r.val)) (RatQ.mul (ecOfNat (K - w)) (S w)))
            (RatQ.mul (ecOfNat (w - r.val)) (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w))) := by
          have hKr : K - r.val = (K - w) + (w - r.val) := by
            have hsum1 : ((K - w) + (w - r.val)) + r.val = K := by
              rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hrw), Nat.sub_add_cancel hwK]
            exact Nat.sub_eq_of_eq_add hsum1.symm
          have h1 : RatQ.eqv (RatQ.mul (ecOfNat (K - r.val)) (S r.val))
              (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) (S w))
                        (RatQ.mul (ecOfNat (K - r.val)) (RatQ.mul (ecOfNat (w - r.val)) g))) :=
            RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) hSr_lin) (mul_add_eqv _ _ _)
          have h2 : RatQ.eqv (RatQ.mul (ecOfNat (K - r.val)) (S w))
              (RatQ.add (RatQ.mul (ecOfNat (K - w)) (S w)) (RatQ.mul (ecOfNat (w - r.val)) (S w))) := by
            rw [hKr]
            exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv (K - w) (w - r.val)) (RatQ.eqv_refl _))
              (add_mul_eqv _ _ _)
          have h3 : RatQ.eqv
              (RatQ.mul (ecOfNat (K - r.val)) (RatQ.mul (ecOfNat (w - r.val)) g))
              (RatQ.mul (ecOfNat (w - r.val)) (RatQ.mul (ecOfNat (K - r.val)) g)) := by
            refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ _ g)) ?_
            refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv _ _) (RatQ.eqv_refl g)) ?_
            exact mul_assoc_eqv _ _ g
          have hcomb : RatQ.eqv
              (RatQ.add (RatQ.mul (ecOfNat (w - r.val)) (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w)))
                        (RatQ.mul (ecOfNat (K - w)) (S w)))
              (RatQ.mul (ecOfNat (K - r.val)) (S r.val)) := by
            refine RatQ.eqv_trans (add_eqv_congr (mul_add_eqv _ _ _) (RatQ.eqv_refl _)) ?_
            refine RatQ.eqv_trans (add_assoc_eqv _ _ _) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_symm h3) (RatQ.add_comm_eqv _ _)) ?_
            refine RatQ.eqv_trans (RatQ.add_comm_eqv _ _) ?_
            exact RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_symm h2) (RatQ.eqv_refl _)) (RatQ.eqv_symm h1)
          exact RatQ.le_antisymm_eqv
            ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hcomb)))
            ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hcomb))
        have hsub_le : RatQ.le
            (RatQ.sub (RatQ.mul (ecOfNat (K - r.val)) (S r.val)) (RatQ.mul (ecOfNat (K - w)) (S w)))
            (RatQ.sub (RatQ.mul alpha (suffixSumE e r.val)) (RatQ.mul alpha (suffixSumE e w))) :=
          RatQ.add_le_add hPhi_r (ecNegLeNeg (RatQ.le_of_eqv (RatQ.eqv_symm hPhi_w)))
        exact RatQ.le_trans (le_congr hId1 (RatQ.eqv_refl _) hsub_le) hPhi_diff
      have hB1 : RatQ.le (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w)) (RatQ.mul alpha (e r)) :=
        le_of_mul_le_mul_of_pos_left hB1_scaled (ecOfNat_pos (w - r.val) (Nat.sub_pos_of_lt hrw))
      -- Bound 2: `alpha * e_{r'} <= alpha * e_v <= S v + (K - 1 - v) * g'`
      have hvK : v < K := Nat.lt_of_le_of_lt hvr' r'.isLt
      have hv1 : 1 ≤ v := Nat.le_trans hw1 hwv
      have hPhi_v := minorant_vertex_eq_phi alpha e S v hv1 (Nat.le_of_lt hvK) hvVert
      have hPhi_v1 := minorant_scaled_le_phi alpha e S hM (v + 1) hvK
      have hev_step := suffixSumE_step e ⟨v, hvK⟩
      have hB2_ev : RatQ.le (RatQ.mul alpha (e ⟨v, hvK⟩))
                            (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')) := by
        have hstep_phi : RatQ.eqv (RatQ.mul alpha (e ⟨v, hvK⟩))
            (RatQ.sub (RatQ.mul alpha (suffixSumE e v)) (RatQ.mul alpha (suffixSumE e (v + 1)))) := by
          have h1 : RatQ.eqv (RatQ.mul alpha (suffixSumE e v))
              (RatQ.add (RatQ.mul alpha (e ⟨v, hvK⟩)) (RatQ.mul alpha (suffixSumE e (v + 1)))) :=
            RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl alpha) hev_step) (mul_add_eqv _ _ _)
          exact RatQ.le_antisymm_eqv
            ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm h1)))
            ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv h1))
        have hle1 : RatQ.le (RatQ.mul alpha (e ⟨v, hvK⟩))
            (RatQ.sub (RatQ.mul (ecOfNat (K - v)) (S v)) (RatQ.mul (ecOfNat (K - (v + 1))) (S (v + 1)))) :=
          le_congr (RatQ.eqv_symm hstep_phi) (RatQ.eqv_refl _)
            (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm hPhi_v)) (ecNegLeNeg hPhi_v1))
        have hId2 : RatQ.eqv
            (RatQ.sub (RatQ.mul (ecOfNat (K - v)) (S v)) (RatQ.mul (ecOfNat (K - (v + 1))) (S (v + 1))))
            (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')) := by
          have hKv1 : K - (v + 1) = K - 1 - v := by rw [Nat.sub_sub, Nat.add_comm]
          have hKv : K - v = 1 + (K - 1 - v) := by
            rw [← hKv1, Nat.add_comm]
            have h1 : (K - (v + 1)) + (v + 1) = K := Nat.sub_add_cancel hvK
            have h2 : ((K - (v + 1)) + 1) + v = K := by
              rw [Nat.add_assoc, Nat.add_comm 1 v, ← Nat.add_assoc]; exact h1
            exact Nat.sub_eq_of_eq_add h2.symm
          rw [hKv, hKv1]
          have h1 : RatQ.eqv (RatQ.mul (ecOfNat (1 + (K - 1 - v))) (S v))
              (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) (S v))) :=
            RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv 1 (K - 1 - v)) (RatQ.eqv_refl _))
              (RatQ.eqv_trans (add_mul_eqv RatQ.one _ _) (add_eqv_congr (one_mul_eqv _) (RatQ.eqv_refl _)))
          have hcomb : RatQ.eqv
              (RatQ.add (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g'))
                        (RatQ.mul (ecOfNat (K - 1 - v)) (S (v + 1))))
              (RatQ.mul (ecOfNat (1 + (K - 1 - v))) (S v)) := by
            refine RatQ.eqv_trans (add_assoc_eqv (S v) _ _) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl (S v)) ?_) (RatQ.eqv_symm h1)
            refine RatQ.eqv_trans (add_eqv_congr (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hcv_eq_g')) (RatQ.eqv_refl _)) ?_
            refine RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv (ecOfNat (K - 1 - v)) (RatQ.sub (S v) (S (v + 1))) (S (v + 1)))) ?_
            refine mul_eqv_congr (RatQ.eqv_refl _) ?_
            unfold RatQ.sub
            refine RatQ.eqv_trans (add_assoc_eqv (S v) (RatQ.neg (S (v + 1))) (S (v + 1))) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
              (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) (add_zero_eqv _)
          exact RatQ.le_antisymm_eqv
            ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hcomb)))
            ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hcomb))
        exact le_congr (RatQ.eqv_refl _) hId2 hle1
      have hB2 : RatQ.le (RatQ.mul alpha (e r')) (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')) :=
        RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (hOrd.2 ⟨v, hvK⟩ r' hvr') (ecLeOfLt hAlpha)) hB2_ev
      -- Bound 3: `S w - S v >= (v - w) * g'`
      have hB3 : RatQ.le (RatQ.mul (ecOfNat (v - w)) g') (RatQ.sub (S w) (S v)) :=
        le_congr (mul_eqv_congr (RatQ.eqv_refl _) hcv_eq_g') (RatQ.eqv_refl _)
          (convex_secant_ge_right_slope alpha e S hM w v hwv hvK)
      -- Combine: `alpha*(e_r - e_{r'}) >= (K-r)*g + (S w - S v) - (K-1-v)*g'`
      --          `>= (K-1-r)*g + g + (v-w)*g' - (K-1-v)*g'`
      --          `= (K-1-r)*(g - g') + g + (2*v - w - r)*g' >= (K-1-r)*(g - g')`!
      have hsub12 : RatQ.le
          (RatQ.sub (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w))
                    (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')))
          (RatQ.mul alpha (RatQ.sub (e r) (e r'))) :=
        le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (mul_sub_eqv alpha (e r) (e r')))
          (RatQ.add_le_add hB1 (ecNegLeNeg hB2))
      -- Prove `(K - 1 - r) * (g - g') + (S v + (K - 1 - v) * g') <= (K - r) * g + S w` directly!
      have hCore : RatQ.le
          (RatQ.add (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub g g'))
                    (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')))
          (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g) (S w)) := by
        -- Rewrite `S w >= S v + (v - w) * g'` via `hB3`
        have hSw_ge : RatQ.le (RatQ.add (S v) (RatQ.mul (ecOfNat (v - w)) g')) (S w) :=
          le_congr (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _) ((le_sub_iff_add_le _ _ _).mp hB3)
        -- Now prove LHS <= (K-r)*g + (S v + (v-w)*g') by exact integer coefficient identity!
        have hrv : r.val ≤ v := Nat.le_trans (Nat.le_of_lt hrw) hwv
        have hcoef : (K - 1 - v) + (2 * v - w - r.val) = (K - 1 - r.val) + (v - w) := by
          have h2v : 2 * v - w - r.val = (v - r.val) + (v - w) := by
            have h1 : (v - r.val) + (v - w) + (w + r.val) = 2 * v := by
              rw [Nat.two_mul]
              calc (v - r.val) + (v - w) + (w + r.val)
                  = ((v - r.val) + ((v - w) + w)) + r.val := by
                    rw [← Nat.add_assoc, Nat.add_assoc (v - r.val) (v - w) w]
                _ = ((v - r.val) + v) + r.val := by rw [Nat.sub_add_cancel hwv]
                _ = v + ((v - r.val) + r.val) := by rw [Nat.add_comm (v - r.val) v, Nat.add_assoc]
                _ = v + v := by rw [Nat.sub_add_cancel hrv]
            rw [Nat.sub_sub]
            exact Nat.sub_eq_of_eq_add h1.symm
          have hK1v : (K - 1 - v) + (v - r.val) = K - 1 - r.val := by
            have hv_le_K1 : v ≤ K - 1 := Nat.le_sub_of_add_le hvK
            have h1 : ((K - 1 - v) + (v - r.val)) + r.val = K - 1 := by
              rw [Nat.add_assoc, Nat.sub_add_cancel hrv, Nat.sub_add_cancel hv_le_K1]
            exact (Nat.sub_eq_of_eq_add h1.symm).symm
          rw [h2v, ← Nat.add_assoc, hK1v]
        have hKr_eq : (K - 1 - r.val) + 1 = K - r.val := by
          have hr1_le : r.val + 1 ≤ K := r.isLt
          have h1 : (K - (r.val + 1)) + (r.val + 1) = K := Nat.sub_add_cancel hr1_le
          have h2 : ((K - (r.val + 1)) + 1) + r.val = K := by
            rw [Nat.add_assoc, Nat.add_comm 1 r.val, ← Nat.add_assoc]; exact h1
          have h3 : K - 1 - r.val = K - (r.val + 1) := by rw [Nat.sub_sub, Nat.add_comm]
          rw [h3]
          exact (Nat.sub_eq_of_eq_add h2.symm).symm
        have hnonneg_extra : RatQ.le RatQ.zero (RatQ.add g (RatQ.mul (ecOfNat (2 * v - w - r.val)) g')) :=
          le_congr (add_zero_eqv RatQ.zero) (RatQ.eqv_refl _)
            (RatQ.add_le_add hg_nn (RatQ.mul_nonneg (ecOfNat_nonneg _) hg'_nn))
        -- Exact algebraic identity:
        -- `((K-1-r)*g + (K-1-v)*g') + (g + (2v-w-r)*g') = (K-r)*g + ((K-1-r)*g' + (v-w)*g')`
        -- Therefore `(K-1-r)*(g - g') + (S v + (K-1-v)*g') + (g + (2v-w-r)*g') = (K-r)*g + (S v + (v-w)*g')`!
        have hAlg : RatQ.eqv
            (RatQ.add
              (RatQ.add (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub g g'))
                        (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')))
              (RatQ.add g (RatQ.mul (ecOfNat (2 * v - w - r.val)) g')))
            (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g)
                      (RatQ.add (S v) (RatQ.mul (ecOfNat (v - w)) g'))) := by
          -- Both sides equal `(K-r)*g + S v + (v-w)*g'` after cancelling `(K-1-r)*g'`!
          -- Check by expanding `(K-1-r)*(g - g') = (K-1-r)*g - (K-1-r)*g'` and grouping `(g)` and `(g')`:
          let a := RatQ.mul (ecOfNat (K - 1 - r.val)) g
          let b := RatQ.mul (ecOfNat (K - 1 - r.val)) g'
          let c1 := RatQ.mul (ecOfNat (K - 1 - v)) g'
          let c2 := RatQ.mul (ecOfNat (2 * v - w - r.val)) g'
          let c3 := RatQ.mul (ecOfNat (v - w)) g'
          have hc_eq : RatQ.eqv (RatQ.add c1 c2) (RatQ.add b c3) := by
            refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv _ _ g')) ?_
            refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv _ _)) (RatQ.eqv_refl g')) ?_
            rw [hcoef]
            exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv _ _) (RatQ.eqv_refl g')) (add_mul_eqv _ _ g')
          have ha_eq : RatQ.eqv (RatQ.add a g) (RatQ.mul (ecOfNat (K - r.val)) g) := by
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl a) (RatQ.eqv_symm (one_mul_eqv g))) ?_
            refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv _ RatQ.one g)) ?_
            refine mul_eqv_congr ?_ (RatQ.eqv_refl g)
            rw [← hKr_eq]
            exact RatQ.eqv_symm (ecOfNat_add_eqv _ 1)
          -- Now purely rearrange finite sum `((a - b) + (Sv + c1)) + (g + c2) = (a + g) + (Sv + c3)`:
          have hrearr : ∀ (x y z u w1 w2 w3 : RatQ),
              RatQ.eqv (RatQ.add u w2) (RatQ.add y w3) →
              RatQ.eqv (RatQ.add (RatQ.add (RatQ.sub x y) (RatQ.add z u)) (RatQ.add w1 w2))
                       (RatQ.add (RatQ.add x w1) (RatQ.add z w3)) := by
            intro x y z u w1 w2 w3 huw
            -- Push `-y` next to `u + w2 = y + w3`
            have hstep1 : RatQ.eqv
                (RatQ.add (RatQ.add (RatQ.sub x y) (RatQ.add z u)) (RatQ.add w1 w2))
                (RatQ.add (RatQ.add x w1) (RatQ.add z (RatQ.add (RatQ.neg y) (RatQ.add u w2)))) := by
              -- Use `sub_eqv_zero_iff` / `add_assoc_eqv` / `add_comm_eqv` cleanly in 4 small steps
              have hswap4 : ∀ p q s t : RatQ,
                  RatQ.eqv (RatQ.add (RatQ.add p q) (RatQ.add s t))
                           (RatQ.add (RatQ.add p s) (RatQ.add q t)) := by
                intro p q s t
                refine RatQ.eqv_trans (add_assoc_eqv p q (RatQ.add s t)) ?_
                refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl p)
                  (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv q s t))
                    (RatQ.eqv_trans (add_eqv_congr (RatQ.add_comm_eqv q s) (RatQ.eqv_refl t))
                      (add_assoc_eqv s q t)))) ?_
                exact RatQ.eqv_symm (add_assoc_eqv p s (RatQ.add q t))
              unfold RatQ.sub
              refine RatQ.eqv_trans (hswap4 (RatQ.add x (RatQ.neg y)) (RatQ.add z u) w1 w2) ?_
              refine RatQ.eqv_trans (add_eqv_congr
                (RatQ.eqv_trans (add_assoc_eqv x (RatQ.neg y) w1)
                  (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl x) (RatQ.add_comm_eqv (RatQ.neg y) w1))
                    (RatQ.eqv_symm (add_assoc_eqv x w1 (RatQ.neg y)))))
                (add_assoc_eqv z u w2)) ?_
              refine RatQ.eqv_trans (add_assoc_eqv (RatQ.add x w1) (RatQ.neg y) (RatQ.add z (RatQ.add u w2))) ?_
              refine add_eqv_congr (RatQ.eqv_refl _) ?_
              refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg y) z (RatQ.add u w2))) ?_
              refine RatQ.eqv_trans (add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg y) z) (RatQ.eqv_refl _)) ?_
              exact add_assoc_eqv z (RatQ.neg y) (RatQ.add u w2)
            refine RatQ.eqv_trans hstep1 (add_eqv_congr (RatQ.eqv_refl _) (add_eqv_congr (RatQ.eqv_refl z) ?_))
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) huw) ?_
            refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg y) y w3)) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv y)) (RatQ.eqv_refl w3)) ?_
            exact zero_add_eqv w3
          refine RatQ.eqv_trans (add_eqv_congr (add_eqv_congr (mul_sub_eqv _ g g') (RatQ.eqv_refl _)) (RatQ.eqv_refl _)) ?_
          exact RatQ.eqv_trans (hrearr a b (S v) c1 g c2 c3 hc_eq) (add_eqv_congr ha_eq (RatQ.eqv_refl _))
        have hle_mid : RatQ.le
            (RatQ.add (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub g g'))
                      (RatQ.add (S v) (RatQ.mul (ecOfNat (K - 1 - v)) g')))
            (RatQ.add (RatQ.mul (ecOfNat (K - r.val)) g)
                      (RatQ.add (S v) (RatQ.mul (ecOfNat (v - w)) g'))) :=
          le_congr (add_zero_eqv _) hAlg (RatQ.add_le_add (RatQ.le_refl _) hnonneg_extra)
        exact RatQ.le_trans hle_mid (RatQ.add_le_add (RatQ.le_refl _) hSw_ge)
      exact RatQ.le_trans ((le_sub_iff_add_le _ _ _).mpr hCore) hsub12

/-- Binary indicator bit `1` if `q == 1`, else `0`. -/
private def indBit (q : RatQ) : Nat :=
  if RatQ.beqRat q RatQ.one then 1 else 0

private theorem indBit_zero : indBit RatQ.zero = 0 := by decide
private theorem indBit_one : indBit RatQ.one = 1 := by decide
private theorem indBit_le_one (q : RatQ) : indBit q ≤ 1 := by
  unfold indBit; split <;> decide

/-- Count of indices `i < m` where `ind i = 1` (for exchange induction). -/
private def indPrefixCount {K : Nat} (ind : Fin K → RatQ) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    (if h : m < K then indBit (ind ⟨m, h⟩) else 0) + indPrefixCount ind m

/-- Total count of `1`s in a binary indicator `ind : Fin K → RatQ`. -/
private def indCount {K : Nat} (ind : Fin K → RatQ) : Nat :=
  indPrefixCount ind K

private theorem indPrefixCount_mono {K : Nat} (ind : Fin K → RatQ) :
    ∀ (a b : Nat), a ≤ b → indPrefixCount ind a ≤ indPrefixCount ind b := by
  intro a b hab
  induction b with
  | zero => have ha0 : a = 0 := Nat.le_zero.mp hab; rw [ha0]; exact Nat.le_refl 0
  | succ t iht =>
    cases Nat.lt_or_eq_of_le hab with
    | inr heq => rw [heq]; exact Nat.le_refl _
    | inl hlt =>
      have hprev := iht (Nat.le_of_lt_succ hlt)
      show indPrefixCount ind a ≤ (if h : t < K then indBit (ind ⟨t, h⟩) else 0) + indPrefixCount ind t
      exact Nat.le_trans hprev (Nat.le_add_left _ _)

private theorem indPrefixCount_step_le {K : Nat} (ind : Fin K → RatQ) :
    ∀ (a b : Nat), a ≤ b → indPrefixCount ind b - indPrefixCount ind a ≤ b - a := by
  intro a b hab
  induction b with
  | zero => have ha0 : a = 0 := Nat.le_zero.mp hab; rw [ha0]; exact Nat.le_refl 0
  | succ q ihq =>
    cases Nat.lt_or_eq_of_le hab with
    | inr h => rw [h, Nat.sub_self]; exact Nat.zero_le _
    | inl h =>
      have haq : a ≤ q := Nat.le_of_lt_succ h
      have hprev := ihq haq
      have hmono := indPrefixCount_mono ind a q haq
      show (if h : q < K then indBit (ind ⟨q, h⟩) else 0) + indPrefixCount ind q - indPrefixCount ind a ≤
           q + 1 - a
      have hrhs : q + 1 - a = 1 + (q - a) := by rw [Nat.succ_sub haq, Nat.add_comm]
      rw [hrhs, Nat.add_sub_assoc hmono]
      split
      · next hq => exact Nat.add_le_add (indBit_le_one (ind ⟨q, hq⟩)) hprev
      · exact Nat.add_le_add (Nat.zero_le 1) hprev

private theorem indPrefixCount_le_self {K : Nat} (ind : Fin K → RatQ) (n : Nat) :
    indPrefixCount ind n ≤ n := by
  have h := indPrefixCount_step_le ind 0 n (Nat.zero_le n)
  exact Nat.le_trans h (Nat.le_refl n)

private theorem sumFinRatQ_ind_eqv_count {K : Nat} (ind : Fin K → RatQ)
    (hBin : ∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) :
    RatQ.eqv (sumFinRatQ ind) (ecOfNat (indCount ind)) := by
  unfold indCount
  have hgen : ∀ (n : Nat) (hn : n ≤ K),
      RatQ.eqv (sumFinRatQ (fun i : Fin n => ind ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩))
               (ecOfNat (indPrefixCount ind n)) := by
    intro n
    induction n with
    | zero => intro _; exact RatQ.eqv_refl RatQ.zero
    | succ m ih =>
      intro hn
      have hmLtK : m < K := hn
      have hprev := ih (Nat.le_of_lt hmLtK)
      unfold indPrefixCount
      rw [ecDitePos hmLtK]
      cases hBin ⟨m, hmLtK⟩ with
      | inl hz =>
        have hlast : RatQ.eqv (ind ⟨m, hmLtK⟩) RatQ.zero := by rw [hz]; exact RatQ.eqv_refl _
        rw [hz, indBit_zero, Nat.zero_add]
        exact RatQ.eqv_trans (add_eqv_congr hprev hlast) (add_zero_eqv _)
      | inr ho =>
        have hlast : RatQ.eqv (ind ⟨m, hmLtK⟩) RatQ.one := by rw [ho]; exact RatQ.eqv_refl _
        rw [ho, indBit_one]
        refine RatQ.eqv_trans (add_eqv_congr hprev hlast) ?_
        refine RatQ.eqv_trans (RatQ.add_comm_eqv _ _) ?_
        exact RatQ.eqv_symm (ecOfNat_add_eqv 1 _)
  exact hgen K (Nat.le_refl K)

private theorem exists_one_in_prefix {K : Nat} (ind : Fin K → RatQ)
    (hBin : ∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) :
    ∀ (m : Nat), m ≤ K → 0 < indPrefixCount ind m → ∃ i : Fin K, i.val < m ∧ ind i = RatQ.one := by
  intro m
  induction m with
  | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro hle hpos
    have hkLtK : k < K := hle
    unfold indPrefixCount at hpos
    rw [ecDitePos hkLtK] at hpos
    cases hBin ⟨k, hkLtK⟩ with
    | inr ho => exact ⟨⟨k, hkLtK⟩, Nat.lt_succ_self k, ho⟩
    | inl hz =>
      rw [hz, indBit_zero, Nat.zero_add] at hpos
      rcases ih (Nat.le_of_lt hkLtK) hpos with ⟨i, hi, hio⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hio⟩

private theorem exists_zero_in_suffix {K : Nat} (ind : Fin K → RatQ)
    (hBin : ∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) :
    ∀ (m : Nat), m ≤ K → indPrefixCount ind K - indPrefixCount ind m < K - m →
      ∃ j : Fin K, m ≤ j.val ∧ ind j = RatQ.zero := by
  intro m hm hlt
  have hgo : ∀ (n : Nat), m ≤ n → n ≤ K →
      indPrefixCount ind n - indPrefixCount ind m < n - m →
      ∃ j : Fin K, m ≤ j.val ∧ j.val < n ∧ ind j = RatQ.zero := by
    intro n
    induction n with
    | zero => intro _ _ h; rw [Nat.zero_sub] at h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro hmk hkK hlt'
      cases Nat.lt_or_eq_of_le hmk with
      | inr heq =>
        rw [heq, Nat.sub_self, Nat.sub_self] at hlt'
        exact False.elim (Nat.not_lt_zero _ hlt')
      | inl hlt_mk =>
        have hle_mk : m ≤ k := Nat.le_of_lt_succ hlt_mk
        have hkLtK : k < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkK
        cases hBin ⟨k, hkLtK⟩ with
        | inl hz => exact ⟨⟨k, hkLtK⟩, hle_mk, Nat.lt_succ_self k, hz⟩
        | inr ho =>
          have hstep : indPrefixCount ind (k + 1) = 1 + indPrefixCount ind k := by
            show (if h : k < K then indBit (ind ⟨k, h⟩) else 0) + indPrefixCount ind k = 1 + indPrefixCount ind k
            rw [ecDitePos hkLtK, ho, indBit_one]
          rw [hstep] at hlt'
          have hge := indPrefixCount_mono ind m k hle_mk
          rw [Nat.add_sub_assoc hge, Nat.succ_sub hle_mk, Nat.add_comm 1 _] at hlt'
          rcases ih hle_mk (Nat.le_of_lt hkLtK) (Nat.lt_of_add_lt_add_right hlt') with ⟨j, hj1, hj2, hjz⟩
          exact ⟨j, hj1, Nat.lt_succ_of_lt hj2, hjz⟩
  rcases hgo K hm (Nat.le_refl K) hlt with ⟨j, hj1, _, hjz⟩
  exact ⟨j, hj1, hjz⟩

/-- Proposition 4.2(i) (Discharging Tier-1 `RcebhSubsetValidSpec` for Arbitrary `K : Nat`!):
    The charges `c_r = S_r - S_{r+1}` of any greatest convex minorant `S` satisfy ALL `2^K - 1`
    nonempty subset constraints `|T| * sum_{j in T} c_j <= alpha * sum_{j in T} e_j` (Eq. 4.7). -/
theorem prop42_rcebh_all_subsets_valid {K : Nat} (alpha : RatQ) (hAlpha : RatQ.lt RatQ.zero alpha)
    (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) :
    RcebhSubsetValidSpec (fun r : Fin K => RatQ.sub (S r.val) (S (r.val + 1))) e alpha := by
  let c : Fin K → RatQ := fun r => RatQ.sub (S r.val) (S (r.val + 1))
  have hswap : ∀ (out : Nat) (ind : Fin K → RatQ),
      (∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) →
      0 < indCount ind →
      indPrefixCount ind (K - indCount ind) ≤ out →
      RatQ.le
        (RatQ.mul (ecOfNat (indCount ind)) (sumFinRatQ (fun i => RatQ.mul (ind i) (c i))))
        (RatQ.mul alpha (sumFinRatQ (fun i => RatQ.mul (ind i) (e i)))) := by
    intro out
    induction out with
    | zero =>
      intro ind hBin htPos hOut0
      let t := indCount ind
      have htLeK : t ≤ K := indPrefixCount_le_self ind K
      have hOutEq0 : indPrefixCount ind (K - t) = 0 := Nat.le_zero.mp hOut0
      have hlow_zero : ∀ i : Fin K, i.val < K - t → ind i = RatQ.zero := by
        intro i hi
        cases hBin i with
        | inl hz => exact hz
        | inr ho =>
          have hge1 : ∀ n, n ≤ K → i.val < n → 1 ≤ indPrefixCount ind n := by
            intro n
            induction n with
            | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
            | succ m ihm =>
              intro hmK hlt
              unfold indPrefixCount
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
              | inl h => exact Nat.le_trans (ihm (Nat.le_of_lt hmK) h) (Nat.le_add_left _ _)
              | inr heq =>
                have hmLtK : m < K := hmK
                rw [ecDitePos hmLtK]
                have hi_eq : (⟨m, hmLtK⟩ : Fin K) = i := Fin.ext heq.symm
                rw [hi_eq, ho, indBit_one]
                exact Nat.le_add_right 1 _
          have h1 := hge1 (K - t) (Nat.sub_le K t) hi
          rw [hOutEq0] at h1
          exact False.elim (Nat.not_succ_le_zero 0 h1)
      have hhi_one : ∀ i : Fin K, K - t ≤ i.val → ind i = RatQ.one := by
        intro i hi
        cases hBin i with
        | inr ho => exact ho
        | inl hz =>
          have hcnt_le : ∀ n, K - t ≤ n → n ≤ K → i.val < n →
              indPrefixCount ind n - indPrefixCount ind (K - t) < n - (K - t) := by
            intro n
            induction n with
            | zero => intro _ _ h; exact False.elim (Nat.not_lt_zero _ h)
            | succ m ihm =>
              intro hm1 hm2 him
              have hmLtK : m < K := hm2
              show (if h : m < K then indBit (ind ⟨m, h⟩) else 0) + indPrefixCount ind m - indPrefixCount ind (K - t) <
                   m + 1 - (K - t)
              rw [ecDitePos hmLtK]
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ him) with
              | inl hlt =>
                have hkt_le_m : K - t ≤ m := Nat.le_trans hi (Nat.le_of_lt hlt)
                have hprev := ihm hkt_le_m (Nat.le_of_lt hmLtK) hlt
                have hle1 := indBit_le_one (ind ⟨m, hmLtK⟩)
                have hmono := indPrefixCount_mono ind (K - t) m hkt_le_m
                rw [Nat.add_sub_assoc hmono, Nat.succ_sub hkt_le_m, Nat.succ_eq_add_one, Nat.add_comm (m - (K - t)) 1]
                exact Nat.add_lt_add_of_le_of_lt hle1 hprev
              | inr heq =>
                have hkt_le_m : K - t ≤ m := heq ▸ hi
                have hi_eq : (⟨m, hmLtK⟩ : Fin K) = i := Fin.ext heq.symm
                rw [hi_eq, hz, indBit_zero, Nat.zero_add, Nat.succ_sub hkt_le_m]
                exact Nat.lt_succ_of_le (indPrefixCount_step_le ind (K - t) m hkt_le_m)
          have hbad := hcnt_le K (Nat.sub_le K t) (Nat.le_refl K) i.isLt
          have ht_def : indPrefixCount ind K = t := rfl
          rw [ht_def, hOutEq0, Nat.sub_zero, Nat.sub_sub_self htLeK] at hbad
          exact False.elim (Nat.lt_irrefl t hbad)
      have hc_sum : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (ind i) (c i))) (S (K - t)) := by
        have h1 : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (ind i) (c i)))
            (sumFinRatQ (fun i : Fin K => if K - t ≤ i.val then RatQ.sub (S i.val) (S (i.val + 1)) else RatQ.zero)) := by
          refine sumFinRatQ_eqv_congr (fun i => ?_)
          cases Decidable.em (K - t ≤ i.val) with
          | inl h => rw [ecItePos h, hhi_one i h]; exact one_mul_eqv _
          | inr h => rw [ecIteNeg h, hlow_zero i (Nat.lt_of_not_ge h)]; exact zero_mul_eqv _
        exact RatQ.eqv_trans h1 (sumFinRatQ_telescope K S hM.at_end (K - t) (Nat.sub_le K t))
      have he_sum : RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (ind i) (e i))) (suffixSumE e (K - t)) := by
        unfold suffixSumE
        refine sumFinRatQ_eqv_congr (fun i => ?_)
        cases Decidable.em (K - t ≤ i.val) with
        | inl h => rw [ecItePos h, hhi_one i h]; exact one_mul_eqv _
        | inr h => rw [ecIteNeg h, hlow_zero i (Nat.lt_of_not_ge h)]; exact zero_mul_eqv _
      have hkt : K - (K - t) = t := Nat.sub_sub_self htLeK
      have hmin := minorant_scaled_le_phi alpha e S hM (K - t) (Nat.sub_le K t)
      rw [hkt] at hmin
      exact le_congr (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hc_sum))
        (mul_eqv_congr (RatQ.eqv_refl alpha) (RatQ.eqv_symm he_sum)) hmin
    | succ out' ih =>
      intro ind hBin htPos hOutLe
      let t := indCount ind
      have htLeK : t ≤ K := indPrefixCount_le_self ind K
      cases Nat.eq_zero_or_pos (indPrefixCount ind (K - t)) with
      | inl h0 => exact ih ind hBin htPos (by rw [show indPrefixCount ind (K - indCount ind) = 0 from h0]; exact Nat.zero_le out')
      | inr hpos =>
        rcases exists_one_in_prefix ind hBin (K - t) (Nat.sub_le K t) hpos with ⟨r, hr_lt, hr_one⟩
        have ht_def : indPrefixCount ind K = t := rfl
        have hpos_t : 0 < indPrefixCount ind (K - t) := hpos
        have hlt_suf : indPrefixCount ind K - indPrefixCount ind (K - t) < K - (K - t) := by
          rw [ht_def, Nat.sub_sub_self htLeK]
          have hpos_le : 0 < indPrefixCount ind (K - t) := hpos_t
          exact Nat.sub_lt htPos hpos_le
        rcases exists_zero_in_suffix ind hBin (K - t) (Nat.sub_le K t) hlt_suf with ⟨r', hr'_ge, hr'_zero⟩
        have hrr' : r.val < r'.val := Nat.lt_of_lt_of_le hr_lt hr'_ge
        let ind' : Fin K → RatQ := fun i =>
          if i = r then RatQ.zero else if i = r' then RatQ.one else ind i
        have hBin' : ∀ i : Fin K, ind' i = RatQ.zero ∨ ind' i = RatQ.one := by
          intro i; unfold ind'
          cases Decidable.em (i = r) with
          | inl h => rw [ecItePos h]; exact Or.inl rfl
          | inr h =>
            rw [ecIteNeg h]
            cases Decidable.em (i = r') with
            | inl h2 => rw [ecItePos h2]; exact Or.inr rfl
            | inr h2 => rw [ecIteNeg h2]; exact hBin i
        have hpref_diff : ∀ n, n ≤ K →
            indPrefixCount ind' n + (if r.val < n then 1 else 0) =
            indPrefixCount ind n + (if r'.val < n then 1 else 0) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            have hmLtK : m < K := hm
            have hprev := ihm (Nat.le_of_lt hmLtK)
            unfold indPrefixCount
            rw [ecDitePos hmLtK, ecDitePos hmLtK]
            let cur : Fin K := ⟨m, hmLtK⟩
            cases Decidable.em (cur = r) with
            | inl hmr =>
              have hval : m = r.val := congrArg Fin.val hmr
              have hi1 : ind' cur = RatQ.zero := by unfold ind'; rw [ecItePos hmr]
              have hi2 : ind cur = RatQ.one := hmr ▸ hr_one
              show indBit (ind' cur) + indPrefixCount ind' m + (if r.val < m + 1 then 1 else 0) =
                   indBit (ind cur) + indPrefixCount ind m + (if r'.val < m + 1 then 1 else 0)
              rw [hi1, hi2, indBit_zero, indBit_one]
              have h1 : ¬ (r.val < m) := hval ▸ Nat.lt_irrefl r.val
              have h2 : r.val < m + 1 := hval ▸ Nat.lt_succ_self r.val
              have h3 : ¬ (r'.val < m) := Nat.not_lt_of_ge (Nat.le_of_lt (hval.symm ▸ hrr'))
              have h4 : ¬ (r'.val < m + 1) := Nat.not_lt_of_ge (hval.symm ▸ hrr')
              rw [ecIteNeg h1, ecIteNeg h3, Nat.add_zero, Nat.add_zero] at hprev
              rw [ecItePos h2, ecIteNeg h4, Nat.zero_add, Nat.add_zero, hprev, Nat.add_comm]
              exact (Nat.add_zero _).symm
            | inr hmr =>
              cases Decidable.em (cur = r') with
              | inl hmr' =>
                have hval : m = r'.val := congrArg Fin.val hmr'
                have hi1 : ind' cur = RatQ.one := by unfold ind'; rw [ecIteNeg hmr, ecItePos hmr']
                have hi2 : ind cur = RatQ.zero := hmr' ▸ hr'_zero
                show indBit (ind' cur) + indPrefixCount ind' m + (if r.val < m + 1 then 1 else 0) =
                     indBit (ind cur) + indPrefixCount ind m + (if r'.val < m + 1 then 1 else 0)
                rw [hi1, hi2, indBit_zero, indBit_one]
                have h1 : r.val < m := hval.symm ▸ hrr'
                have h2 : r.val < m + 1 := Nat.lt_succ_of_lt h1
                have h3 : ¬ (r'.val < m) := hval ▸ Nat.lt_irrefl r'.val
                have h4 : r'.val < m + 1 := hval ▸ Nat.lt_succ_self r'.val
                rw [ecItePos h1, ecIteNeg h3, Nat.add_zero] at hprev
                rw [ecItePos h2, ecItePos h4, Nat.zero_add, Nat.add_assoc 1, hprev, Nat.add_comm 1]
              | inr hmr' =>
                have hi_eq : ind' cur = ind cur := by unfold ind'; rw [ecIteNeg hmr, ecIteNeg hmr']
                show indBit (ind' cur) + indPrefixCount ind' m + (if r.val < m + 1 then 1 else 0) =
                     indBit (ind cur) + indPrefixCount ind m + (if r'.val < m + 1 then 1 else 0)
                rw [hi_eq]
                have hrm : m ≠ r.val := fun h => hmr (Fin.ext h)
                have hr'm : m ≠ r'.val := fun h => hmr' (Fin.ext h)
                have h1 : (r.val < m + 1) ↔ (r.val < m) :=
                  ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hrm), Nat.lt_succ_of_lt⟩
                have h2 : (r'.val < m + 1) ↔ (r'.val < m) :=
                  ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hr'm), Nat.lt_succ_of_lt⟩
                have hite1 : (if r.val < m + 1 then 1 else 0) = (if r.val < m then 1 else 0) := by
                  cases Decidable.em (r.val < m) with
                  | inl hr1 => rw [ecItePos hr1, ecItePos (h1.mpr hr1)]
                  | inr hr1 => rw [ecIteNeg hr1, ecIteNeg (fun c => hr1 (h1.mp c))]
                have hite2 : (if r'.val < m + 1 then 1 else 0) = (if r'.val < m then 1 else 0) := by
                  cases Decidable.em (r'.val < m) with
                  | inl hr2 => rw [ecItePos hr2, ecItePos (h2.mpr hr2)]
                  | inr hr2 => rw [ecIteNeg hr2, ecIteNeg (fun c => hr2 (h2.mp c))]
                rw [hite1, hite2, Nat.add_assoc, Nat.add_assoc, hprev]
        have ht'_eq : indCount ind' = t := by
          have hK_eq := hpref_diff K (Nat.le_refl K)
          rw [ecItePos r.isLt, ecItePos r'.isLt] at hK_eq
          exact Nat.add_right_cancel hK_eq
        have hOut'_le : indPrefixCount ind' (K - indCount ind') ≤ out' := by
          rw [ht'_eq]
          have hKt := hpref_diff (K - t) (Nat.sub_le K t)
          rw [ecItePos hr_lt, ecIteNeg (Nat.not_lt_of_ge hr'_ge), Nat.add_zero] at hKt
          have hle_t : indPrefixCount ind' (K - t) + 1 ≤ out' + 1 := hKt ▸ hOutLe
          exact Nat.le_of_succ_le_succ hle_t
        -- Apply IH to `ind'`!
        have hIH := ih ind' hBin' (ht'_eq ▸ htPos) hOut'_le
        rw [ht'_eq] at hIH
        -- Relate sums over `ind` and `ind'`: `sum(ind * f) + f r' = sum(ind' * f) + f r`
        have hsum_swap : ∀ (f : Fin K → RatQ),
            RatQ.eqv (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind i) (f i))) (f r'))
                     (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind' i) (f i))) (f r)) := by
          intro f
          -- Prove `sum (ind * f) - sum (ind' * f) = f r - f r'` by splitting `sum (fun i => (ind i - ind' i) * f i)`
          have hgen : ∀ (n : Nat) (hn : n ≤ K),
              RatQ.eqv
                (RatQ.add (sumFinRatQ (fun i : Fin n => RatQ.mul (ind ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩)))
                          (if r'.val < n then f r' else RatQ.zero))
                (RatQ.add (sumFinRatQ (fun i : Fin n => RatQ.mul (ind' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩)))
                          (if r.val < n then f r else RatQ.zero)) := by
            intro n
            induction n with
            | zero => intro _; exact RatQ.eqv_refl _
            | succ m ihm =>
              intro hm
              have hmLtK : m < K := hm
              have hprev := ihm (Nat.le_of_lt hmLtK)
              let cur : Fin K := ⟨m, hmLtK⟩
              cases Decidable.em (cur = r) with
              | inl hmr =>
                have hval : m = r.val := congrArg Fin.val hmr
                have h1 : ¬ (r.val < m) := hval ▸ Nat.lt_irrefl r.val
                have h2 : r.val < m + 1 := hval ▸ Nat.lt_succ_self r.val
                have h3 : ¬ (r'.val < m) := Nat.not_lt_of_ge (Nat.le_of_lt (hval.symm ▸ hrr'))
                have h4 : ¬ (r'.val < m + 1) := Nat.not_lt_of_ge (hval.symm ▸ hrr')
                rw [ecIteNeg h1, ecIteNeg h3] at hprev
                rw [ecItePos h2, ecIteNeg h4]
                have hi1 : ind cur = RatQ.one := hmr ▸ hr_one
                have hi2 : ind' cur = RatQ.zero := by unfold ind'; rw [ecItePos hmr]
                have hcur_f : f cur = f r := congrArg f hmr
                -- `(s + 1*f r) + 0 = (s' + 0) + f r`
                have hprev0 : RatQ.eqv
                    (sumFinRatQ (fun i : Fin m => RatQ.mul (ind ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩)))
                    (sumFinRatQ (fun i : Fin m => RatQ.mul (ind' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩))) :=
                  RatQ.eqv_trans (RatQ.eqv_symm (add_zero_eqv _)) (RatQ.eqv_trans hprev (add_zero_eqv _))
                show RatQ.eqv
                  (RatQ.add (RatQ.add _ (RatQ.mul (ind cur) (f cur))) RatQ.zero)
                  (RatQ.add (RatQ.add _ (RatQ.mul (ind' cur) (f cur))) (f r))
                rw [hi1, hi2, hcur_f]
                refine RatQ.eqv_trans (add_zero_eqv _) ?_
                refine RatQ.eqv_trans (add_eqv_congr hprev0 (one_mul_eqv (f r))) ?_
                exact add_eqv_congr (RatQ.eqv_symm (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (zero_mul_eqv _)) (add_zero_eqv _))) (RatQ.eqv_refl _)
              | inr hmr =>
                cases Decidable.em (cur = r') with
                | inl hmr' =>
                  have hval : m = r'.val := congrArg Fin.val hmr'
                  have h1 : r.val < m := hval.symm ▸ hrr'
                  have h2 : r.val < m + 1 := Nat.lt_succ_of_lt h1
                  have h3 : ¬ (r'.val < m) := hval ▸ Nat.lt_irrefl r'.val
                  have h4 : r'.val < m + 1 := hval ▸ Nat.lt_succ_self r'.val
                  rw [ecItePos h1, ecIteNeg h3] at hprev
                  rw [ecItePos h2, ecItePos h4]
                  have hi1 : ind cur = RatQ.zero := hmr' ▸ hr'_zero
                  have hi2 : ind' cur = RatQ.one := by unfold ind'; rw [ecIteNeg hmr, ecItePos hmr']
                  have hcur_f : f cur = f r' := congrArg f hmr'
                  show RatQ.eqv
                    (RatQ.add (RatQ.add _ (RatQ.mul (ind cur) (f cur))) (f r'))
                    (RatQ.add (RatQ.add _ (RatQ.mul (ind' cur) (f cur))) (f r))
                  rw [hi1, hi2, hcur_f]
                  have hprev0 : RatQ.eqv
                      (sumFinRatQ (fun i : Fin m => RatQ.mul (ind ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩)))
                      (RatQ.add (sumFinRatQ (fun i : Fin m => RatQ.mul (ind' ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩) (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hmLtK)⟩))) (f r)) :=
                    RatQ.eqv_trans (RatQ.eqv_symm (add_zero_eqv _)) hprev
                  refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (add_eqv_congr hprev0 (zero_mul_eqv _)) (add_zero_eqv _)) (RatQ.eqv_refl _)) ?_
                  refine RatQ.eqv_trans (add_assoc_eqv _ (f r) (f r')) ?_
                  refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv (f r) (f r'))) ?_
                  refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv _ (f r') (f r))) ?_
                  exact add_eqv_congr (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (one_mul_eqv _))) (RatQ.eqv_refl _)
                | inr hmr' =>
                  have hi_eq : ind' cur = ind cur := by unfold ind'; rw [ecIteNeg hmr, ecIteNeg hmr']
                  have hrm : m ≠ r.val := fun h => hmr (Fin.ext h)
                  have hr'm : m ≠ r'.val := fun h => hmr' (Fin.ext h)
                  have h1 : (r.val < m + 1) ↔ (r.val < m) :=
                    ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hrm), Nat.lt_succ_of_lt⟩
                  have h2 : (r'.val < m + 1) ↔ (r'.val < m) :=
                    ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hr'm), Nat.lt_succ_of_lt⟩
                  have hswap3 : ∀ p q x : RatQ,
                      RatQ.eqv (RatQ.add (RatQ.add p x) q) (RatQ.add (RatQ.add p q) x) := by
                    intro p q x
                    exact RatQ.eqv_trans (add_assoc_eqv p x q)
                      (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl p) (RatQ.add_comm_eqv x q))
                        (RatQ.eqv_symm (add_assoc_eqv p q x)))
                  have hite_r : (if r.val < m + 1 then f r else RatQ.zero) = (if r.val < m then f r else RatQ.zero) := by
                    cases Decidable.em (r.val < m) with
                    | inl h => rw [ecItePos h, ecItePos (h1.mpr h)]
                    | inr h => rw [ecIteNeg h, ecIteNeg (fun c => h (h1.mp c))]
                  have hite_r' : (if r'.val < m + 1 then f r' else RatQ.zero) = (if r'.val < m then f r' else RatQ.zero) := by
                    cases Decidable.em (r'.val < m) with
                    | inl h => rw [ecItePos h, ecItePos (h2.mpr h)]
                    | inr h => rw [ecIteNeg h, ecIteNeg (fun c => h (h2.mp c))]
                  show RatQ.eqv
                    (RatQ.add (RatQ.add _ (RatQ.mul (ind cur) (f cur))) (if r'.val < m + 1 then f r' else RatQ.zero))
                    (RatQ.add (RatQ.add _ (RatQ.mul (ind' cur) (f cur))) (if r.val < m + 1 then f r else RatQ.zero))
                  rw [hite_r, hite_r', hi_eq]
                  exact RatQ.eqv_trans (hswap3 _ _ _)
                    (RatQ.eqv_trans (add_eqv_congr hprev (RatQ.eqv_refl _)) (RatQ.eqv_symm (hswap3 _ _ _)))
          have hK_res := hgen K (Nat.le_refl K)
          rw [ecItePos r.isLt, ecItePos r'.isLt] at hK_res
          exact hK_res
        -- Now apply Lemma C.6: `t * (c r - c r') <= (K - 1 - r) * (c r - c r') <= alpha * (e r - e r')`!
        have hC6 := lemC6_slope_difference_bound alpha hAlpha e hOrd S hM r r' hrr'
        have hc_ge : RatQ.le (c r') (c r) := by
          have hidx : r.val + (r'.val - r.val) = r'.val := Nat.add_sub_of_le (Nat.le_of_lt hrr')
          have h := lemC4_slopes_antitone_trans alpha e S hM (r'.val - r.val) r.val (hidx.symm ▸ r'.isLt)
          rw [hidx] at h; exact h
        have ht_le_Kmr : t ≤ K - 1 - r.val := by
          have h1 : t + r.val + 1 ≤ K := by
            have hle : r.val + 1 ≤ K - t := hr_lt
            have h2 := Nat.add_le_add_left hle t
            rw [Nat.add_sub_of_le htLeK, ← Nat.add_assoc] at h2
            exact h2
          rw [Nat.sub_sub, Nat.add_comm 1 r.val]
          exact Nat.le_sub_of_add_le h1
        have hstep_t : RatQ.le (RatQ.mul (ecOfNat t) (RatQ.sub (c r) (c r')))
                               (RatQ.mul alpha (RatQ.sub (e r) (e r'))) :=
          RatQ.le_trans
            (RatQ.mul_le_mul_of_nonneg_right (ecOfNat_le_of_le ht_le_Kmr) ((sub_nonneg_iff _ _).mpr hc_ge))
            hC6
        -- Add `hIH` and `hstep_t` and cancel `t * c r'` / `alpha * e r'`!
        have hadd := RatQ.add_le_add hIH hstep_t
        have hc_sw := hsum_swap c
        have he_sw := hsum_swap e
        -- `t * sum(ind * c) = t * sum(ind' * c) + t * (c r - c r')`
        have hL_eq : RatQ.eqv
            (RatQ.add (RatQ.mul (ecOfNat t) (sumFinRatQ (fun i => RatQ.mul (ind' i) (c i))))
                      (RatQ.mul (ecOfNat t) (RatQ.sub (c r) (c r'))))
            (RatQ.mul (ecOfNat t) (sumFinRatQ (fun i => RatQ.mul (ind i) (c i)))) := by
          refine RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv (ecOfNat t) _ _)) ?_
          refine mul_eqv_congr (RatQ.eqv_refl _) ?_
          have h1 : RatQ.eqv
              (RatQ.add (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind' i) (c i))) (RatQ.sub (c r) (c r'))) (c r'))
              (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind i) (c i))) (c r')) := by
            refine RatQ.eqv_trans (add_assoc_eqv _ (RatQ.sub (c r) (c r')) (c r')) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) ?_) (RatQ.eqv_symm hc_sw)
            unfold RatQ.sub
            refine RatQ.eqv_trans (add_assoc_eqv (c r) (RatQ.neg (c r')) (c r')) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
              (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) (add_zero_eqv _)
          exact RatQ.le_antisymm_eqv
            ((add_le_add_left_iff _ _ (c r')).mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv h1)))
            ((add_le_add_left_iff _ _ (c r')).mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv (RatQ.eqv_symm h1))))
        have hR_eq : RatQ.eqv
            (RatQ.add (RatQ.mul alpha (sumFinRatQ (fun i => RatQ.mul (ind' i) (e i))))
                      (RatQ.mul alpha (RatQ.sub (e r) (e r'))))
            (RatQ.mul alpha (sumFinRatQ (fun i => RatQ.mul (ind i) (e i)))) := by
          refine RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv alpha _ _)) ?_
          refine mul_eqv_congr (RatQ.eqv_refl alpha) ?_
          have h1 : RatQ.eqv
              (RatQ.add (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind' i) (e i))) (RatQ.sub (e r) (e r'))) (e r'))
              (RatQ.add (sumFinRatQ (fun i => RatQ.mul (ind i) (e i))) (e r')) := by
            refine RatQ.eqv_trans (add_assoc_eqv _ (RatQ.sub (e r) (e r')) (e r')) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) ?_) (RatQ.eqv_symm he_sw)
            unfold RatQ.sub
            refine RatQ.eqv_trans (add_assoc_eqv (e r) (RatQ.neg (e r')) (e r')) ?_
            refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
              (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) (add_zero_eqv _)
          exact RatQ.le_antisymm_eqv
            ((add_le_add_left_iff _ _ (e r')).mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv h1)))
            ((add_le_add_left_iff _ _ (e r')).mp (le_congr (RatQ.add_comm_eqv _ _) (RatQ.add_comm_eqv _ _) (RatQ.le_of_eqv (RatQ.eqv_symm h1))))
        exact le_congr hL_eq hR_eq hadd
  intro ind hBin hSumPos
  have hcnt_eq := sumFinRatQ_ind_eqv_count ind hBin
  have ht_pos_q : RatQ.lt RatQ.zero (ecOfNat (indCount ind)) :=
    lt_congr (RatQ.eqv_refl RatQ.zero) hcnt_eq hSumPos
  have ht_pos : 0 < indCount ind := by
    have h0 := (zero_lt_iff (ecOfNat (indCount ind))).mp ht_pos_q
    exact Int.ofNat_lt.mp h0
  have hmain := hswap (indPrefixCount ind (K - indCount ind)) ind hBin ht_pos (Nat.le_refl _)
  exact le_congr (mul_eqv_congr (RatQ.eqv_symm hcnt_eq) (RatQ.eqv_refl _)) (RatQ.eqv_refl _) hmain

/-- Proposition 4.2(ii) (RC-eBH dominates RU-eBH for Arbitrary `K > 0`!):
    For any greatest convex minorant `S`, `q^#_r = (r+1)*S_r - r*S_{r+1} >= q*_r` for every `r`. -/
theorem prop42_rcebh_dominates_ruebh {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) (r : Fin K) :
    RatQ.le (ruebhTail hK alpha e r)
            (RatQ.sub (RatQ.mul (ecOfNat (r.val + 1)) (S r.val))
                      (RatQ.mul (ecOfNat r.val) (S (r.val + 1)))) := by
  let c : Nat → RatQ := fun i => RatQ.sub (S i) (S (i + 1))
  rcases hM.vertex_span r.val r.isLt with ⟨v, w, hvr, hrw, hwK, hvVert, _, hLin⟩
  -- On `[v, w]`, `S r = S v - (r - v) * c v` and `S (r + 1) = S v - (r + 1 - v) * c v`,
  -- so `(r + 1) * S r - r * S (r + 1) = S v + v * c v`!
  have hq_eq_v : RatQ.eqv
      (RatQ.sub (RatQ.mul (ecOfNat (r.val + 1)) (S r.val)) (RatQ.mul (ecOfNat r.val) (S (r.val + 1))))
      (RatQ.add (S v) (RatQ.mul (ecOfNat v) (c v))) := by
    have hSr : RatQ.eqv (S v) (RatQ.add (S r.val) (RatQ.mul (ecOfNat (r.val - v)) (c v))) :=
      linear_piece_value S v r.val (c v) (fun t ht1 ht2 => hLin t ht1 (Nat.lt_trans ht2 hrw)) (r.val - v) v (Nat.le_refl v) (Nat.add_sub_of_le hvr)
    have hSr1 : RatQ.eqv (S r.val) (RatQ.add (S (r.val + 1)) (c v)) := by
      have h1 := hLin r.val hvr hrw
      exact RatQ.le_antisymm_eqv
        (le_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv (c v) (S (r.val + 1)))
          ((sub_le_iff_le_add (S r.val) (S (r.val + 1)) (c v)).mp (RatQ.le_of_eqv h1)))
        (le_congr (RatQ.add_comm_eqv (c v) (S (r.val + 1))) (RatQ.eqv_refl _)
          ((le_sub_iff_add_le (c v) (S r.val) (S (r.val + 1))).mp (RatQ.le_of_eqv (RatQ.eqv_symm h1))))
    -- Directly: `(r + 1) * S r - r * S (r + 1) = S r + r * (S r - S (r + 1)) = S r + r * c v = S v + v * c v`!
    have hstep1 : RatQ.eqv
        (RatQ.sub (RatQ.mul (ecOfNat (r.val + 1)) (S r.val)) (RatQ.mul (ecOfNat r.val) (S (r.val + 1))))
        (RatQ.add (S r.val) (RatQ.mul (ecOfNat r.val) (c v))) := by
      have h1 : RatQ.eqv (RatQ.mul (ecOfNat (r.val + 1)) (S r.val))
          (RatQ.add (S r.val) (RatQ.mul (ecOfNat r.val) (S r.val))) :=
        RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_trans (ecOfNat_add_eqv r.val 1) (RatQ.add_comm_eqv _ _)) (RatQ.eqv_refl _))
          (RatQ.eqv_trans (add_mul_eqv RatQ.one _ _) (add_eqv_congr (one_mul_eqv _) (RatQ.eqv_refl _)))
      have hcomb : RatQ.eqv
          (RatQ.add (RatQ.add (S r.val) (RatQ.mul (ecOfNat r.val) (c v)))
                    (RatQ.mul (ecOfNat r.val) (S (r.val + 1))))
          (RatQ.mul (ecOfNat (r.val + 1)) (S r.val)) := by
        refine RatQ.eqv_trans (add_assoc_eqv (S r.val) _ _) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) ?_) (RatQ.eqv_symm h1)
        refine RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv (ecOfNat r.val) (c v) (S (r.val + 1)))) ?_
        exact mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (RatQ.eqv_symm hSr1))
      exact RatQ.le_antisymm_eqv
        ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hcomb)))
        ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hcomb))
    have hstep2 : RatQ.eqv (RatQ.add (S r.val) (RatQ.mul (ecOfNat r.val) (c v)))
                           (RatQ.add (S v) (RatQ.mul (ecOfNat v) (c v))) := by
      have hrv_nat : (r.val - v) + v = r.val := Nat.sub_add_cancel hvr
      have hrv : RatQ.eqv (ecOfNat r.val) (RatQ.add (ecOfNat (r.val - v)) (ecOfNat v)) := by
        have h1 : ecOfNat r.val = ecOfNat ((r.val - v) + v) := congrArg ecOfNat hrv_nat.symm
        rw [h1]
        exact ecOfNat_add_eqv (r.val - v) v
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) ?_)
        (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (S r.val) _ _))
          (add_eqv_congr (RatQ.eqv_symm hSr) (RatQ.eqv_refl _)))
      exact RatQ.eqv_trans (mul_eqv_congr hrv (RatQ.eqv_refl _)) (add_mul_eqv _ _ _)
    exact RatQ.eqv_trans hstep1 hstep2
  -- Now compare `ruebhTail r <= S v + v * c v` by cases on `v = 0` vs `v >= 1`!
  have hruebh_antitone : ∀ (a b : Fin K), a.val ≤ b.val →
      RatQ.le (ruebhTail hK alpha e b) (ruebhTail hK alpha e a) := by
    intro a b hab
    have hC1 := lemC1_prop41_ruebh_valid_and_tails hK alpha hAlpha e hOrd
    refine le_congr (hC1.2.2.1 b) (hC1.2.2.1 a) ?_
    unfold boostTail
    refine sumFinRatQ_le_sum (fun k => ?_)
    cases Decidable.em (b.val ≤ k.val) with
    | inl hb => rw [ecItePos hb, ecItePos (Nat.le_trans hab hb)]; exact RatQ.le_refl _
    | inr hb =>
      rw [ecIteNeg hb]
      cases Decidable.em (a.val ≤ k.val) with
      | inl ha => rw [ecItePos ha]; exact hC1.1 k
      | inr ha => rw [ecIteNeg ha]; exact RatQ.le_refl RatQ.zero
  cases v with
  | zero =>
    have h0eq : RatQ.eqv (RatQ.add (S 0) (RatQ.mul (ecOfNat 0) (c 0))) (ruebhTail hK alpha e ⟨0, hK⟩) := by
      refine RatQ.eqv_trans (add_eqv_congr hvVert (zero_mul_eqv _)) (RatQ.eqv_trans (add_zero_eqv _) ?_)
      unfold rcebhBeta ruebhTail ruebhUncapped tailMean
      rw [ecDitePos hK, ecItePos rfl]
      have hK0 : K - 0 = K := Nat.sub_zero K
      have hs0 := suffixSumE_step e ⟨0, hK⟩
      have hmul : RatQ.eqv
          (RatQ.mul alpha (RatQ.divPos (suffixSumE e 0) (ecOfNat (K - 0)) (ecOfNat_pos (K - 0) (Nat.sub_pos_of_lt hK))))
          (RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK))
            (RatQ.add (RatQ.mul (ecOfNat 1) (e ⟨0, hK⟩)) (suffixSumE e 1))) := by
        have hposK := ecOfNat_pos K hK
        have hposK0 := ecOfNat_pos (K - 0) (Nat.sub_pos_of_lt hK)
        have h1 : RatQ.eqv (RatQ.add (RatQ.mul (ecOfNat 1) (e ⟨0, hK⟩)) (suffixSumE e 1)) (suffixSumE e 0) :=
          RatQ.eqv_trans (add_eqv_congr (one_mul_eqv _) (RatQ.eqv_refl _)) (RatQ.eqv_symm hs0)
        refine RatQ.eqv_trans ?_ (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm h1))
        -- `alpha * (suf / K) = (alpha / K) * suf`
        have hl_mul : RatQ.eqv
            (RatQ.mul (RatQ.mul alpha (RatQ.divPos (suffixSumE e 0) (ecOfNat (K - 0)) hposK0)) (ecOfNat K))
            (RatQ.mul alpha (suffixSumE e 0)) := by
          refine RatQ.eqv_trans (mul_assoc_eqv alpha _ (ecOfNat K)) ?_
          refine mul_eqv_congr (RatQ.eqv_refl alpha) ?_
          have hKm : ecOfNat K = ecOfNat (K - 0) := by rw [hK0]
          rw [hKm]
          exact divPos_mul_cancel _ _ hposK0
        have hr_mul : RatQ.eqv
            (RatQ.mul (RatQ.mul (RatQ.divPos alpha (ecOfNat K) hposK) (suffixSumE e 0)) (ecOfNat K))
            (RatQ.mul alpha (suffixSumE e 0)) := by
          refine RatQ.eqv_trans (mul_assoc_eqv _ (suffixSumE e 0) (ecOfNat K)) ?_
          refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.mul_comm_eqv _ _)) ?_
          refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ (ecOfNat K) _)) ?_
          exact mul_eqv_congr (divPos_mul_cancel alpha (ecOfNat K) hposK) (RatQ.eqv_refl _)
        exact RatQ.le_antisymm_eqv
          (le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv (RatQ.eqv_trans hl_mul (RatQ.eqv_symm hr_mul))) hposK)
          (le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv (RatQ.eqv_trans hr_mul (RatQ.eqv_symm hl_mul))) hposK)
      exact RatQ.le_antisymm_eqv
        (ecMin_mono (RatQ.le_refl RatQ.one) (RatQ.le_of_eqv hmul))
        (ecMin_mono (RatQ.le_refl RatQ.one) (RatQ.le_of_eqv (RatQ.eqv_symm hmul)))
    exact le_congr (RatQ.eqv_refl _) (RatQ.eqv_trans (RatQ.eqv_symm h0eq) (RatQ.eqv_symm hq_eq_v))
      (hruebh_antitone ⟨0, hK⟩ r (Nat.zero_le r.val))
  | succ v' =>
    -- `v = v' + 1 >= 1`, `v <= r < K`: prove `ruebhUncapped v <= S v + v * c v`!
    have hvK : v' + 1 < K := Nat.lt_of_le_of_lt hvr r.isLt
    let vf : Fin K := ⟨v' + 1, hvK⟩
    have hq_le_v : RatQ.le (ruebhTail hK alpha e r) (ruebhUncapped hK alpha e vf) :=
      RatQ.le_trans (hruebh_antitone vf r hvr) (ecMin_le_right RatQ.one _)
    -- Multiply both sides by `K * d > 0` where `d = K - v >= 1`!
    let d := K - (v' + 1)
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hvK
    have hK_pos_q := ecOfNat_pos K hK
    have hd_pos_q := ecOfNat_pos d hd_pos
    have hKd_pos := mul_pos hK_pos_q hd_pos_q
    -- From vertex equality `d * S v = alpha * suf(v)` and `(d - 1) * S (v + 1) <= alpha * suf(v + 1)`:
    have hSv_eq := minorant_vertex_eq_phi alpha e S (v' + 1) (Nat.succ_pos v') (Nat.le_of_lt hvK) hvVert
    have hSv1_le := minorant_scaled_le_phi alpha e S hM (v' + 2) hvK
    have hsuf_step := suffixSumE_step e vf
    cases Decidable.em (d = 1) with
    | inl hd1 =>
      -- `v = K - 1`: `S (K - 1) = alpha * e_{K-1}`, `S K = 0`, `q^# = K * alpha * e_{K-1} >= alpha * e_{K-1} = ruebhUncapped (K - 1)`!
      have hv_last : v' + 1 + 1 = K := by
        have h1 : d + (v' + 1) = K := Nat.sub_add_cancel (Nat.le_of_lt hvK)
        rw [hd1, Nat.add_comm] at h1
        exact h1
      have hS_last : RatQ.eqv (S (v' + 1)) (RatQ.mul alpha (e vf)) := by
        have h1 := hSv_eq
        have hd_eq : K - (v' + 1) = 1 := hd1
        rw [hd_eq] at h1
        have hsuf0 : RatQ.eqv (suffixSumE e (v' + 2)) RatQ.zero := by rw [hv_last]; exact suffixSumE_end e
        refine RatQ.eqv_trans (RatQ.eqv_symm (one_mul_eqv _)) (RatQ.eqv_trans h1 ?_)
        exact mul_eqv_congr (RatQ.eqv_refl alpha)
          (RatQ.eqv_trans hsuf_step (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hsuf0) (add_zero_eqv _)))
      have hc_last : RatQ.eqv (c (v' + 1)) (RatQ.mul alpha (e vf)) := by
        have hEnd : RatQ.eqv (S (v' + 2)) RatQ.zero := hv_last ▸ hM.at_end
        exact RatQ.eqv_trans (sub_eqv_congr hS_last hEnd) (add_zero_eqv _)
      have hq_last : RatQ.eqv (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1))))
                              (RatQ.mul (ecOfNat K) (RatQ.mul alpha (e vf))) := by
        refine RatQ.eqv_trans (add_eqv_congr hS_last (mul_eqv_congr (RatQ.eqv_refl _) hc_last)) ?_
        refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_symm (one_mul_eqv _)) (RatQ.eqv_refl _)) ?_
        refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv RatQ.one _ _)) ?_
        refine mul_eqv_congr ?_ (RatQ.eqv_refl _)
        have hsum : 1 + (v' + 1) = K := by rw [Nat.add_comm]; exact hv_last
        rw [← hsum]; exact RatQ.eqv_symm (ecOfNat_add_eqv 1 (v' + 1))
      have ha_last : RatQ.eqv (ruebhUncapped hK alpha e vf) (RatQ.mul alpha (e vf)) := by
        unfold ruebhUncapped
        have hsuf0 : RatQ.eqv (suffixSumE e (v' + 2)) RatQ.zero := by rw [hv_last]; exact suffixSumE_end e
        refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _)
          (RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) hsuf0) (add_zero_eqv _))) ?_
        rw [hv_last]
        refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ (ecOfNat K) _)) ?_
        exact mul_eqv_congr (divPos_mul_cancel alpha (ecOfNat K) hK_pos_q) (RatQ.eqv_refl _)
      have hK_ge1 : RatQ.le RatQ.one (ecOfNat K) := ecOfNat_le_of_le hK
      have hge := RatQ.mul_le_mul_of_nonneg_right hK_ge1 (RatQ.mul_nonneg (ecLeOfLt hAlpha) (hOrd.1 vf))
      exact RatQ.le_trans hq_le_v
        (le_congr (RatQ.eqv_trans (one_mul_eqv _) (RatQ.eqv_symm ha_last))
                  (RatQ.eqv_trans (RatQ.eqv_symm hq_last) (RatQ.eqv_symm hq_eq_v)) hge)
    | inr hne1 =>
      let d1 := d - 1
      have hd_ge2 : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hne1)
      have hd1_pos : 0 < d1 := Nat.sub_pos_of_lt hd_ge2
      have hd1_pos_q := ecOfNat_pos d1 hd1_pos
      have hKdd1_pos := mul_pos hKd_pos hd1_pos_q
      let suf1 := suffixSumE e (v' + 2)
      -- First prove `suf1 <= d1 * e_v`!
      have hsuf1_le : RatQ.le suf1 (RatQ.mul (ecOfNat d1) (e vf)) := by
        unfold suf1 suffixSumE
        have hcnt : RatQ.eqv (RatQ.mul (ecOfNat d1) (e vf))
            (sumFinRatQ (fun j : Fin K => if v' + 2 ≤ j.val then e vf else RatQ.zero)) := by
          have h1 : RatQ.eqv
              (sumFinRatQ (fun j : Fin K => if v' + 2 ≤ j.val then e vf else RatQ.zero))
              (sumFinRatQ (fun j : Fin K => RatQ.mul (if v' + 2 ≤ j.val then RatQ.one else RatQ.zero) (e vf))) := by
            refine sumFinRatQ_eqv_congr (fun j => ?_)
            cases Decidable.em (v' + 2 ≤ j.val) with
            | inl h => rw [ecItePos h, ecItePos h]; exact RatQ.eqv_symm (one_mul_eqv _)
            | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.eqv_symm (zero_mul_eqv _)
          have hcount : ∀ (n : Nat),
              RatQ.eqv
                (sumFinRatQ (fun j : Fin n => if v' + 2 ≤ j.val then RatQ.one else RatQ.zero))
                (ecOfNat (n - (v' + 2))) := by
            intro n
            induction n with
            | zero =>
              have hz : 0 - (v' + 2) = 0 := Nat.zero_sub _
              rw [hz]; exact RatQ.eqv_refl RatQ.zero
            | succ t iht =>
              cases Decidable.em (v' + 2 ≤ t) with
              | inl h =>
                have hlast : RatQ.eqv (if v' + 2 ≤ t then RatQ.one else RatQ.zero) RatQ.one := by
                  rw [ecItePos h]; exact RatQ.eqv_refl _
                have hnat : (t + 1) - (v' + 2) = (t - (v' + 2)) + 1 := Nat.succ_sub h
                refine RatQ.eqv_trans (add_eqv_congr iht hlast) ?_
                refine RatQ.eqv_trans (RatQ.eqv_symm (ecOfNat_add_eqv _ 1)) ?_
                rw [hnat]; exact RatQ.eqv_refl _
              | inr h =>
                have hlast : RatQ.eqv (if v' + 2 ≤ t then RatQ.one else RatQ.zero) RatQ.zero := by
                  rw [ecIteNeg h]; exact RatQ.eqv_refl _
                have hlt : t + 1 ≤ v' + 2 := Nat.lt_of_not_ge h
                have hnat : (t + 1) - (v' + 2) = t - (v' + 2) := by
                  rw [Nat.sub_eq_zero_of_le hlt, Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))]
                refine RatQ.eqv_trans (add_eqv_congr iht hlast) ?_
                refine RatQ.eqv_trans (add_zero_eqv _) ?_
                rw [hnat]; exact RatQ.eqv_refl _
          have hcK := hcount K
          have hd1_eq : K - (v' + 2) = d1 := Nat.sub_sub K (v' + 1) 1
          rw [hd1_eq] at hcK
          exact RatQ.eqv_symm (RatQ.eqv_trans h1
            (RatQ.eqv_trans (sumFinRatQ_mul_right _ _) (mul_eqv_congr hcK (RatQ.eqv_refl _))))
        refine le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hcnt) (sumFinRatQ_le_sum (fun j => ?_))
        cases Decidable.em (v' + 2 ≤ j.val) with
        | inl h =>
          rw [ecItePos h, ecItePos h]
          exact hOrd.2 vf j (Nat.le_of_succ_le h)
        | inr h => rw [ecIteNeg h, ecIteNeg h]; exact RatQ.le_refl RatQ.zero
      -- Now prove `K * d * d1 * ruebhUncapped vf <= K * d * d1 * (S v + v * c v)`!
      have hKdd1_le : RatQ.le
          (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1)) (ruebhUncapped hK alpha e vf))
          (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
            (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1))))) := by
        -- Let `E_v = alpha * e vf`, `A1 = alpha * suf1`
        let Ev := RatQ.mul alpha (e vf)
        let A1 := RatQ.mul alpha suf1
        have hLHS_eq : RatQ.eqv
            (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1)) (ruebhUncapped hK alpha e vf))
            (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev) (RatQ.mul (ecOfNat (d * d1)) A1)) := by
          unfold ruebhUncapped
          -- Pull `K` across `d * d1` to cancel `alpha / K`
          have hpullK : RatQ.eqv
              (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
                        (RatQ.mul (RatQ.divPos alpha (ecOfNat K) hK_pos_q)
                          (RatQ.add (RatQ.mul (ecOfNat (v' + 2)) (e vf)) suf1)))
              (RatQ.mul (ecOfNat (d * d1))
                        (RatQ.mul alpha (RatQ.add (RatQ.mul (ecOfNat (v' + 2)) (e vf)) suf1))) := by
            have hKdd : RatQ.eqv (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
                                 (RatQ.mul (ecOfNat (d * d1)) (ecOfNat K)) := by
              refine RatQ.eqv_trans (mul_assoc_eqv (ecOfNat K) (ecOfNat d) (ecOfNat d1)) ?_
              refine RatQ.eqv_trans (RatQ.mul_comm_eqv (ecOfNat K) _) ?_
              exact mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv d d1)) (RatQ.eqv_refl _)
            refine RatQ.eqv_trans (mul_eqv_congr hKdd (RatQ.eqv_refl _)) ?_
            refine RatQ.eqv_trans (mul_assoc_eqv (ecOfNat (d * d1)) (ecOfNat K) _) ?_
            refine mul_eqv_congr (RatQ.eqv_refl _) ?_
            refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv (ecOfNat K) _ _)) ?_
            exact mul_eqv_congr (mul_divPos_cancel alpha (ecOfNat K) hK_pos_q) (RatQ.eqv_refl _)
          refine RatQ.eqv_trans hpullK ?_
          refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) (mul_add_eqv alpha _ suf1)) ?_
          refine RatQ.eqv_trans (mul_add_eqv _ _ A1) ?_
          refine add_eqv_congr ?_ (RatQ.eqv_refl _)
          have hswapE : RatQ.eqv (RatQ.mul alpha (RatQ.mul (ecOfNat (v' + 2)) (e vf)))
                                 (RatQ.mul (ecOfNat (v' + 2)) Ev) := by
            refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv alpha _ _)) ?_
            refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv alpha _) (RatQ.eqv_refl _)) ?_
            exact mul_assoc_eqv _ alpha _
          refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl _) hswapE) ?_
          refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ _ Ev)) ?_
          exact mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv (d * d1) (v' + 2))) (RatQ.eqv_refl Ev)
        -- Lower bound RHS: `S v + v * (S v - S (v+1)) = (v+1)*S v - v * S (v+1)`
        -- Multiply by `K * d * d1`:
        -- `K * d1 * (v + 1) * (d * S v) - K * d * v * (d1 * S (v + 1))`
        -- `>= K * d1 * (v + 1) * (Ev + A1) - K * d * v * A1`!
        have hSv_phi : RatQ.eqv (RatQ.mul (ecOfNat d) (S (v' + 1))) (RatQ.add Ev A1) := by
          exact RatQ.eqv_trans hSv_eq
            (RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_refl alpha) hsuf_step) (mul_add_eqv alpha (e vf) suf1))
        have hSv1_phi : RatQ.le (RatQ.mul (ecOfNat d1) (S (v' + 2))) A1 := by
          have hd1_eq : K - (v' + 2) = d1 := Nat.sub_sub K (v' + 1) 1
          rw [hd1_eq] at hSv1_le
          exact hSv1_le
        have hRHS_ge : RatQ.le
            (RatQ.sub (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) (RatQ.add Ev A1))
                      (RatQ.mul (ecOfNat (K * d * (v' + 1))) A1))
            (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
              (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1))))) := by
          -- First note `S v + v * (S v - S(v+1)) = (v + 1) * S v - v * S (v + 1)`
          have hlin : RatQ.eqv
              (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1))))
              (RatQ.sub (RatQ.mul (ecOfNat (v' + 2)) (S (v' + 1)))
                        (RatQ.mul (ecOfNat (v' + 1)) (S (v' + 2)))) := by
            have hv2 : RatQ.eqv (RatQ.mul (ecOfNat (v' + 2)) (S (v' + 1)))
                (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (S (v' + 1)))) :=
              RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_trans (ecOfNat_add_eqv (v' + 1) 1) (RatQ.add_comm_eqv _ _)) (RatQ.eqv_refl _))
                (RatQ.eqv_trans (add_mul_eqv RatQ.one _ _) (add_eqv_congr (one_mul_eqv _) (RatQ.eqv_refl _)))
            have hcomb : RatQ.eqv
                (RatQ.add (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1))))
                          (RatQ.mul (ecOfNat (v' + 1)) (S (v' + 2))))
                (RatQ.mul (ecOfNat (v' + 2)) (S (v' + 1))) := by
              refine RatQ.eqv_trans (add_assoc_eqv _ _ _) ?_
              refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) ?_) (RatQ.eqv_symm hv2)
              refine RatQ.eqv_trans (RatQ.eqv_symm (mul_add_eqv (ecOfNat (v' + 1)) (c (v' + 1)) (S (v' + 2)))) ?_
              refine mul_eqv_congr (RatQ.eqv_refl _) ?_
              unfold c RatQ.sub
              refine RatQ.eqv_trans (add_assoc_eqv _ (RatQ.neg (S (v' + 2))) (S (v' + 2))) ?_
              refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _)
                (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (add_neg_self_eqv _))) (add_zero_eqv _)
            exact RatQ.le_antisymm_eqv
              ((le_sub_iff_add_le _ _ _).mpr (RatQ.le_of_eqv hcomb))
              ((sub_le_iff_le_add _ _ _).mpr (RatQ.le_of_eqv (RatQ.eqv_symm hcomb)))
          have hdist : RatQ.eqv
              (RatQ.mul (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
                (RatQ.add (S (v' + 1)) (RatQ.mul (ecOfNat (v' + 1)) (c (v' + 1)))))
              (RatQ.sub (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) (RatQ.mul (ecOfNat d) (S (v' + 1))))
                        (RatQ.mul (ecOfNat (K * d * (v' + 1))) (RatQ.mul (ecOfNat d1) (S (v' + 2))))) := by
            have hKdd1 : RatQ.eqv (RatQ.mul (RatQ.mul (ecOfNat K) (ecOfNat d)) (ecOfNat d1))
                                  (ecOfNat (K * d * d1)) :=
              RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv K d)) (RatQ.eqv_refl _))
                (RatQ.eqv_symm (ecOfNat_mul_eqv (K * d) d1))
            refine RatQ.eqv_trans (mul_eqv_congr hKdd1 hlin) (RatQ.eqv_trans (mul_sub_eqv _ _ _) (sub_eqv_congr ?_ ?_))
            · refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ _ _)) ?_
              refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv _ _)) (RatQ.eqv_refl _)) ?_
              have hn : (K * d * d1) * (v' + 2) = (K * d1 * (v' + 2)) * d := by
                rw [Nat.mul_assoc K d d1, Nat.mul_comm d d1, ← Nat.mul_assoc K d1 d,
                    Nat.mul_assoc (K * d1) d (v' + 2), Nat.mul_comm d (v' + 2), ← Nat.mul_assoc]
              rw [hn]
              exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_mul_eqv _ d) (RatQ.eqv_refl _)) (mul_assoc_eqv _ _ _)
            · refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ _ _)) ?_
              refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv _ _)) (RatQ.eqv_refl _)) ?_
              have hn : (K * d * d1) * (v' + 1) = (K * d * (v' + 1)) * d1 := by
                rw [Nat.mul_assoc (K * d) d1 (v' + 1), Nat.mul_comm d1 (v' + 1), ← Nat.mul_assoc]
              rw [hn]
              exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_mul_eqv _ d1) (RatQ.eqv_refl _)) (mul_assoc_eqv _ _ _)
          refine le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hdist) ?_
          exact RatQ.add_le_add
            (RatQ.le_of_eqv (mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hSv_phi)))
            (ecNegLeNeg (RatQ.mul_le_mul_of_nonneg_left hSv1_phi (ecOfNat_nonneg _)))
        -- Finally show `LHS_eq <= RHS_ge` via the exact magic factorization `(v+1)*v*(d1*Ev - A1) >= 0`!
        have hgap_nn : RatQ.le RatQ.zero (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2)))
            (RatQ.sub (RatQ.mul (ecOfNat d1) Ev) A1)) := by
          refine RatQ.mul_nonneg (ecOfNat_nonneg _) ((sub_nonneg_iff _ _).mpr ?_)
          have h1 := RatQ.mul_le_mul_of_nonneg_left hsuf1_le (ecLeOfLt hAlpha)
          have hr : RatQ.eqv (RatQ.mul alpha (RatQ.mul (ecOfNat d1) (e vf))) (RatQ.mul (ecOfNat d1) Ev) := by
            refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv alpha _ _)) ?_
            refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv alpha _) (RatQ.eqv_refl _)) ?_
            exact mul_assoc_eqv _ alpha _
          exact le_congr (RatQ.eqv_refl A1) hr h1
        -- Check Nat identities:
        -- `d * d1 * (v'+2) + (v'+1)*(v'+2)*d1 = K * d1 * (v'+2)` (since `d + (v'+1) = K`!)
        -- `d * d1 + K * d * (v'+1) = K * d1 * (v'+2) + (v'+1)*(v'+2)` (check: `d = d1 + 1`, `K = d + v' + 1`!)
        have hNatE : d * d1 * (v' + 2) + (v' + 1) * (v' + 2) * d1 = K * d1 * (v' + 2) := by
          have hKv : d + (v' + 1) = K := Nat.sub_add_cancel (Nat.le_of_lt hvK)
          calc d * d1 * (v' + 2) + (v' + 1) * (v' + 2) * d1
              = d * (d1 * (v' + 2)) + (v' + 1) * (d1 * (v' + 2)) := by
                rw [Nat.mul_assoc d d1 (v' + 2), Nat.mul_assoc (v' + 1) (v' + 2) d1, Nat.mul_comm (v' + 2) d1]
            _ = (d + (v' + 1)) * (d1 * (v' + 2)) := (Nat.add_mul _ _ _).symm
            _ = K * d1 * (v' + 2) := by rw [hKv, Nat.mul_assoc]
        have hNatA : d * d1 + K * d * (v' + 1) = K * d1 * (v' + 2) + (v' + 1) * (v' + 2) := by
          have hKv : K = (v' + 1) + d := (Nat.add_sub_of_le (Nat.le_of_lt hvK)).symm
          have hdd1 : d = d1 + 1 := (Nat.sub_add_cancel hd_pos).symm
          rw [hKv, hdd1]
          have hpoly : ∀ (x y : Nat),
              (y + 1) * y + (x + (y + 1)) * (y + 1) * x =
              (x + (y + 1)) * y * (x + 1) + x * (x + 1) := by
            intro x y
            have hadd3 : ∀ a b c : Nat, a + b + c = a + c + b := fun a b c => by
              rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
            have hL : (y + 1) * y + (x + (y + 1)) * (y + 1) * x =
                x * x * y + x * x + x * y * y + x * y + x * y + x + y * y + y := by
              have e1 : (y + 1) * y = y * y + y := by rw [Nat.add_mul, Nat.one_mul]
              have e2 : (x + (y + 1)) * (y + 1) = x * y + x + y * y + y + y + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_add,
                    Nat.mul_one, Nat.one_mul, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
              have e3 : (x * y + x + y * y + y + y + 1) * x =
                  x * x * y + x * x + x * y * y + x * y + x * y + x := by
                rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
                have c1 : x * y * x = x * x * y := by rw [Nat.mul_assoc, Nat.mul_comm y x, ← Nat.mul_assoc]
                have c2 : y * y * x = x * y * y := by rw [Nat.mul_comm (y * y) x, ← Nat.mul_assoc]
                have c3 : y * x = x * y := Nat.mul_comm y x
                rw [c1, c2, c3]
              rw [e1, e2, e3, Nat.add_comm (y * y + y), ← Nat.add_assoc]
            have hR : (x + (y + 1)) * y * (x + 1) + x * (x + 1) =
                x * x * y + x * x + x * y * y + x * y + x * y + x + y * y + y := by
              have e1 : (x + (y + 1)) * y = x * y + y * y + y := by
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              have e2 : (x * y + y * y + y) * (x + 1) =
                  x * x * y + x * y * y + x * y + x * y + y * y + y := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
                have c1 : x * y * x = x * x * y := by rw [Nat.mul_assoc, Nat.mul_comm y x, ← Nat.mul_assoc]
                have c2 : y * y * x = x * y * y := by rw [Nat.mul_comm (y * y) x, ← Nat.mul_assoc]
                have c3 : y * x = x * y := Nat.mul_comm y x
                rw [c1, c2, c3, ← Nat.add_assoc, ← Nat.add_assoc]
              have e3 : x * (x + 1) = x * x + x := by rw [Nat.mul_add, Nat.mul_one]
              rw [e1, e2, e3]
              -- Move `x * x` and `x` into canonical positions using pure `add_assoc` / `add_comm`:
              calc x * x * y + x * y * y + x * y + x * y + y * y + y + (x * x + x)
                  = x * x * y + x * y * y + x * y + x * y + y * y + y + x * x + x := (Nat.add_assoc _ _ _).symm
                _ = x * x * y + x * x + x * y * y + x * y + x * y + y * y + y + x := by
                    rw [hadd3 _ y (x * x), hadd3 _ (y * y) (x * x), hadd3 _ (x * y) (x * x),
                        hadd3 _ (x * y) (x * x), hadd3 _ (x * y * y) (x * x)]
                _ = x * x * y + x * x + x * y * y + x * y + x * y + x + y * y + y := by
                    rw [hadd3 _ y x, hadd3 _ (y * y) x]
            rw [hL, hR]
          exact hpoly (v' + 1) d1
        -- From `hgap_nn`: `((v'+1)*(v'+2)) * A1 <= ((v'+1)*(v'+2)*d1) * Ev`
        have hA_le_E : RatQ.le (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2))) A1)
                               (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2) * d1)) Ev) := by
          have h1 : RatQ.le (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2))) A1)
                            (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2))) (RatQ.mul (ecOfNat d1) Ev)) :=
            (sub_nonneg_iff _ _).mp
              (le_congr (RatQ.eqv_refl _) (mul_sub_eqv _ _ _) hgap_nn)
          refine le_congr (RatQ.eqv_refl _) ?_ h1
          exact RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv _ _ Ev))
            (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_mul_eqv _ d1)) (RatQ.eqv_refl Ev))
        -- Add `d*d1*(v'+2)*Ev + (d*d1 + K*d*(v'+1))*A1` and apply `hNatE`, `hNatA`!
        have hmid_le : RatQ.le
            (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev) (RatQ.mul (ecOfNat (d * d1)) A1))
            (RatQ.sub (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) (RatQ.add Ev A1))
                      (RatQ.mul (ecOfNat (K * d * (v' + 1))) A1)) := by
          rw [le_sub_iff_add_le]
          -- Goal: `(d*d1*(v'+2)*Ev + d*d1*A1) + K*d*(v'+1)*A1 <= K*d1*(v'+2)*(Ev + A1)`
          have hL_comb : RatQ.eqv
              (RatQ.add (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev) (RatQ.mul (ecOfNat (d * d1)) A1))
                        (RatQ.mul (ecOfNat (K * d * (v' + 1))) A1))
              (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev)
                        (RatQ.add (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) A1)
                                  (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2))) A1))) := by
            refine RatQ.eqv_trans (add_assoc_eqv _ _ _) (add_eqv_congr (RatQ.eqv_refl _) ?_)
            refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv _ _ A1)) ?_
            refine RatQ.eqv_trans (mul_eqv_congr (RatQ.eqv_symm (ecOfNat_add_eqv _ _)) (RatQ.eqv_refl A1)) ?_
            rw [hNatA]
            exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv _ _) (RatQ.eqv_refl A1)) (add_mul_eqv _ _ A1)
          have hR_comb : RatQ.eqv
              (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) (RatQ.add Ev A1))
              (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev)
                        (RatQ.add (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) A1)
                                  (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2) * d1)) Ev))) := by
            refine RatQ.eqv_trans (mul_add_eqv _ Ev A1) ?_
            have hE_split : RatQ.eqv (RatQ.mul (ecOfNat (K * d1 * (v' + 2))) Ev)
                (RatQ.add (RatQ.mul (ecOfNat (d * d1 * (v' + 2))) Ev)
                          (RatQ.mul (ecOfNat ((v' + 1) * (v' + 2) * d1)) Ev)) := by
              rw [← hNatE]
              exact RatQ.eqv_trans (mul_eqv_congr (ecOfNat_add_eqv _ _) (RatQ.eqv_refl Ev)) (add_mul_eqv _ _ Ev)
            refine RatQ.eqv_trans (add_eqv_congr hE_split (RatQ.eqv_refl _)) ?_
            refine RatQ.eqv_trans (add_assoc_eqv _ _ _) ?_
            exact add_eqv_congr (RatQ.eqv_refl _) (RatQ.add_comm_eqv _ _)
          exact le_congr (RatQ.eqv_symm hL_comb) (RatQ.eqv_symm hR_comb)
            (RatQ.add_le_add (RatQ.le_refl _) (RatQ.add_le_add (RatQ.le_refl _) hA_le_E))
        exact RatQ.le_trans (le_congr (RatQ.eqv_symm hLHS_eq) (RatQ.eqv_refl _) hmid_le) hRHS_ge
      have hdiv := le_of_mul_le_mul_of_pos_left hKdd1_le hKdd1_pos
      exact RatQ.le_trans hq_le_v (le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hq_eq_v) hdiv)

/-! ### 3. Proposition 4.2(iii) — LP-Duality Optimality Certificate Over Arbitrary Rules -/

private def boolNat (b : Bool) : Nat := if b then 1 else 0

private def countBoolAll {K : Nat} (inR : Fin K → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => (if h : m < K then boolNat (inR ⟨m, h⟩) else 0) + countBoolAll inR m

private def countBoolSuf {K : Nat} (inR : Fin K → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (if h : m < K then (if s ≤ m then boolNat (inR ⟨m, h⟩) else 0) else 0) + countBoolSuf inR s m

/-- Exact pigeonhole inequality for subset `R ⊆ Fin K` of size `k >= 1` and suffix `{s, ..., K-1}`:
    `|R ∩ {s, ..., K-1}| >= k - s` (in `Nat`, saturating at `0`). -/
theorem subset_suffix_intersection_ge {K : Nat} (inR : Fin K → Bool) (s : Nat) :
    countBoolAll inR K - s ≤ countBoolSuf inR s K := by
  have hdiff : ∀ t, countBoolAll inR t - countBoolSuf inR s t ≤ Nat.min t s ∧
                    countBoolSuf inR s t ≤ countBoolAll inR t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.zero_le _, Nat.le_refl 0⟩
    | succ q ihq =>
      unfold countBoolAll countBoolSuf
      have hmin_mono : Nat.min q s ≤ Nat.min (q + 1) s :=
        Nat.le_min.mpr ⟨Nat.le_succ_of_le (Nat.min_le_left q s), Nat.min_le_right q s⟩
      cases Decidable.em (q < K) with
      | inr hq =>
        rw [ecDiteNeg hq, ecDiteNeg hq, Nat.zero_add, Nat.zero_add]
        exact ⟨Nat.le_trans ihq.1 hmin_mono, ihq.2⟩
      | inl hq =>
        rw [ecDitePos hq, ecDitePos hq]
        have hbLe1 : boolNat (inR ⟨q, hq⟩) ≤ 1 := by
          unfold boolNat; cases inR ⟨q, hq⟩ <;> decide
        cases Decidable.em (s ≤ q) with
        | inl hsq =>
          rw [ecItePos hsq, Nat.add_sub_add_left]
          exact ⟨Nat.le_trans ihq.1 hmin_mono, Nat.add_le_add_left ihq.2 _⟩
        | inr hsq =>
          rw [ecIteNeg hsq, Nat.zero_add]
          have hqs : q + 1 ≤ s := Nat.lt_of_not_ge hsq
          have hmin1 : Nat.min q s = q := natMin_eq_left (Nat.le_of_lt hqs)
          have hmin2 : Nat.min (q + 1) s = q + 1 := natMin_eq_left hqs
          rw [hmin1] at ihq
          rw [hmin2, Nat.add_sub_assoc ihq.2, Nat.add_comm q 1]
          exact ⟨Nat.add_le_add hbLe1 ihq.1, Nat.le_trans ihq.2 (Nat.le_add_left _ _)⟩
  have h1 := Nat.le_trans (hdiff K).1 (Nat.min_le_right K s)
  exact Nat.sub_le_of_le_add (Nat.le_trans (Nat.le_add_of_sub_le h1) (Nat.le_of_eq (Nat.add_comm _ _)))

/-- Proposition 4.2(iii) (Discharging Tier-1 `RcebhLpDualOptSpec` for Arbitrary `K : Nat`!):
    Any LP-dual feasible `(lam, mu)` certifies that every finite-support randomized rule `Q`
    (monotone or non-monotone, closed e-BH included) certified by `E^{\overline{eBH}}` obeys
    `E_Q[|R|] <= lpDualObjective alpha e cert`. -/
theorem prop42_rcebh_lp_duality_optimality {K M : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (cert : LpDualCert K) (Q : FinDist M)
    (sizeR : Fin M → Nat)
    (hSizeLeK : ∀ i : Fin M, sizeR i ≤ K)
    (sufFdp : Fin M → Fin K → RatQ)
    (hFdpGe : ∀ (i : Fin M) (s : Fin K) (hPos : 0 < sizeR i), s.val < sizeR i →
      RatQ.le
        (RatQ.divPos (ecOfNat (sizeR i - s.val)) (ecOfNat (sizeR i)) (ecOfNat_pos (sizeR i) hPos))
        (sufFdp i s))
    (hFdpNN : ∀ (i : Fin M) (s : Fin K), RatQ.le RatQ.zero (sufFdp i s))
    -- `Q` is certified by `E^{\overline{eBH}}` on every suffix state `{s, ..., K-1}`:
    (hCert : ∀ s : Fin K, RatQ.le (finExp Q (fun i => sufFdp i s)) (RatQ.mul alpha (tailMean e s)))
    (expRcebh : RatQ) (hZeroGap : RatQ.eqv (lpDualObjective alpha e cert) expRcebh) :
    RcebhLpDualOptSpec (finExp Q (fun i => ecOfNat (sizeR i))) expRcebh := by
  unfold RcebhLpDualOptSpec
  -- Step 1: Pointwise bound for every realization `i : Fin M`:
  -- `sizeR i <= sum_s lam_s * sufFdp i s + mu`
  have hpt : ∀ i : Fin M,
      RatQ.le (ecOfNat (sizeR i))
              (RatQ.add (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (sufFdp i s))) cert.mu) := by
    intro i
    cases hk : sizeR i with
    | zero =>
      have hnn := sumFinRatQ_nonneg (fun s : Fin K => RatQ.mul_nonneg (cert.lam_nonneg s) (hFdpNN i s))
      exact le_congr (add_zero_eqv RatQ.zero) (RatQ.eqv_refl _) (RatQ.add_le_add hnn cert.mu_nonneg)
    | succ k' =>
      have hkLt : k' < K := by have h := hSizeLeK i; rw [hk] at h; exact h
      have hdual := cert.dual_feasible ⟨k', hkLt⟩
      refine RatQ.le_trans hdual (RatQ.add_le_add (sumFinRatQ_le_sum (fun s => ?_)) (RatQ.le_refl cert.mu))
      cases Decidable.em (s.val ≤ k') with
      | inl hsk =>
        rw [ecItePos hsk]
        have hsub : k' - s.val + 1 = (k' + 1) - s.val := (Nat.succ_sub hsk).symm
        rw [hsub]
        have hf := hFdpGe i s (hk ▸ Nat.zero_lt_succ k') (hk ▸ Nat.lt_succ_of_le hsk)
        have hf' : RatQ.le
            (RatQ.divPos (ecOfNat (k' + 1 - s.val)) (ecOfNat (k' + 1)) (ecOfNat_pos (k' + 1) (Nat.zero_lt_succ k')))
            (sufFdp i s) := by
          have heq_div : RatQ.eqv
              (RatQ.divPos (ecOfNat (k' + 1 - s.val)) (ecOfNat (k' + 1)) (ecOfNat_pos (k' + 1) (Nat.zero_lt_succ k')))
              (RatQ.divPos (ecOfNat (sizeR i - s.val)) (ecOfNat (sizeR i)) (ecOfNat_pos (sizeR i) (hk ▸ Nat.zero_lt_succ k'))) := by
            simp only [hk]
            exact RatQ.eqv_refl _
          exact RatQ.le_trans (RatQ.le_of_eqv heq_div) hf
        exact RatQ.mul_le_mul_of_nonneg_left hf' (cert.lam_nonneg s)
      | inr hsk =>
        rw [ecIteNeg hsk]
        exact RatQ.mul_nonneg (cert.lam_nonneg s) (hFdpNN i s)
  -- Step 2: Take expectation under `Q` and swap finite sums (`sumFinRatQ_swap`)!
  have hexp_le : RatQ.le
      (finExp Q (fun i => ecOfNat (sizeR i)))
      (finExp Q (fun i => RatQ.add (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (sufFdp i s))) cert.mu)) :=
    sumFinRatQ_le_sum (fun i => RatQ.mul_le_mul_of_nonneg_left (hpt i) (Q.nonneg i))
  have hrhs_swap : RatQ.eqv
      (finExp Q (fun i => RatQ.add (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (sufFdp i s))) cert.mu))
      (RatQ.add (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (finExp Q (fun i => sufFdp i s)))) cert.mu) := by
    unfold finExp
    refine RatQ.eqv_trans (sumFinRatQ_eqv_congr (fun i => mul_add_eqv (Q.prob i) _ cert.mu)) ?_
    refine RatQ.eqv_trans (sumFinRatQ_add _ _) (add_eqv_congr ?_ ?_)
    · have hin : RatQ.eqv
          (sumFinRatQ (fun i : Fin M => RatQ.mul (Q.prob i) (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (sufFdp i s)))))
          (sumFinRatQ (fun i : Fin M => sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (RatQ.mul (Q.prob i) (sufFdp i s))))) := by
        refine sumFinRatQ_eqv_congr (fun i => ?_)
        refine RatQ.eqv_trans (RatQ.eqv_symm (sumFinRatQ_mul_left (Q.prob i) _)) (sumFinRatQ_eqv_congr (fun s => ?_))
        refine RatQ.eqv_trans (RatQ.eqv_symm (mul_assoc_eqv (Q.prob i) (cert.lam s) (sufFdp i s))) ?_
        refine RatQ.eqv_trans (mul_eqv_congr (RatQ.mul_comm_eqv (Q.prob i) (cert.lam s)) (RatQ.eqv_refl _)) ?_
        exact mul_assoc_eqv (cert.lam s) (Q.prob i) (sufFdp i s)
      refine RatQ.eqv_trans hin (RatQ.eqv_trans (sumFinRatQ_swap _) (sumFinRatQ_eqv_congr (fun s => ?_)))
      exact sumFinRatQ_mul_left (cert.lam s) (fun i => RatQ.mul (Q.prob i) (sufFdp i s))
    · exact RatQ.eqv_trans (sumFinRatQ_mul_right Q.prob cert.mu)
        (RatQ.eqv_trans (mul_eqv_congr Q.sum_one (RatQ.eqv_refl cert.mu)) (one_mul_eqv cert.mu))
  have hdual_bound : RatQ.le
      (RatQ.add (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (finExp Q (fun i => sufFdp i s)))) cert.mu)
      (lpDualObjective alpha e cert) :=
    RatQ.add_le_add
      (sumFinRatQ_le_sum (fun s => RatQ.mul_le_mul_of_nonneg_left (hCert s) (cert.lam_nonneg s)))
      (RatQ.le_refl cert.mu)
  exact RatQ.le_trans (le_congr (RatQ.eqv_refl _) hrhs_swap hexp_le)
    (le_congr (RatQ.eqv_refl _) hZeroGap hdual_bound)

/-! ### 4. Concrete Witnesses W7, W8 (with Exact Zero-Gap LP Dual) & Remark 4.4 Random-`T` Trap -/

/-- Witness W7 (Prop. 4.1): On `e = (5, 3, 1), alpha = 1/10`, `RU-eBH` `[3/10, 7/30, 1/10]`
    strictly dominates `U-eBH` `[1/5, 1/5, 1/10]` at `r = 1, 2`. -/
theorem w7_ruebh_strictly_dominates_uebh :
    RatQ.eqv (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩) ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨1, by decide⟩) ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨2, by decide⟩) ⟨1, 10, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩) ⟨3, 10, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨1, by decide⟩) ⟨7, 30, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨2, by decide⟩) ⟨1, 10, by decide⟩ ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨0, by decide⟩) ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w7Alpha w7E ⟨1, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w7Alpha w7E ⟨1, by decide⟩) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact `LpDualCert 3` for W8 (`e = (8, 4, 2), alpha = 1/10`): `lam = (1, 3, 0), mu = 0`. -/
def w8LpDualCert : LpDualCert 3 where
  lam := w8DualLam
  mu := RatQ.zero
  lam_nonneg := by
    intro s; cases s using Fin.cases with
    | zero => decide
    | succ s1 => cases s1 using Fin.cases with
      | zero => decide
      | succ s2 => cases s2 using Fin.cases with
        | zero => decide
        | succ s3 => exact False.elim (Nat.not_lt_zero _ s3.isLt)
  mu_nonneg := by decide
  dual_feasible := by
    intro k; cases k using Fin.cases with
    | zero => decide
    | succ k1 => cases k1 using Fin.cases with
      | zero => decide
      | succ k2 => cases k2 using Fin.cases with
        | zero => decide
        | succ k3 => exact False.elim (Nat.not_lt_zero _ k3.isLt)

/-- Witness W8 (Prop. 4.2): On `e = (8, 4, 2), alpha = 1/10`, `RC-eBH` `[7/15, 9/20, 9/20]`
    strictly dominates `RU-eBH` `[7/15, 1/3, 1/5]` (`E[kappa^#] = 41/30` vs `E[kappa*] = 1`,
    `+36.7%` expected rejections) with exact `0` LP duality gap via `w8LpDualCert`. -/
theorem w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap :
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨0, by decide⟩) ⟨7, 15, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨1, by decide⟩) ⟨1, 3, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨2, by decide⟩) ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (rcebhTail w8Alpha w8E ⟨0, by decide⟩) ⟨7, 15, by decide⟩ ∧
    RatQ.eqv (rcebhTail w8Alpha w8E ⟨1, by decide⟩) ⟨9, 20, by decide⟩ ∧
    RatQ.eqv (rcebhTail w8Alpha w8E ⟨2, by decide⟩) ⟨9, 20, by decide⟩ ∧
    RatQ.lt (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨1, by decide⟩)
            (rcebhTail w8Alpha w8E ⟨1, by decide⟩) ∧
    RatQ.lt (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨2, by decide⟩)
            (rcebhTail w8Alpha w8E ⟨2, by decide⟩) ∧
    RatQ.eqv (sumFinRatQ (rcebhTail w8Alpha w8E)) ⟨41, 30, by decide⟩ ∧
    RatQ.eqv (sumFinRatQ (ruebhTail (by decide : 0 < 3) w8Alpha w8E)) RatQ.one ∧
    RatQ.eqv (lpDualObjective w8Alpha w8E w8LpDualCert) (sumFinRatQ (rcebhTail w8Alpha w8E)) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide⟩

/-- Remark 4.4 (Random-`T` Boundary): Under selective-inference condition `E[E_j * 1_{j in T}] <= 1`
    with random `T`, `RU-eBH` keeps `FDR = 1/4 <= alpha = 1/4`, whereas `E^{\overline{eBH}}_T`
    has `E[E^{\overline{eBH}}_T] = 3/2 > 1` and `RC-eBH` breaches `FDR = 5/16 > 1/4 = alpha`. -/
theorem rem44_random_T_rcebh_fails_while_ruebh_holds :
    -- Selective-inference condition holds for both hypotheses:
    RatQ.le (sumFinRatQ (fun w : Fin 2 => RatQ.mul (rem44StateProb w) (RatQ.mul (rem44E0 w) (rem44T0 w)))) RatQ.one ∧
    RatQ.le (sumFinRatQ (fun w : Fin 2 => RatQ.mul (rem44StateProb w) (RatQ.mul (rem44E1 w) (rem44T1 w)))) RatQ.one ∧
    -- Yet mean e-collection `(1/|T|) sum_{j in T} E_j` has expectation `3/2 > 1`:
    RatQ.eqv (RatQ.add (RatQ.mul ecHalf ecTwo) (RatQ.mul ecHalf RatQ.one)) ⟨3, 2, by decide⟩ ∧
    RatQ.lt RatQ.one (RatQ.add (RatQ.mul ecHalf ecTwo) (RatQ.mul ecHalf RatQ.one)) ∧
    -- State 0 (p=1/2): T = {0}, E = (2, 4), ordered (4, 2); RC-eBH charges c_1 = 3/8, RU-eBH c*_1 = 1/4.
    -- State 1 (p=1/2): T = {0, 1}, E = (0, 2), ordered (2, 0); both have c_0 + c_1 = 1/4.
    -- Overall: RU-eBH FDR = 1/4 <= alpha = 1/4, whereas RC-eBH FDR = 5/16 > 1/4 = alpha.
    let eState0 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => RatQ.ofInt 4 | ⟨1, _⟩ => ecTwo
    let eState1 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => ecTwo | ⟨1, _⟩ => RatQ.zero
    -- RC-eBH expected FDP across the two random-T states:
    let fdpRc0 := rcebhCharge rem44Alpha eState0 ⟨1, by decide⟩
    let fdpRc1 := RatQ.add (rcebhCharge rem44Alpha eState1 ⟨0, by decide⟩)
                           (rcebhCharge rem44Alpha eState1 ⟨1, by decide⟩)
    let fdrRc := RatQ.add (RatQ.mul ecHalf fdpRc0) (RatQ.mul ecHalf fdpRc1)
    -- RU-eBH expected FDP across the same two random-T states:
    let fdpRu0 := boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState0) ⟨1, by decide⟩
    let fdpRu1 := RatQ.add (boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState1) ⟨0, by decide⟩)
                           (boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState1) ⟨1, by decide⟩)
    let fdrRu := RatQ.add (RatQ.mul ecHalf fdpRu0) (RatQ.mul ecHalf fdpRu1)
    RatQ.eqv fdrRu rem44Alpha ∧
    RatQ.le fdrRu rem44Alpha ∧
    RatQ.eqv fdrRc ⟨5, 16, by decide⟩ ∧
    RatQ.lt rem44Alpha fdrRc := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end EClosureCert.Proofs
