/-
  Challenge — Palomar Mirror of Headline P1-P5 Theorems, Sharpness Witnesses, BugCerts & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` and pinned with
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axioms strictly <= {propext}.
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open EClosureCert
open EClosureCert.Spec
open EClosureCert.Core
open EClosureCert.Proofs
open EClosureCert.BugInjection

/-! ### P1: Generalized e-Closure (Thm. 2.1, Eqs. 2.1-2.7), Conditional Recertification (Prop. 2.2) & W1-W2 -/

example {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (hValid : IsValidECollection dp E)
    (sel : Fin m → A) (hSel : ∀ x, certMenu dp E x (sel x)) :
    ∀ s t (P : FinDist m), dp.inClass s P →
      RatQ.le (finExp P (fun x => dp.loss s t (sel x) x)) (dp.alpha s t) :=
  thm21_certified_selection_valid dp E hValid sel hSel

example {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (hValid : IsValidECollection dp E)
    (g : S → T → Fin m → RatQ) (hEnv : IsMenuEnvelope dp (certMenu dp E) g) :
    ∀ s t (P : FinDist m), dp.inClass s P →
      RatQ.le (finExp P (g s t)) (dp.alpha s t) :=
  thm21_certified_menu_envelope_bound dp E hValid g hEnv

example {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hValid : IsValidMenu dp M g) (s : S) (t : T) (P : FinDist m) (hP : dp.inClass s P) :
    ValidEValSpec P.prob (canonicalE dp g s t) :=
  thm21_canonical_e_valid_spec dp M g hValid s t P hP

example {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hEnv : IsMenuEnvelope dp M g) :
    IsValidMenu dp M g ↔
      ∃ E : S → T → Fin m → RatQ,
        IsValidECollection dp E ∧
        ∀ x a, M x a → CertifiedActionSpec (fun s t => dp.loss s t a x) dp.alpha (fun s t => E s t x) :=
  thm21_valid_menu_iff_certified dp M g hEnv

example {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A) :
    EClosureLawsSpec (menuClosure dp) :=
  thm21_closure_laws dp

example {m : Nat} {S T A : Type}
    (dp : DecisionProblem m S T A) (E : S → T → Fin m → RatQ)
    (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ)
    (hEq : ∀ x a, M x a ↔ certMenu dp E x a)
    (hEnv : IsMenuEnvelope dp M g) :
    ∀ x a, M x a ↔ certMenu dp (canonicalE dp g) x a :=
  thm21_eq27_certified_fixed_point dp E M g hEq hEnv

example {k : Nat} (pV gCond hBound bBound wCond : Fin k → RatQ) (alpha : RatQ) :
    CondRecertSpec pV gCond hBound bBound wCond alpha :=
  prop22_conditional_recertification_spec pV gCond hBound bBound wCond alpha

example {k : Nat} (m : CondRecertModel k) :
    ValidEValSpec m.pV.prob
      (fun v => RatQ.divPos (RatQ.add (m.gCond v) (m.wCond v)) m.alpha m.alpha_pos) ∧
    (∀ v : Fin k, RatQ.le (m.gCond v) (RatQ.add (m.gCond v) (m.wCond v))) :=
  prop22_recertified_evalue_valid m

example :
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Evals i))) ⟨3, 2, by decide⟩ ∧
    RatQ.lt RatQ.one (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Evals i))) ∧
    (∀ i : Fin 2, RatQ.le (w1Losses i) (RatQ.mul w1Alpha (w1Evals i))) ∧
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) ⟨7, 64, by decide⟩ ∧
    RatQ.lt w1Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) :=
  w1_invalid_evalue_breaches_risk

example :
    RatQ.lt (RatQ.sub (w2B ⟨0, by decide⟩) (w2H ⟨0, by decide⟩)) (w2W ⟨0, by decide⟩) ∧
    RatQ.eqv (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) RatQ.one ∧
    RatQ.lt w2Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) :=
  w2_overspend_breaches_recert

/-! ### P2: LOO CRC Recertification (Lem. 3.1, Thm. 3.2), Convex Contraction (Lem. B.2, Thm. 3.5, Prop. 3.6), Table 1 & W3-W4 -/

example {n : Nat} (losses : Fin (n + 1) → RatQ) (alpha : RatQ) :
    RatQ.le (RatQ.divPos (crcTotalLoss losses) (ecOfNat (n + 1)) (ecOfNat_pos (n + 1) (Nat.zero_lt_succ n)))
            alpha ↔
    LooCrcValidSpec losses alpha :=
  lem31_loo_validity_iff losses alpha

example {n : Nat} (r : Fin (n + 1) → RatQ) (alpha : RatQ) :
    RatQ.eqv (sumFinRatQ (crcEqualBudget r alpha)) (RatQ.mul (ecOfNat (n + 1)) alpha) :=
  thm32_equal_share_budgets_sum r alpha

example {n : Nat} (rA rNew : Fin (n + 1) → RatQ) (alpha : RatQ)
    (hStep : ∀ i : Fin (n + 1), RatQ.le (RatQ.sub (rNew i) (rA i)) (crcEqualShare rA alpha)) :
    LooCrcValidSpec rNew alpha :=
  thm32_equal_share_recert_valid rA rNew alpha hStep

example {n : Nat} {Z T : Type}
    (F : ConvexLossFamily Z T)
    (z : Fin (n + 1) → Z) (aAct cAct : Fin (n + 1) → RatQ)
    (hDom : ∀ i, RatQ.le F.lamLo (cAct i) ∧ RatQ.le (cAct i) (aAct i) ∧ RatQ.le (aAct i) F.lamHi)
    (hValidC : ∀ t : T, LooCrcValidSpec (fun i => F.loss t (z i) (cAct i)) (F.alpha t))
    (idx : Fin (n + 1)) (t : T) :
    RatQ.le
      (RatQ.sub (F.loss t (z idx) (crcInterp n (aAct idx) (cAct idx)))
                (F.loss t (z idx) (aAct idx)))
      (crcEqualShare (fun i => F.loss t (z i) (aAct i)) (F.alpha t)) :=
  lemB2_prop36_convex_one_step_feasible F z aAct cAct hDom hValidC idx t

example (n : Nat) (aSeq : Nat → RatQ) (aInf lamLo lamHi : RatQ)
    (hDom : RatQ.le lamLo aInf ∧ RatQ.le (aSeq 0) lamHi)
    (hGeInf : ∀ k, RatQ.le aInf (aSeq k))
    (hContract : ∀ k, RatQ.le (aSeq (k + 1)) (crcInterp n (aSeq k) aInf)) :
    ∀ k : Nat, ConvexContractionRateSpec (aSeq k) aInf (aSeq 0) lamLo lamHi (ecPowQ (crcRho n) k) :=
  thm35_prop36_geometric_contraction_rate n aSeq aInf lamLo lamHi hDom hGeInf hContract

example (n : Nat) {D : Type}
    (valid : (D → RatQ) → Prop)
    (R : (D → RatQ) → (D → RatQ))
    (A : D → RatQ) (hValidA : valid A)
    (hRValid : valid (R A))
    (hRLe : ∀ d, RatQ.le (R A d) (A d))
    (hLemB2 : ∀ C, valid C → (∀ d, RatQ.le (C d) (A d)) →
      ∀ d, RatQ.le (R A d) (crcInterp n (A d) (C d))) :
    (∀ C, valid C → (∀ d, RatQ.le (C d) (A d)) → ∀ d, RatQ.eqv (C d) (A d)) ↔
    (∀ d, RatQ.eqv (R A d) (A d)) :=
  thm35_fixed_point_iff_admissible n valid R A hValidA hRValid hRLe hLemB2

example :
    twoTypeValid twoTypeCrc ∧
    twoTypeValid twoTypeEnv ∧
    twoTypeValid twoTypeLimit ∧
    twoTypeValid twoTypeAltAdmissible ∧
    RatQ.eqv (twoTypeIter 1).aHH ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 1).aHL ⟨23, 60, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 1).aLL ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aHH ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aHL ⟨17, 45, by decide⟩ ∧
    RatQ.eqv (twoTypeIter 2).aLL ⟨31, 180, by decide⟩ :=
  twoType_table1_exact_values

example (C : TwoTypeCtrl) (hVal : twoTypeValid C)
    (hLe : RatQ.le C.aHH twoTypeLimit.aHH ∧ RatQ.le C.aHL twoTypeLimit.aHL ∧ RatQ.le C.aLL twoTypeLimit.aLL) :
    RatQ.eqv C.aHH twoTypeLimit.aHH ∧ RatQ.eqv C.aHL twoTypeLimit.aHL ∧ RatQ.eqv C.aLL twoTypeLimit.aLL :=
  twoType_limit_admissible C hVal hLe

example :
    LooCrcValidSpec w3BaseLosses w3Alpha ∧
    RatQ.eqv (crcTotalLoss w3BaseLosses) ⟨3, 4, by decide⟩ ∧
    RatQ.eqv (crcUnusedBudget w3BaseLosses w3Alpha) ⟨3, 4, by decide⟩ ∧
    (∀ i : Fin 3, RatQ.le (RatQ.sub (w3NaiveLosses i) (w3BaseLosses i))
                          (crcUnusedBudget w3BaseLosses w3Alpha)) ∧
    RatQ.eqv (crcTotalLoss w3NaiveLosses) ⟨15, 8, by decide⟩ ∧
    ¬ LooCrcValidSpec w3NaiveLosses w3Alpha :=
  w3_missing_share_breaches_loo

example :
    twoTypeValid twoTypeLimit ∧
    twoTypeValid twoTypeAltAdmissible ∧
    RatQ.lt twoTypeLimit.aHL twoTypeAltAdmissible.aHL ∧
    RatQ.lt twoTypeAltAdmissible.aLL twoTypeLimit.aLL ∧
    RatQ.eqv (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin))
             ⟨61, 40, by decide⟩ ∧
    RatQ.lt ⟨3, 2, by decide⟩ (RatQ.add (twoTypeU twoTypePointwiseMin) (twoTypeV twoTypePointwiseMin)) ∧
    ¬ twoTypeValid twoTypePointwiseMin :=
  w4_incomparable_admissible_min_breaks_HLL

/-! ### P3: Nonconvex Sweep (Prop. 3.7, W5) & Charge Accounting (Secs. 4.1-4.3, W6) -/

example {n : Nat} (nu : Nat) (tOld lNew lOld alpha : RatQ) :
    RatQ.le (RatQ.add tOld (RatQ.mul (ecOfNat (nu + 1)) (RatQ.sub lNew lOld)))
            (RatQ.mul (ecOfNat (n + 1)) alpha) ↔
    NonconvexCountUpdateSpec nu lNew lOld
      (RatQ.sub (RatQ.mul (ecOfNat (n + 1)) alpha) tOld) :=
  prop37_count_weighted_update_iff nu tOld lNew lOld alpha

example :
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
    RatQ.lt sweep.aLL twoTypeEnv.aLL :=
  w5_discrete_grid_fixed_point_trap

example {K : Nat} (c b : Fin K → RatQ) :
    (∀ ind : Fin K → RatQ,
      (∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) →
      RatQ.le (sumFinRatQ (fun i => RatQ.mul (ind i) (c i)))
              (sumFinRatQ (fun i => RatQ.mul (ind i) (b i)))) ↔
    (∀ i : Fin K, RatQ.le (c i) (b i)) :=
  sec41_ebh_singleton_collapse c b

example {K : Nat} (pk : Fin K → RatQ) (r : Fin K) :
    ChargeAccountingSpec
      (boostTail pk r)
      (ecOfNat (r.val + 1))
      (boostCharge pk r)
      (sumFinRatQ (fun j : Fin K => if r.val < j.val then boostCharge pk j else RatQ.zero)) :=
  sec43_charge_accounting_identity pk r

example {K : Nat} (pk : Fin K → RatQ) :
    RatQ.eqv (boostExpRej pk) (sumFinRatQ (boostTail pk)) ∧
    RatQ.eqv (boostExpRej pk)
      (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1)) (boostCharge pk r))) ∧
    RatQ.eqv (boostExpRej pk)
      (sumFinRatQ (fun s : Fin K =>
        RatQ.mul (if s.val = 0 then RatQ.one else ecTwo) (boostCumCharge pk s))) :=
  sec43_expected_rejections_identities pk

example :
    RatQ.eqv (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ⟨1, 5, by decide⟩ ∧
    RatQ.eqv (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ⟨3, 10, by decide⟩ ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) :=
  w6_uebh_unused_slack

/-! ### P4: Randomized e-BH — Prop. 4.1 (RU-eBH), Prop. 4.2 (RC-eBH Minorant & LP Duality), W7, W8 & Rem. 4.4 -/

example {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e) :
    (∀ k : Fin K, RatQ.le RatQ.zero (ruebhPk hK alpha e k)) ∧
    RatQ.le (sumFinRatQ (ruebhPk hK alpha e)) RatQ.one ∧
    (∀ r : Fin K, RatQ.eqv (boostTail (ruebhPk hK alpha e) r) (ruebhTail hK alpha e r)) ∧
    InEbhMenu hK alpha e (ruebhPk hK alpha e) :=
  lemC1_prop41_ruebh_valid_and_tails hK alpha hAlpha e hOrd

example {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e) :
    RuebhOptimalSpec
      (ruebhTail hK alpha e)
      (uebhTail hK alpha e)
      (boostCharge (ruebhPk hK alpha e))
      (fun r => RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)) (e r)) :=
  prop41_ruebh_dominates_uebh hK alpha hAlpha e hOrd

example {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (e : Fin K → RatQ) (p : BoostingDist K) (hMenu : InEbhMenu hK alpha e p.pk) (r : Fin K) :
    RatQ.le (boostTail p.pk r) (ruebhTail hK alpha e r) :=
  prop41_ruebh_stochastically_largest hK alpha e p hMenu r

example {K : Nat} (alpha : RatQ) (hAlpha : RatQ.lt RatQ.zero alpha)
    (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S)
    (r r' : Fin K) (hrr' : r.val < r'.val) :
    let c : Nat → RatQ := fun i => RatQ.sub (S i) (S (i + 1))
    RatQ.le (RatQ.mul (ecOfNat (K - 1 - r.val)) (RatQ.sub (c r.val) (c r'.val)))
            (RatQ.mul alpha (RatQ.sub (e r) (e r'))) :=
  lemC6_slope_difference_bound alpha hAlpha e hOrd S hM r r' hrr'

example {K : Nat} (alpha : RatQ) (hAlpha : RatQ.lt RatQ.zero alpha)
    (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) :
    RcebhSubsetValidSpec (fun r : Fin K => RatQ.sub (S r.val) (S (r.val + 1))) e alpha :=
  prop42_rcebh_all_subsets_valid alpha hAlpha e hOrd S hM

example {K : Nat} (hK : 0 < K) (alpha : RatQ)
    (hAlpha : RatQ.lt RatQ.zero alpha) (e : Fin K → RatQ) (hOrd : IsOrderedNonneg e)
    (S : Nat → RatQ) (hM : IsGreatestConvexMinorant alpha e S) (r : Fin K) :
    RatQ.le (ruebhTail hK alpha e r)
            (RatQ.sub (RatQ.mul (ecOfNat (r.val + 1)) (S r.val))
                      (RatQ.mul (ecOfNat r.val) (S (r.val + 1)))) :=
  prop42_rcebh_dominates_ruebh hK alpha hAlpha e hOrd S hM r

example {K M : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (cert : LpDualCert K) (Q : FinDist M)
    (sizeR : Fin M → Nat)
    (hSizeLeK : ∀ i : Fin M, sizeR i ≤ K)
    (sufFdp : Fin M → Fin K → RatQ)
    (hFdpGe : ∀ (i : Fin M) (s : Fin K) (hPos : 0 < sizeR i), s.val < sizeR i →
      RatQ.le
        (RatQ.divPos (ecOfNat (sizeR i - s.val)) (ecOfNat (sizeR i)) (ecOfNat_pos (sizeR i) hPos))
        (sufFdp i s))
    (hFdpNN : ∀ (i : Fin M) (s : Fin K), RatQ.le RatQ.zero (sufFdp i s))
    (hCert : ∀ s : Fin K, RatQ.le (finExp Q (fun i => sufFdp i s)) (RatQ.mul alpha (tailMean e s)))
    (expRcebh : RatQ) (hZeroGap : RatQ.eqv (lpDualObjective alpha e cert) expRcebh) :
    RcebhLpDualOptSpec (finExp Q (fun i => ecOfNat (sizeR i))) expRcebh :=
  prop42_rcebh_lp_duality_optimality alpha e cert Q sizeR hSizeLeK sufFdp hFdpGe hFdpNN hCert expRcebh hZeroGap

example :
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
    RatQ.eqv (lpDualObjective w8Alpha w8E w8LpDualCert) (sumFinRatQ (rcebhTail w8Alpha w8E)) :=
  w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap

example :
    RatQ.le (sumFinRatQ (fun w : Fin 2 => RatQ.mul (rem44StateProb w) (RatQ.mul (rem44E0 w) (rem44T0 w)))) RatQ.one ∧
    RatQ.le (sumFinRatQ (fun w : Fin 2 => RatQ.mul (rem44StateProb w) (RatQ.mul (rem44E1 w) (rem44T1 w)))) RatQ.one ∧
    RatQ.eqv (RatQ.add (RatQ.mul ecHalf ecTwo) (RatQ.mul ecHalf RatQ.one)) ⟨3, 2, by decide⟩ ∧
    RatQ.lt RatQ.one (RatQ.add (RatQ.mul ecHalf ecTwo) (RatQ.mul ecHalf RatQ.one)) ∧
    let eState0 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => RatQ.ofInt 4 | ⟨1, _⟩ => ecTwo
    let eState1 : Fin 2 → RatQ := fun i => match i with | ⟨0, _⟩ => ecTwo | ⟨1, _⟩ => RatQ.zero
    let fdpRc0 := rcebhCharge rem44Alpha eState0 ⟨1, by decide⟩
    let fdpRc1 := RatQ.add (rcebhCharge rem44Alpha eState1 ⟨0, by decide⟩)
                           (rcebhCharge rem44Alpha eState1 ⟨1, by decide⟩)
    let fdrRc := RatQ.add (RatQ.mul ecHalf fdpRc0) (RatQ.mul ecHalf fdpRc1)
    let fdpRu0 := boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState0) ⟨1, by decide⟩
    let fdpRu1 := RatQ.add (boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState1) ⟨0, by decide⟩)
                           (boostCharge (ruebhPk (by decide : 0 < 2) rem44Alpha eState1) ⟨1, by decide⟩)
    let fdrRu := RatQ.add (RatQ.mul ecHalf fdpRu0) (RatQ.mul ecHalf fdpRu1)
    RatQ.eqv fdrRu rem44Alpha ∧
    RatQ.le fdrRu rem44Alpha ∧
    RatQ.eqv fdrRc ⟨5, 16, by decide⟩ ∧
    RatQ.lt rem44Alpha fdrRc :=
  rem44_random_T_rcebh_fails_while_ruebh_holds

/-! ### P5: Compositional Safety (EC09), Dual-TCB (EC10), Outward Interval Gate, Pairwise W1-W8, 8 BugCerts & Capstone -/

example (ivLhs ivRhs : RatInterval) (lhs rhs : RatQ)
    (hL : InInterval ivLhs lhs) (hR : InInterval ivRhs rhs) :
    (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedValid → RatQ.le lhs rhs) ∧
    (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedInvalid → RatQ.lt rhs lhs) ∧
    ¬ (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedValid ∧
       outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedInvalid) :=
  outwardLeGate_sound ivLhs ivRhs lhs rhs hL hR

example (vals caps : List RatQ) (h : checkAllUpperBounds vals caps = true) :
    vals.length = caps.length ∧
    ∀ (i : Nat) (hv : i < vals.length) (hc : i < caps.length),
      RatQ.le vals[i] caps[i] :=
  checkAllUpperBounds_sound vals caps h

example (tier1 owned vendor : Nat) :
    DualTcbDominanceSpec tier1 owned vendor :=
  ec10_dual_tcb_dominance tier1 owned vendor

example :
    ∀ (i j : Nat) (hi : i < w1ToW8Tags.length) (hj : j < w1ToW8Tags.length),
      i < j → w1ToW8Tags[i].defectId < w1ToW8Tags[j].defectId :=
  pairwise_w1_to_w8_strictly_distinct

example : allSlotsPass ecAllBugSlots = true ∧ ecAllBugSlots.length = 8 :=
  ec_all_eight_bug_slots_verified

example :
    (¬ ∀ x, B01.b01BuggySafe x = true) ∧
    (¬ ∀ x, B02.b02BuggySafe x = true) ∧
    (¬ ∀ x, B03.b03BuggySafe x = true) ∧
    (¬ ∀ p, B04.b04BuggySafe p = true) ∧
    (¬ ∀ c, B05.b05BuggySafe c = true) ∧
    (¬ ∀ x, B06.b06BuggySafe x = true) ∧
    (¬ ∀ x, B07.b07BuggySafe x = true) ∧
    (¬ ∀ x, B08.b08BuggySafe x = true) :=
  ec_all_eight_bugs_disproved

example :
    RatQ.lt w1Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) ∧
    RatQ.lt w2Alpha (sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) ∧
    twoTypeValid twoTypeLimit ∧
    ¬ twoTypeValid twoTypePointwiseMin ∧
    ¬ LooCrcValidSpec w3NaiveLosses w3Alpha ∧
    twoTypeValid (twoTypeGridProp37Sweep twoTypeEnv) ∧
    RatQ.lt (twoTypeGridProp37Sweep twoTypeEnv).aLL twoTypeEnv.aLL ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ∧
    RatQ.lt (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨1, by decide⟩)
            (rcebhTail w8Alpha w8E ⟨1, by decide⟩) ∧
    RatQ.eqv (lpDualObjective w8Alpha w8E w8LpDualCert) (sumFinRatQ (rcebhTail w8Alpha w8E)) ∧
    tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.fullRepoLoc ∧
    ¬ (tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass ecAllBugSlots = true :=
  eclosurecert_frontier_complete_pack

/-! ### Palomar `#print axioms` Pins (42 Headline Theorems, Strictly `<= {propext}`) -/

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

/-- info: 'EClosureCert.Proofs.lem31_loo_validity_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lem31_loo_validity_iff

/-- info: 'EClosureCert.Proofs.thm32_equal_share_budgets_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm32_equal_share_budgets_sum

/-- info: 'EClosureCert.Proofs.thm32_equal_share_recert_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.thm32_equal_share_recert_valid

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

/-- info: 'EClosureCert.Proofs.prop37_count_weighted_update_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop37_count_weighted_update_iff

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

/-- info: 'EClosureCert.Proofs.lemC1_prop41_ruebh_valid_and_tails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC1_prop41_ruebh_valid_and_tails

/-- info: 'EClosureCert.Proofs.prop41_ruebh_dominates_uebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop41_ruebh_dominates_uebh

/-- info: 'EClosureCert.Proofs.prop41_ruebh_stochastically_largest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop41_ruebh_stochastically_largest

/-- info: 'EClosureCert.Proofs.lemC6_slope_difference_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.lemC6_slope_difference_bound

/-- info: 'EClosureCert.Proofs.prop42_rcebh_all_subsets_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_all_subsets_valid

/-- info: 'EClosureCert.Proofs.prop42_rcebh_dominates_ruebh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_dominates_ruebh

/-- info: 'EClosureCert.Proofs.prop42_rcebh_lp_duality_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.prop42_rcebh_lp_duality_optimality

/-- info: 'EClosureCert.Proofs.w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap

/-- info: 'EClosureCert.Proofs.rem44_random_T_rcebh_fails_while_ruebh_holds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.rem44_random_T_rcebh_fails_while_ruebh_holds

/-- info: 'EClosureCert.Proofs.outwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.outwardLeGate_sound

/-- info: 'EClosureCert.Proofs.checkAllUpperBounds_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.checkAllUpperBounds_sound

/-- info: 'EClosureCert.Proofs.ec10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.ec10_dual_tcb_dominance

/-- info: 'EClosureCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'EClosureCert.BugInjection.ec_all_eight_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.ec_all_eight_bug_slots_verified

/-- info: 'EClosureCert.BugInjection.ec_all_eight_bugs_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.BugInjection.ec_all_eight_bugs_disproved

/-- info: 'EClosureCert.eclosurecert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EClosureCert.eclosurecert_frontier_complete_pack
