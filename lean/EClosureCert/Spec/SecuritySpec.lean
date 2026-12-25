/-
  EClosureCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean v1.6.0 excluded).
  All predicates are pure declarative propositions over ConstellationCore.RatQ & LinAlg
  (zero `ite` inside Props, zero calls to Tier-2 solver functions in hypotheses).
-/
import Vendor.ConstellationCoreSingle

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- P1 (Eq. 2.2): Finite-support e-value validity `E_P[E] <= 1` with `E >= 0`. -/
def ValidEValSpec {m : Nat} (probs vals : Fin m → RatQ) : Prop :=
  (∀ i : Fin m, RatQ.le RatQ.zero (probs i) ∧ RatQ.le RatQ.zero (vals i)) ∧
  RatQ.eqv (sumFinRatQ probs) RatQ.one ∧
  RatQ.le (sumFinRatQ (fun i => RatQ.mul (probs i) (vals i))) RatQ.one

/-- P1 (Eq. 2.3): Action certification `L_t(s, a; x) <= alpha_t(s) * E_{s,t}(x)`. -/
def CertifiedActionSpec {S T : Type} (loss alpha evals : S → T → RatQ) : Prop :=
  ∀ (s : S) (t : T), RatQ.le (loss s t) (RatQ.mul (alpha s t) (evals s t))

/-- P1 (Thm. 2.1, Eqs. 2.5-2.7): Closure operator extensivity, monotonicity & idempotence. -/
def EClosureLawsSpec {X A : Type} (close : (X → A → Prop) → (X → A → Prop)) : Prop :=
  (∀ M x a, M x a → close M x a) ∧
  (∀ M1 M2, (∀ x a, M1 x a → M2 x a) → ∀ x a, close M1 x a → close M2 x a) ∧
  (∀ M x a, close (close M) x a ↔ close M x a)

/-- P1 (Prop. 2.2, Eqs. 2.8-2.9): Conditional recertification budget conservation. -/
def CondRecertSpec {m : Nat}
    (pV gCond hBound bBound wCond : Fin m → RatQ) (alpha : RatQ) : Prop :=
  (∀ i : Fin m, RatQ.le RatQ.zero (pV i)) →
  (∀ i : Fin m, RatQ.le (gCond i) (hBound i) ∧ RatQ.le (hBound i) (bBound i)) →
  (∀ i : Fin m, RatQ.le RatQ.zero (wCond i) ∧ RatQ.le (wCond i) (RatQ.sub (bBound i) (hBound i))) →
  RatQ.le (sumFinRatQ (fun i => RatQ.mul (pV i) (bBound i))) alpha →
  RatQ.le (sumFinRatQ (fun i => RatQ.mul (pV i) (RatQ.add (gCond i) (wCond i)))) alpha

/-- P2 (Lem. 3.1 & Thm. 3.2, Eq. 3.5): Exact LOO validity `T_A(S) <= (n + 1) * alpha`. -/
def LooCrcValidSpec {n : Nat} (losses : Fin (n + 1) → RatQ) (alpha : RatQ) : Prop :=
  RatQ.le (sumFinRatQ losses) (RatQ.mul (RatQ.ofInt ((n + 1 : Nat) : Int)) alpha)

/-- P2 (Thm. 3.5 & Prop. 3.6, Eq. 3.9): Geometric contraction `0 <= A^(k) - A* <= rho^k (A^(0) - A*)`. -/
def ConvexContractionRateSpec (aK aInf a0 lamLo lamHi rhoPow : RatQ) : Prop :=
  RatQ.le RatQ.zero (RatQ.sub aK aInf) ∧
  RatQ.le (RatQ.sub aK aInf) (RatQ.mul rhoPow (RatQ.sub a0 aInf)) ∧
  RatQ.le (RatQ.sub aK aInf) (RatQ.mul rhoPow (RatQ.sub lamHi lamLo))

/-- P3 (Prop. 3.7, Eq. 3.13): Count-weighted nonconvex single-multiset budget constraint. -/
def NonconvexCountUpdateSpec (nu : Nat) (lNew lOld delta : RatQ) : Prop :=
  RatQ.le (RatQ.mul (RatQ.ofInt ((nu + 1 : Nat) : Int)) (RatQ.sub lNew lOld)) delta

/-- P3 (Sec. 4.3): Exact charge accounting identity `P(k >= r) = r * c_[r] + sum_{j>r} c_[j]`. -/
def ChargeAccountingSpec (tailR rQ chargeR tailBelow : RatQ) : Prop :=
  RatQ.eqv tailR (RatQ.add (RatQ.mul rQ chargeR) tailBelow)

/-- P4 (Prop. 4.1, Eqs. 4.4-4.5): RU-eBH menu validity and pointwise dominance over U-eBH. -/
def RuebhOptimalSpec {K : Nat} (qStar qUebh charges budgets : Fin K → RatQ) : Prop :=
  (∀ i : Fin K, RatQ.le (charges i) (budgets i)) ∧
  (∀ i : Fin K, RatQ.le (qUebh i) (qStar i))

/-- P4 (Prop. 4.2, Eq. 4.7): All `2^K - 1` nonempty subset charge bounds for closed e-BH. -/
def RcebhSubsetValidSpec {K : Nat} (charges evals : Fin K → RatQ) (alpha : RatQ) : Prop :=
  ∀ (ind : Fin K → RatQ),
    (∀ i : Fin K, ind i = RatQ.zero ∨ ind i = RatQ.one) →
    RatQ.lt RatQ.zero (sumFinRatQ ind) →
    RatQ.le
      (RatQ.mul (sumFinRatQ ind) (sumFinRatQ (fun i => RatQ.mul (ind i) (charges i))))
      (RatQ.mul alpha (sumFinRatQ (fun i => RatQ.mul (ind i) (evals i))))

/-- P4 (Prop. 4.2(iii)): LP-duality optimality `E_Q[|R|] <= E[kappa^#]` over certified rules. -/
def RcebhLpDualOptSpec (expQ expRcebh : RatQ) : Prop :=
  RatQ.le expQ expRcebh

/-- P5 (Anti-Goodhart Dual TCB): Ex-vendor Tier-1 `<= 5%` strictly dominates inclusive TCB. -/
def DualTcbDominanceSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end EClosureCert.Spec
