/-
  EClosureCert.Spec.GeneralizedEClosure — Pillar 1 Tier-2 Models (Sec. 2: Thm. 2.1, Prop. 2.2)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Core

/-- Finite-support probability distribution over `Fin m`. -/
structure FinDist (m : Nat) where
  prob : Fin m → RatQ
  nonneg : ∀ i : Fin m, RatQ.le RatQ.zero (prob i)
  sum_one : RatQ.eqv (sumFinRatQ prob) RatQ.one

/-- Exact finite-support expectation `E_P[f] = sum_i p_i * f_i`. -/
def finExp {m : Nat} (P : FinDist m) (f : Fin m → RatQ) : RatQ :=
  sumFinRatQ (fun i => RatQ.mul (P.prob i) (f i))

/-- General decision problem over finite observation space `Fin m`, arbitrary state/risk/action types. -/
structure DecisionProblem (m : Nat) (S T A : Type) where
  loss : S → T → A → Fin m → RatQ
  loss_nonneg : ∀ s t a x, RatQ.le RatQ.zero (loss s t a x)
  alpha : S → T → RatQ
  alpha_pos : ∀ s t, RatQ.lt RatQ.zero (alpha s t)
  inClass : S → FinDist m → Prop

/-- An e-collection `E_{s,t}(x) >= 0` with `E_P[E_{s,t}] <= 1` for all `s, P in P_s, t` (Eq. 2.2). -/
def IsValidECollection {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (E : S → T → Fin m → RatQ) : Prop :=
  (∀ s t x, RatQ.le RatQ.zero (E s t x)) ∧
  (∀ s t (P : FinDist m), dp.inClass s P → RatQ.le (finExp P (E s t)) RatQ.one)

/-- Certified menu `C_alpha(E; x)` (Eq. 2.3). -/
def certMenu {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (E : S → T → Fin m → RatQ) (x : Fin m) (a : A) : Prop :=
  ∀ s t, RatQ.le (dp.loss s t a x) (RatQ.mul (dp.alpha s t) (E s t x))

/-- Envelope predicate: `g_{s,t}(x)` is the exact supremum (least upper bound) of `L_t(s, a; x)` over `a in M(x)` (Eq. 2.4). -/
def IsMenuEnvelope {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ) : Prop :=
  (∀ s t x, RatQ.le RatQ.zero (g s t x)) ∧
  (∀ s t x a, M x a → RatQ.le (dp.loss s t a x) (g s t x)) ∧
  (∀ s t x u, (∀ a, M x a → RatQ.le (dp.loss s t a x) u) → RatQ.le (g s t x) u)

/-- Canonical e-collection `E^M_{s,t}(x) = g^M_{s,t}(x) / alpha_t(s)` (Eq. 2.4). -/
def canonicalE {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (g : S → T → Fin m → RatQ) (s : S) (t : T) (x : Fin m) : RatQ :=
  RatQ.divPos (g s t x) (dp.alpha s t) (dp.alpha_pos s t)

/-- Valid menu with envelope `g`: `E_P[g_{s,t}(X)] <= alpha_t(s)` for all `s, P in P_s, t`. -/
def IsValidMenu {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (M : Fin m → A → Prop) (g : S → T → Fin m → RatQ) : Prop :=
  IsMenuEnvelope dp M g ∧
  ∀ s t (P : FinDist m), dp.inClass s P → RatQ.le (finExp P (g s t)) (dp.alpha s t)

/-- Menu loss closure `overline{M}(x)` without requiring real-valued suprema (Eq. 2.5):
    every action whose loss never exceeds any upper bound already met by `M(x)`. -/
def menuClosure {m : Nat} {S T A : Type} (dp : DecisionProblem m S T A)
    (M : Fin m → A → Prop) (x : Fin m) (a : A) : Prop :=
  ∀ s t (u : RatQ), (∀ a', M x a' → RatQ.le (dp.loss s t a' x) u) →
    RatQ.le (dp.loss s t a x) u

/-- Conditional recertification model over finite conditioning strata `Fin k` (Prop. 2.2, Eqs. 2.8-2.9). -/
structure CondRecertModel (k : Nat) where
  pV : FinDist k
  gCond : Fin k → RatQ
  hBound : Fin k → RatQ
  bBound : Fin k → RatQ
  wCond : Fin k → RatQ
  alpha : RatQ
  alpha_pos : RatQ.lt RatQ.zero alpha
  g_nonneg : ∀ v, RatQ.le RatQ.zero (gCond v)
  g_le_h : ∀ v, RatQ.le (gCond v) (hBound v)
  h_le_b : ∀ v, RatQ.le (hBound v) (bBound v)
  b_exp_le_alpha : RatQ.le (finExp pV bBound) alpha
  w_nonneg : ∀ v, RatQ.le RatQ.zero (wCond v)
  w_le_slack : ∀ v, RatQ.le (wCond v) (RatQ.sub (bBound v) (hBound v))

/-! ### Sharpness Witnesses W1 & W2 (Exact Rational Match to Z3 Pre-Lock) -/

/-- W1: Invalid e-value `E = (3, 0)` under uniform `(1/2, 1/2)` (`E[E] = 3/2 > 1`) breaches `alpha = 1/10`. -/
def w1Alpha : RatQ := ⟨1, 10, by decide⟩
def w1Probs : Fin 2 → RatQ | ⟨0, _⟩ => ecHalf | ⟨1, _⟩ => ecHalf
def w1Evals : Fin 2 → RatQ | ⟨0, _⟩ => RatQ.ofInt 3 | ⟨1, _⟩ => RatQ.zero
def w1Losses : Fin 2 → RatQ | ⟨0, _⟩ => ⟨7, 32, by decide⟩ | ⟨1, _⟩ => RatQ.zero

/-- W2: Conditional overspend `W = (9/5, 0)` breaks `E[g + W] <= alpha = 1/5`. -/
def w2Alpha : RatQ := ⟨1, 5, by decide⟩
def w2G : Fin 2 → RatQ | ⟨0, _⟩ => ⟨1, 5, by decide⟩ | ⟨1, _⟩ => RatQ.zero
def w2H : Fin 2 → RatQ | ⟨0, _⟩ => ⟨1, 5, by decide⟩ | ⟨1, _⟩ => RatQ.zero
def w2B : Fin 2 → RatQ | ⟨0, _⟩ => ⟨1, 5, by decide⟩ | ⟨1, _⟩ => ⟨1, 5, by decide⟩
def w2W : Fin 2 → RatQ | ⟨0, _⟩ => ⟨9, 5, by decide⟩ | ⟨1, _⟩ => RatQ.zero

end EClosureCert.Spec
