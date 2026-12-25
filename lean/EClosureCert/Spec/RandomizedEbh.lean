/-
  EClosureCert.Spec.RandomizedEbh — Pillar 4 Tier-2 Models (Prop. 4.1, Prop. 4.2, Rem. 4.4)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.NonconvexAndAccounting

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Core

/-! ### 1. Exact Closed-Form RU-eBH Distribution (Lemma C.1 & Prop. 4.1) -/

/-- Exact RU-eBH point-mass `p*_{k+1} = q*_k - q*_{k+1}` (with `q*_K = 0`) (Lem. C.1). -/
def ruebhPk {K : Nat} (hK : 0 < K) (alpha : RatQ) (e : Fin K → RatQ) (k : Fin K) : RatQ :=
  if h : k.val + 1 < K then
    RatQ.sub (ruebhTail hK alpha e k) (ruebhTail hK alpha e ⟨k.val + 1, h⟩)
  else
    ruebhTail hK alpha e k

/-- Exact deterministic e-BH rejection count `max ({k : k * e_[k] >= K / alpha} U {0})` (Sec. 4.1). -/
def ebhCountAux {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < K then
      if RatQ.bleRat (ecOfNat K) (RatQ.mul alpha (RatQ.mul (ecOfNat (k + 1)) (e ⟨k, h⟩))) then
        k + 1
      else
        ebhCountAux alpha e k
    else
      ebhCountAux alpha e k

def ebhCount {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) : Nat :=
  ebhCountAux alpha e K

/-! ### 2. Exact `O(K)` Greatest Convex Minorant `S^#` & RC-eBH (Prop. 4.2, Eqs. 4.6-4.8) -/

/-- Tail mean `m_{s+1} = (1 / (K - s)) * sum_{j >= s} e_{[j+1]}` for `s : Fin K`. -/
def tailMean {K : Nat} (e : Fin K → RatQ) (s : Fin K) : RatQ :=
  RatQ.divPos (suffixSumE e s.val) (ecOfNat (K - s.val))
    (ecOfNat_pos (K - s.val) (Nat.sub_pos_of_lt s.isLt))

/-- Cap sequence `beta_s` indexed by `s : Nat` (`0 <= s <= K`, where `s = 0` is 1-based `s = 1`,
    and `s = K` is `K + 1` with `beta_{K+1} = 0`):
    `beta_0 = min(1, alpha * m_1)`, `beta_s = alpha * m_{s+1}` for `1 <= s < K`, `beta_K = 0`. -/
def rcebhBeta {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) (s : Nat) : RatQ :=
  if h : s < K then
    let val := RatQ.mul alpha (tailMean e ⟨s, h⟩)
    if s = 0 then ecMin RatQ.one val else val
  else
    RatQ.zero

/-- Non-strict right-turn / collinearity check for lower convex hull on points `(x, y)` with `x0 < x1 < x2`:
    pop `(x1, y1)` iff slope `(x0 -> x1) >= slope (x1 -> x2)`, i.e.
    `(y1 - y0) * (x2 - x1) >= (y2 - y1) * (x1 - x0)`. -/
def hullShouldPop (p0 p1 p2 : Nat × RatQ) : Bool :=
  let lhs := RatQ.mul (RatQ.sub p1.2 p0.2) (ecOfNat (p2.1 - p1.1))
  let rhs := RatQ.mul (RatQ.sub p2.2 p1.2) (ecOfNat (p1.1 - p0.1))
  RatQ.bleRat rhs lhs

/-- Pop non-strictly-convex vertices from a reversed hull stack (fuel-bounded, zero-axiom structural recursion). -/
def hullPopLoop : Nat → List (Nat × RatQ) → (Nat × RatQ) → List (Nat × RatQ)
  | 0, st, pt => pt :: st
  | fuel + 1, st, pt =>
    match st with
    | [] => [pt]
    | [p1] => [pt, p1]
    | p1 :: p0 :: rest =>
      match hullShouldPop p0 p1 pt with
      | true => hullPopLoop fuel (p0 :: rest) pt
      | false => pt :: p1 :: p0 :: rest

/-- Build the exact lower convex hull vertices in increasing x-order in `O(K)` steps. -/
def buildLowerHullAux (pts : List (Nat × RatQ)) (st : List (Nat × RatQ)) : List (Nat × RatQ) :=
  match pts with
  | [] => st.reverse
  | pt :: rest => buildLowerHullAux rest (hullPopLoop (st.length + 1) st pt)

def rcebhPoints {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) : List (Nat × RatQ) :=
  let rec go (i : Nat) (acc : List (Nat × RatQ)) : List (Nat × RatQ) :=
    match i with
    | 0 => (0, rcebhBeta alpha e 0) :: acc
    | j + 1 => go j ((j + 1, rcebhBeta alpha e (j + 1)) :: acc)
  go K []

def rcebhHullVertices {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) : List (Nat × RatQ) :=
  buildLowerHullAux (rcebhPoints alpha e) []

/-- Structurally recursive helper evaluating piecewise-linear lower convex hull at integer `s`. -/
def evalHullAux (x0 : Nat) (y0 : RatQ) (rest : List (Nat × RatQ)) (s : Nat) : RatQ :=
  match rest with
  | [] => y0
  | (x1, y1) :: tail =>
    if s ≤ x1 then
      if hdx : x0 < x1 then
        let dx := ecOfNat (x1 - x0)
        let num := RatQ.add (RatQ.mul y0 (ecOfNat (x1 - s))) (RatQ.mul y1 (ecOfNat (s - x0)))
        RatQ.divPos num dx (ecOfNat_pos (x1 - x0) (Nat.sub_pos_of_lt hdx))
      else
        y0
    else
      evalHullAux x1 y1 tail s

/-- Evaluate the piecewise-linear lower convex hull at integer index `s`. -/
def evalHullAt (verts : List (Nat × RatQ)) (s : Nat) : RatQ :=
  match verts with
  | [] => RatQ.zero
  | (x0, y0) :: rest => evalHullAux x0 y0 rest s

/-- Exact `O(K)` greatest convex minorant `S^#_s` (`0 <= s <= K`, `S^#_K = 0`). -/
def rcebhMinorant {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) (s : Nat) : RatQ :=
  evalHullAt (rcebhHullVertices alpha e) s

/-- Closed-form RC-eBH charge `c^#_r = S^#_r - S^#_{r+1}` (0-based `r : Fin K`). -/
def rcebhCharge {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) (r : Fin K) : RatQ :=
  RatQ.sub (rcebhMinorant alpha e r.val) (rcebhMinorant alpha e (r.val + 1))

/-- Closed-form RC-eBH tail `q^#_r = (r + 1) * S^#_r - r * S^#_{r+1}` (Eq. 4.8, 0-based `r : Fin K`). -/
def rcebhTail {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) (r : Fin K) : RatQ :=
  RatQ.sub
    (RatQ.mul (ecOfNat (r.val + 1)) (rcebhMinorant alpha e r.val))
    (RatQ.mul (ecOfNat r.val) (rcebhMinorant alpha e (r.val + 1)))

/-- Abstract characterization of a valid greatest convex minorant sequence `S : Nat → RatQ`
    on `{0, ..., K}` (corresponding to 1-based `{1, ..., K + 1}`) for caps `beta`. -/
structure IsGreatestConvexMinorant {K : Nat} (alpha : RatQ) (e : Fin K → RatQ)
    (S : Nat → RatQ) : Prop where
  at_end : RatQ.eqv (S K) RatQ.zero
  nonneg : ∀ s, s ≤ K → RatQ.le RatQ.zero (S s)
  le_beta : ∀ s, s ≤ K → RatQ.le (S s) (rcebhBeta alpha e s)
  convex : ∀ s, s + 2 ≤ K →
    RatQ.le (RatQ.sub (S (s + 1)) (S (s + 2))) (RatQ.sub (S s) (S (s + 1)))
  greatest : ∀ (S' : Nat → RatQ),
    RatQ.eqv (S' K) RatQ.zero →
    (∀ s, s ≤ K → RatQ.le (S' s) (rcebhBeta alpha e s)) →
    (∀ s, s + 2 ≤ K →
      RatQ.le (RatQ.sub (S' (s + 1)) (S' (s + 2))) (RatQ.sub (S' s) (S' (s + 1)))) →
    ∀ s, s ≤ K → RatQ.le (S' s) (S s)
  -- Vertex characterization: every index `r < K` lies between consecutive vertices `v <= r < w <= K`
  -- where `S` is linear on `[v, w]` and touches `beta` at `v` and `w` (Prop. 4.2 & Lem. C.6).
  vertex_span : ∀ (r : Nat), r < K →
    ∃ (v w : Nat), v ≤ r ∧ r < w ∧ w ≤ K ∧
      RatQ.eqv (S v) (rcebhBeta alpha e v) ∧
      RatQ.eqv (S w) (rcebhBeta alpha e w) ∧
      (∀ t, v ≤ t → t < w →
        RatQ.eqv (RatQ.sub (S t) (S (t + 1))) (RatQ.sub (S v) (S (v + 1))))

/-- Exact LP-dual certificate `(lambda_1..lambda_K, mu)` for Prop. 4.2(iii). -/
structure LpDualCert (K : Nat) where
  lam : Fin K → RatQ
  mu : RatQ
  lam_nonneg : ∀ s : Fin K, RatQ.le RatQ.zero (lam s)
  mu_nonneg : RatQ.le RatQ.zero mu
  -- Dual feasibility: for every `k in {1..K}`, `sum_{s=1}^k lam_s * (k - s + 1) / k + mu >= k`
  dual_feasible : ∀ k : Fin K,
    RatQ.le (ecOfNat (k.val + 1))
      (RatQ.add
        (sumFinRatQ (fun s : Fin K =>
          if s.val ≤ k.val then
            RatQ.mul (lam s)
              (RatQ.divPos (ecOfNat (k.val - s.val + 1)) (ecOfNat (k.val + 1))
                (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val)))
          else RatQ.zero))
        mu)

/-- Dual objective `sum_s lam_s * (alpha * m_{s+1}) + mu` (App. C.4(iii)). -/
def lpDualObjective {K : Nat} (alpha : RatQ) (e : Fin K → RatQ) (cert : LpDualCert K) : RatQ :=
  RatQ.add
    (sumFinRatQ (fun s : Fin K => RatQ.mul (cert.lam s) (RatQ.mul alpha (tailMean e s))))
    cert.mu

/-! ### Sharpness Witnesses W7, W8 & Remark 4.4 Random-`T` Counterexample -/

/-- W7: `e = (5, 3, 1), alpha = 1/10`: `RU-eBH` `[3/10, 7/30, 1/10]` strictly beats `U-eBH` `[1/5, 1/5, 1/10]`. -/
def w7Alpha : RatQ := ⟨1, 10, by decide⟩
def w7E : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.ofInt 5
  | ⟨1, _⟩ => RatQ.ofInt 3
  | ⟨2, _⟩ => RatQ.ofInt 1

/-- W8: `e = (8, 4, 2), alpha = 1/10`: `RC-eBH` `[7/15, 9/20, 9/20]` strictly beats `RU-eBH` `[7/15, 1/3, 1/5]`. -/
def w8Alpha : RatQ := ⟨1, 10, by decide⟩
def w8E : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.ofInt 8
  | ⟨1, _⟩ => RatQ.ofInt 4
  | ⟨2, _⟩ => RatQ.ofInt 2

/-- Exact LP-dual certificate for W8 (`e = (8, 4, 2), alpha = 1/10, K = 3`):
    `S^# = (7/15, 3/10, 3/20, 0)`, vertices `{1, 2, 4}` (0-based `{0, 1, 3}`),
    `E[kappa^#] = 7/15 + 2*(3/10 + 3/20) = 41/30`,
    dual `lam = (1, 3, 0), mu = 0`:
    `1*(7/15) + 3*(3/10) + 0 = 14/30 + 27/30 = 41/30` (exact 0 duality gap!). -/
def w8DualLam : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.one
  | ⟨1, _⟩ => RatQ.ofInt 3
  | ⟨2, _⟩ => RatQ.zero

/-- Remark 4.4 Random-`T` model (`K = 2`, 2 equiprobable joint states `omega in {0, 1}`, `alpha = 1/4`):
    State 0 (`p = 1/2`): `T = {0}` (`H_1` non-null), `E = (2, 4)` (`eOrd = (4, 2)`, null `H_0` at rank 2).
    State 1 (`p = 1/2`): `T = {0, 1}` (both null), `E = (0, 2)` (`eOrd = (2, 0)`).
    Selective-inference condition:
      `E[E_0 * 1_{0 in T}] = (1/2)*2 + (1/2)*0 = 1 <= 1`,
      `E[E_1 * 1_{1 in T}] = (1/2)*0 + (1/2)*2 = 1 <= 1`.
    Yet `E[E^{\overline{eBH}}_T] = (1/2)*2 + (1/2)*1 = 3/2 > 1`, `RC-eBH` breaches `FDR = 5/16 > 1/4 = alpha`,
    whereas `RU-eBH` maintains `FDR = 1/4 <= alpha`. -/
def rem44Alpha : RatQ := ⟨1, 4, by decide⟩
def rem44StateProb : Fin 2 → RatQ := fun _ => ecHalf
def rem44E0 : Fin 2 → RatQ | ⟨0, _⟩ => ecTwo | ⟨1, _⟩ => RatQ.zero
def rem44E1 : Fin 2 → RatQ | ⟨0, _⟩ => RatQ.ofInt 4 | ⟨1, _⟩ => ecTwo
def rem44T0 : Fin 2 → RatQ | ⟨0, _⟩ => RatQ.one | ⟨1, _⟩ => RatQ.one
def rem44T1 : Fin 2 → RatQ | ⟨0, _⟩ => RatQ.zero | ⟨1, _⟩ => RatQ.one

end EClosureCert.Spec
