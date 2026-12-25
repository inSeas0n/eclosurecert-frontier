/-
  EClosureCert.Spec.NonconvexAndAccounting — Pillar 3 Tier-2 Models (Prop. 3.7, App. B.5, Secs. 4.1-4.3)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.CrcRecertification

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Core

/-! ### 1. Nonconvex Count-Weighted Sweep & Appendix B.5 Discrete-Grid Trap (Prop. 3.7) -/

/-- Exact Appendix B.5 discrete action grid `{1/10, 1/4, 2/5, 1/2, 1}`. -/
def b5Grid : List RatQ :=
  [⟨1, 10, by decide⟩, ⟨1, 4, by decide⟩, ⟨2, 5, by decide⟩, ⟨1, 2, by decide⟩, RatQ.one]

/-- Equal-share `R` lower bounds on `(HH, HL, LL)` starting from `(1/2, 2/5, 1/4)` (App. B.5):
    `[1/2, 1/2]`, `[23/60, 2/5]`, `[1/5, 1/4]`. -/
def b5LowerHH : RatQ := ⟨1, 2, by decide⟩
def b5LowerHL : RatQ := ⟨23, 60, by decide⟩
def b5LowerLL : RatQ := ⟨1, 5, by decide⟩

/-- Pick the smallest grid element `g in grid` satisfying `lo <= g <= cur`. -/
def smallestGridInRange (lo cur : RatQ) : List RatQ → RatQ
  | [] => cur
  | g :: gs =>
    if RatQ.bleRat lo g && RatQ.bleRat g cur then
      ecMin g (smallestGridInRange lo cur gs)
    else
      smallestGridInRange lo cur gs

/-- Restricted equal-share update `R_grid` on the Appendix B.5 discrete grid. -/
def twoTypeGridRStep (c : TwoTypeCtrl) : TwoTypeCtrl :=
  let cont := twoTypeRecertStep c
  ⟨smallestGridInRange cont.aHH c.aHH b5Grid,
   smallestGridInRange cont.aHL c.aHL b5Grid,
   smallestGridInRange cont.aLL c.aLL b5Grid⟩

/-- One coordinatewise Prop. 3.7 count-weighted sweep pass on two-type grid `(HH -> HL -> LL)`:
    at `LL`, `nu_{LL}(H) = 0` so `(0 + 1) * (l(H, a) - l(H, A(LL))) <= Delta_A(HLL)` gives
    `w_LL <= 3/2 - u = 3/2 - 3/5 = 9/10`, i.e., `a_LL >= 1/10`! -/
def twoTypeGridProp37Sweep (c : TwoTypeCtrl) : TwoTypeCtrl :=
  let bgt : RatQ := ⟨3, 2, by decide⟩
  -- Visit HH: nu(H)=2 => 3 * (w - h) <= 3/2 - 3h => w <= 1/2 => aHH >= 1/2
  let h0 := twoTypeH c
  let u0 := twoTypeU c
  let v0 := twoTypeV c
  let loHH := ecMax RatQ.zero (RatQ.sub RatQ.one
    (ecMin RatQ.one (ecMin ecHalf (RatQ.sub (RatQ.mul ecTwo bgt) (RatQ.mul (RatQ.ofInt 4) u0)))))
  let aHH' := smallestGridInRange loHH c.aHH b5Grid
  let h1 := RatQ.sub RatQ.one aHH'
  -- Visit HL: nu(H)=1 => 2*(w - u) <= 3/2 - (2u + h1/2) => w <= 3/4 - h1/4;
  --           nu(L)=1 => 2*(1/2)*(w - u) <= 3/2 - (u + v0) => w <= 3/2 - v0
  let wHLMax := ecMin RatQ.one
    (ecMin (RatQ.sub ⟨3, 4, by decide⟩ (RatQ.mul ⟨1, 4, by decide⟩ h1))
           (RatQ.sub bgt v0))
  let loHL := ecMax RatQ.zero (RatQ.sub RatQ.one wHLMax)
  let aHL' := smallestGridInRange loHL c.aHL b5Grid
  let u1 := RatQ.sub RatQ.one aHL'
  -- Visit LL: nu(H)=0 => 1*(w - v) <= 3/2 - (u1 + v) => w <= 3/2 - u1;
  --           nu(L)=2 => 3*(1/2)*(w - v) <= 3/2 - (3/2)v => w <= 1
  let wLLMax := ecMin RatQ.one (RatQ.sub bgt u1)
  let loLL := ecMax RatQ.zero (RatQ.sub RatQ.one wLLMax)
  let aLL' := smallestGridInRange loLL c.aLL b5Grid
  ⟨aHH', aHL', aLL'⟩

/-! ### 2. Multiple-Testing Boosting Distributions, Charges & Tail Accounting (Secs. 4.1-4.3) -/

/-- Monotone randomized boosting distribution `p = (p_0, p_1, ..., p_K)` on `{0, ..., K}`. -/
structure BoostingDist (K : Nat) where
  p0 : RatQ
  pk : Fin K → RatQ  -- `pk i` is `p_{i+1}` (probability of exactly `i + 1` rejections)
  p0_nonneg : RatQ.le RatQ.zero p0
  pk_nonneg : ∀ i : Fin K, RatQ.le RatQ.zero (pk i)
  sum_one : RatQ.eqv (RatQ.add p0 (sumFinRatQ pk)) RatQ.one

/-- Indicator weight `1` if `i.val >= r`, else `0` (exact `RatQ`). -/
def geInd (r idx : Nat) : RatQ :=
  if r ≤ idx then RatQ.one else RatQ.zero

/-- Tail probability `P(kappa >= r + 1) = sum_{k >= r} p_{k+1}` for `r : Fin K`. -/
def boostTail {K : Nat} (pk : Fin K → RatQ) (r : Fin K) : RatQ :=
  sumFinRatQ (fun k : Fin K => if r.val ≤ k.val then pk k else RatQ.zero)

/-- Rank-`r` expected FDP charge `c_{[r+1]}(p) = sum_{k >= r} p_{k+1} / (k + 1)` (Sec. 4.2). -/
def boostCharge {K : Nat} (pk : Fin K → RatQ) (r : Fin K) : RatQ :=
  sumFinRatQ (fun k : Fin K =>
    if r.val ≤ k.val then
      RatQ.divPos (pk k) (ecOfNat (k.val + 1)) (ecOfNat_pos (k.val + 1) (Nat.zero_lt_succ k.val))
    else
      RatQ.zero)

/-- Cumulative bottom charge `S_{s+1}(p) = sum_{r >= s} c_{[r+1]}(p)` (Sec. 4.4). -/
def boostCumCharge {K : Nat} (pk : Fin K → RatQ) (s : Fin K) : RatQ :=
  sumFinRatQ (fun r : Fin K => if s.val ≤ r.val then boostCharge pk r else RatQ.zero)

/-- Expected number of rejections `E[kappa] = sum_{k=0}^{K-1} (k + 1) * p_{k+1}`. -/
def boostExpRej {K : Nat} (pk : Fin K → RatQ) : RatQ :=
  sumFinRatQ (fun k : Fin K => RatQ.mul (ecOfNat (k.val + 1)) (pk k))

/-- Certified menu (4.4) predicate: `c_{[r+1]}(p) <= (alpha / K) * e_{[r+1]}` for all `r : Fin K`. -/
def InEbhMenu {K : Nat} (hK : 0 < K) (alpha : RatQ) (eOrd pk : Fin K → RatQ) : Prop :=
  ∀ r : Fin K,
    RatQ.le (boostCharge pk r)
      (RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)) (eOrd r))

/-- Ordered nonnegative e-values `e_{[1]} >= ... >= e_{[K]} >= 0`. -/
def IsOrderedNonneg {K : Nat} (e : Fin K → RatQ) : Prop :=
  (∀ i : Fin K, RatQ.le RatQ.zero (e i)) ∧
  (∀ i j : Fin K, i.val ≤ j.val → RatQ.le (e j) (e i))

/-- Structural-recursion suffix maximum of `(k + 1) * e_{[k+1]}` over `k >= r` for U-eBH (Eq. 4.3). -/
def suffixMaxKEAux {K : Nat} (e : Fin K → RatQ) (idx : Nat) : Nat → RatQ
  | 0 => RatQ.zero
  | rem + 1 =>
    if h : idx < K then
      let term := RatQ.mul (ecOfNat (idx + 1)) (e ⟨idx, h⟩)
      if idx + 1 < K then ecMax term (suffixMaxKEAux e (idx + 1) rem) else term
    else RatQ.zero

def suffixMaxKE {K : Nat} (e : Fin K → RatQ) (idx : Nat) : RatQ :=
  suffixMaxKEAux e idx (K - idx)

/-- U-eBH tail probability `min(1, (alpha / K) * max_{k >= r} (k + 1) e_{[k+1]})` (Eq. 4.3). -/
def uebhTail {K : Nat} (hK : 0 < K) (alpha : RatQ) (e : Fin K → RatQ) (r : Fin K) : RatQ :=
  ecMin RatQ.one
    (RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK)) (suffixMaxKE e r.val))

/-- Suffix sum `sum_{j >= s} e_{[j+1]}` (Algorithm 2). -/
def suffixSumE {K : Nat} (e : Fin K → RatQ) (s : Nat) : RatQ :=
  sumFinRatQ (fun j : Fin K => if s ≤ j.val then e j else RatQ.zero)

/-- Uncapped RU-eBH bound `a_r = (alpha / K) * ((r + 1) * e_{[r+1]} + sum_{j > r} e_{[j+1]})` (Eq. 4.5). -/
def ruebhUncapped {K : Nat} (hK : 0 < K) (alpha : RatQ) (e : Fin K → RatQ) (r : Fin K) : RatQ :=
  RatQ.mul (RatQ.divPos alpha (ecOfNat K) (ecOfNat_pos K hK))
    (RatQ.add (RatQ.mul (ecOfNat (r.val + 1)) (e r)) (suffixSumE e (r.val + 1)))

/-- Closed-form RU-eBH tail `q*_r = min(1, a_r)` (Eq. 4.5, Algorithm 2). -/
def ruebhTail {K : Nat} (hK : 0 < K) (alpha : RatQ) (e : Fin K → RatQ) (r : Fin K) : RatQ :=
  ecMin RatQ.one (ruebhUncapped hK alpha e r)

/-- Witness W6: `e = (4, 3, 2), alpha = 1/10, K = 3` shows strict U-eBH unused slack (`1/5 < 3/10`). -/
def w6Alpha : RatQ := ⟨1, 10, by decide⟩
def w6E : Fin 3 → RatQ
  | ⟨0, _⟩ => RatQ.ofInt 4
  | ⟨1, _⟩ => RatQ.ofInt 3
  | ⟨2, _⟩ => RatQ.ofInt 2

end EClosureCert.Spec
