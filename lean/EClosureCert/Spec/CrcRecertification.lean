/-
  EClosureCert.Spec.CrcRecertification — Pillar 2 Tier-2 Models (Sec. 3.1-3.5, Table 1, App. B.5)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Core

/-- Held-out loss sum `T_A(S) = sum_{i=1}^{n+1} r_i` (Eq. 3.4). -/
def crcTotalLoss {n : Nat} (r : Fin (n + 1) → RatQ) : RatQ :=
  sumFinRatQ r

/-- Unused augmented-sample budget `Delta_A(S) = (n + 1) * alpha - T_A(S)` (Eq. 3.4). -/
def crcUnusedBudget {n : Nat} (r : Fin (n + 1) → RatQ) (alpha : RatQ) : RatQ :=
  RatQ.sub (RatQ.mul (ecOfNat (n + 1)) alpha) (crcTotalLoss r)

/-- Equal-share recertification increment `Delta_A(S) / (n + 1)` (Eq. 3.6). -/
def crcEqualShare {n : Nat} (r : Fin (n + 1) → RatQ) (alpha : RatQ) : RatQ :=
  RatQ.divPos (crcUnusedBudget r alpha) (ecOfNat (n + 1))
    (ecOfNat_pos (n + 1) (Nat.zero_lt_succ n))

/-- Equal-share new budget `b_i^A(S) = r_i + Delta_A(S) / (n + 1)` (Eq. 3.6). -/
def crcEqualBudget {n : Nat} (r : Fin (n + 1) → RatQ) (alpha : RatQ) (i : Fin (n + 1)) : RatQ :=
  RatQ.add (r i) (crcEqualShare r alpha)

/-- Contraction ratio `rho = n / (n + 1)` (Thm. 3.5, Eq. 3.9). -/
def crcRho (n : Nat) : RatQ :=
  ⟨(n : Int), n + 1, Nat.zero_lt_succ n⟩

/-- Complement weight `1 / (n + 1)` (Lem. B.2, Eq. 3.10). -/
def crcInvNp1 (n : Nat) : RatQ :=
  ⟨1, n + 1, Nat.zero_lt_succ n⟩

/-- Convex interpolation action `rho * a + (1 / (n + 1)) * c` (Lem. B.2, Eq. 3.10). -/
def crcInterp (n : Nat) (a c : RatQ) : RatQ :=
  RatQ.add (RatQ.mul (crcRho n) a) (RatQ.mul (crcInvNp1 n) c)

/-- Abstract convex non-increasing loss family on `[lamLo, lamHi]`. -/
structure ConvexLossFamily (Z T : Type) where
  lamLo : RatQ
  lamHi : RatQ
  lo_le_hi : RatQ.le lamLo lamHi
  loss : T → Z → RatQ → RatQ
  alpha : T → RatQ
  alpha_pos : ∀ t, RatQ.lt RatQ.zero (alpha t)
  nonincreasing : ∀ t z l1 l2, RatQ.le l1 l2 → RatQ.le (loss t z l2) (loss t z l1)
  convex_interp : ∀ (n : Nat) t z a c,
    RatQ.le lamLo c → RatQ.le c a → RatQ.le a lamHi →
    RatQ.le (loss t z (crcInterp n a c))
      (RatQ.add (RatQ.mul (crcRho n) (loss t z a))
                (RatQ.mul (crcInvNp1 n) (loss t z c)))

/-! ### Exact Two-Type Example (`n = 2, alpha = 1/2`, Table 1 & App. B.5 Eq. B.4) -/

/-- Two-type controller specified by actions `(aHH, aHL, aLL)` in `[0, 1]^3`. -/
structure TwoTypeCtrl where
  aHH : RatQ
  aHL : RatQ
  aLL : RatQ

/-- Complement coordinates `(h, u, v) = (1 - aHH, 1 - aHL, 1 - aLL)` (App. B.5). -/
def twoTypeH (c : TwoTypeCtrl) : RatQ := RatQ.sub RatQ.one c.aHH
def twoTypeU (c : TwoTypeCtrl) : RatQ := RatQ.sub RatQ.one c.aHL
def twoTypeV (c : TwoTypeCtrl) : RatQ := RatQ.sub RatQ.one c.aLL

/-- Exact validity inequalities (Eq. B.4) for `n = 2, alpha = 1/2` (`(n+1) alpha = 3/2`):
    `HHH: 3h <= 3/2`, `HHL: 2u + h/2 <= 3/2`, `HLL: u + v <= 3/2`, `LLL: (3/2)v <= 3/2`. -/
def twoTypeValid (c : TwoTypeCtrl) : Prop :=
  let h := twoTypeH c
  let u := twoTypeU c
  let v := twoTypeV c
  let bgt : RatQ := ⟨3, 2, by decide⟩
  RatQ.le RatQ.zero c.aHH ∧ RatQ.le c.aHH RatQ.one ∧
  RatQ.le RatQ.zero c.aHL ∧ RatQ.le c.aHL RatQ.one ∧
  RatQ.le RatQ.zero c.aLL ∧ RatQ.le c.aLL RatQ.one ∧
  RatQ.le (RatQ.mul (RatQ.ofInt 3) h) bgt ∧
  RatQ.le (RatQ.add (RatQ.mul ecTwo u) (RatQ.mul ecHalf h)) bgt ∧
  RatQ.le (RatQ.add u v) bgt ∧
  RatQ.le (RatQ.mul bgt v) bgt

/-- Table 1 baselines and exact closed-form iterates `A^(k)` (App. B.5). -/
def twoTypeCrc : TwoTypeCtrl :=
  ⟨⟨3, 4, by decide⟩, ⟨2, 3, by decide⟩, ⟨1, 2, by decide⟩⟩

def twoTypeEnv : TwoTypeCtrl :=
  ⟨⟨1, 2, by decide⟩, ⟨2, 5, by decide⟩, ⟨1, 4, by decide⟩⟩

def twoTypeLimit : TwoTypeCtrl :=
  ⟨⟨1, 2, by decide⟩, ⟨3, 8, by decide⟩, ⟨1, 8, by decide⟩⟩

/-- Alternative incomparable admissible controller `(1/2, 2/5, 1/10)` (Sec. 3.4 & App. B.5). -/
def twoTypeAltAdmissible : TwoTypeCtrl :=
  ⟨⟨1, 2, by decide⟩, ⟨2, 5, by decide⟩, ⟨1, 10, by decide⟩⟩

/-- Pointwise minimum of incomparable admissible controllers `(1/2, 3/8, 1/10)` (Witness W4). -/
def twoTypePointwiseMin : TwoTypeCtrl :=
  ⟨ecMin twoTypeLimit.aHH twoTypeAltAdmissible.aHH,
   ecMin twoTypeLimit.aHL twoTypeAltAdmissible.aHL,
   ecMin twoTypeLimit.aLL twoTypeAltAdmissible.aLL⟩

/-- Exact one-step equal-share recertification operator `R` on two-type controllers (App. B.5). -/
def twoTypeRecertStep (c : TwoTypeCtrl) : TwoTypeCtrl :=
  let h := twoTypeH c
  let u := twoTypeU c
  let v := twoTypeV c
  let bgt : RatQ := ⟨3, 2, by decide⟩
  let third : RatQ := ⟨1, 3, by decide⟩
  let dHHH := RatQ.sub bgt (RatQ.mul (RatQ.ofInt 3) h)
  let dHHL := RatQ.sub bgt (RatQ.add (RatQ.mul ecTwo u) (RatQ.mul ecHalf h))
  let dHLL := RatQ.sub bgt (RatQ.add u v)
  let dLLL := RatQ.sub bgt (RatQ.mul bgt v)
  -- Upper bounds on w = 1 - a: w <= w0 + Delta / (3 * g(z)), capped at 1
  let hNew := ecMin RatQ.one (ecMin (RatQ.add h (RatQ.mul third dHHH))
                                    (RatQ.add h (RatQ.mul ecTwo (RatQ.mul third dHHL))))
  let uNew := ecMin RatQ.one (ecMin (RatQ.add u (RatQ.mul third dHHL))
                                    (RatQ.add u (RatQ.mul ecTwo (RatQ.mul third dHLL))))
  let vNew := ecMin RatQ.one (ecMin (RatQ.add v (RatQ.mul third dHLL))
                                    (RatQ.add v (RatQ.mul ecTwo (RatQ.mul third dLLL))))
  ⟨RatQ.sub RatQ.one hNew, RatQ.sub RatQ.one uNew, RatQ.sub RatQ.one vNew⟩

/-- Exact closed-form two-type sequence `A^(k)` from Appendix B.5. -/
def twoTypeClosedForm (k : Nat) : TwoTypeCtrl :=
  let p3 := ecPowQ ⟨1, 3, by decide⟩ k
  let p23 := ecPowQ ⟨2, 3, by decide⟩ k
  ⟨⟨1, 2, by decide⟩,
   RatQ.add ⟨3, 8, by decide⟩ (RatQ.mul ⟨1, 40, by decide⟩ p3),
   RatQ.add ⟨1, 8, by decide⟩
     (RatQ.add (RatQ.mul ⟨1, 10, by decide⟩ p23) (RatQ.mul ⟨1, 40, by decide⟩ p3))⟩

/-- Executable `k`-round iteration of `twoTypeRecertStep` starting from `twoTypeEnv`. -/
def twoTypeIter : Nat → TwoTypeCtrl
  | 0 => twoTypeEnv
  | k + 1 => twoTypeRecertStep (twoTypeIter k)

/-- Witness W3: omitting `1/(n+1)` share at `n = 2, alpha = 1/2, r = (1/4, 1/4, 1/4)`. -/
def w3Alpha : RatQ := ecHalf
def w3BaseLosses : Fin 3 → RatQ := fun _ => ⟨1, 4, by decide⟩
def w3NaiveLosses : Fin 3 → RatQ := fun _ => ⟨5, 8, by decide⟩

end EClosureCert.Spec
