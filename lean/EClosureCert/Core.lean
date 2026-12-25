/-
  EClosureCert.Core — Exact RatQ Algebra, Fin Sums, Powers & Outward Interval Primitives
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Built directly over vendored `ConstellationCore.RatQ` and `ConstellationCore.LinAlg`.
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Spec.SecuritySpec

namespace EClosureCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open EClosureCert.Spec

/-! ### 1. Exact `RatQ` Constructors & Basic Order/Equivalence Lemmas -/

def ecOfNat (n : Nat) : RatQ := RatQ.ofInt (n : Int)

def ecFrac (p : Int) (q : Nat) (hq : 0 < q) : RatQ := ⟨p, q, hq⟩

def ecHalf : RatQ := ⟨1, 2, Nat.zero_lt_succ 1⟩

def ecTwo : RatQ := RatQ.ofInt 2

def ecMin (a b : RatQ) : RatQ :=
  if RatQ.bleRat a b then a else b

def ecMax (a b : RatQ) : RatQ :=
  if RatQ.bleRat a b then b else a

def ecPowQ (a : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | k + 1 => RatQ.mul a (ecPowQ a k)

/-- Exact raw rational division (valid whenever `b ≠ 0`, preserves sign for `b > 0`). -/
def ecDivRaw (a b : RatQ) : RatQ :=
  if hpos : (0 : Int) < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.toNat,
      Nat.mul_pos a.den_pos (RatQ.int_toNat_pos_of_pos hpos)⟩
  else if hneg : b.num < (0 : Int) then
    ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat,
      Nat.mul_pos a.den_pos (RatQ.int_toNat_pos_of_pos (Int.neg_pos_of_neg hneg))⟩
  else
    RatQ.zero

/-- Exact rational dot product over `Fin n` delegating to `ConstellationCore.LinAlg.sumFinRatQ`. -/
def ecDotRatQ {n : Nat} (u v : Fin n → RatQ) : RatQ :=
  sumFinRatQ (fun i => RatQ.mul (u i) (v i))

theorem zero_lt_iff (a : RatQ) : RatQ.lt RatQ.zero a ↔ (0 : Int) < a.num := by
  constructor
  · exact RatQ.pos_num_of_zero_lt
  · intro h
    show (0 : Int) * (a.den : Int) < a.num * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact h

theorem lt_zero_iff (a : RatQ) : RatQ.lt a RatQ.zero ↔ a.num < (0 : Int) := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) < (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) < (0 : Int) * (a.den : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
    exact h

theorem le_zero_iff (a : RatQ) : RatQ.le a RatQ.zero ↔ a.num ≤ (0 : Int) := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) ≤ (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) ≤ (0 : Int) * (a.den : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
    exact h

theorem eqv_zero_iff (a : RatQ) : RatQ.eqv a RatQ.zero ↔ a.num = 0 := by
  constructor
  · intro h
    have h' : a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
    exact h'
  · intro h
    show a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int)
    rw [h, Int.zero_mul, Int.zero_mul]

theorem ecOfNat_pos (n : Nat) (h : 0 < n) : RatQ.lt RatQ.zero (ecOfNat n) := by
  rw [zero_lt_iff]
  exact Int.ofNat_lt.mpr h

theorem ecOfNat_nonneg (n : Nat) : RatQ.le RatQ.zero (ecOfNat n) := by
  rw [RatQ.zero_le_iff]
  exact Int.natCast_nonneg n

theorem bleRat_true_iff (a b : RatQ) : RatQ.bleRat a b = true ↔ RatQ.le a b :=
  decide_eq_true_iff

theorem bleRat_false_iff (a b : RatQ) : RatQ.bleRat a b = false ↔ RatQ.lt b a := by
  unfold RatQ.bleRat
  constructor
  · intro h
    exact Int.lt_of_not_ge (of_decide_eq_false h)
  · intro h
    exact decide_eq_false (Int.not_le.mpr h)

theorem bltRat_true_iff (a b : RatQ) : RatQ.bltRat a b = true ↔ RatQ.lt a b :=
  decide_eq_true_iff

theorem bltRat_false_iff (a b : RatQ) : RatQ.bltRat a b = false ↔ RatQ.le b a := by
  unfold RatQ.bltRat
  constructor
  · intro h
    exact Int.le_of_not_gt (of_decide_eq_false h)
  · intro h
    exact decide_eq_false (Int.not_lt.mpr h)

theorem beqRat_true_iff (a b : RatQ) : RatQ.beqRat a b = true ↔ RatQ.eqv a b :=
  decide_eq_true_iff

theorem ecLeOfLt {a b : RatQ} (h : RatQ.lt a b) : RatQ.le a b :=
  Int.le_of_lt h

theorem lt_irrefl (a : RatQ) : ¬ RatQ.lt a a :=
  Int.lt_irrefl _

theorem not_le_of_lt {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.le b a :=
  Int.not_le.mpr h

theorem not_lt_of_le {a b : RatQ} (h : RatQ.le a b) : ¬ RatQ.lt b a :=
  Int.not_lt.mpr h

theorem lt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (ecLeOfLt hbc)

theorem le_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') (h : RatQ.le a b) : RatQ.le a' b' :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_trans h (RatQ.le_of_eqv hb))

theorem lt_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') (h : RatQ.lt a b) : RatQ.lt a' b' :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.lt_of_lt_of_le h (RatQ.le_of_eqv hb))

theorem le_total (a b : RatQ) : RatQ.le a b ∨ RatQ.le b a := by
  cases Int.le_total (a.num * (b.den : Int)) (b.num * (a.den : Int)) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr h

theorem lt_or_ge (a b : RatQ) : RatQ.lt a b ∨ RatQ.le b a := by
  cases h : RatQ.bleRat b a with
  | true => exact Or.inr ((bleRat_true_iff b a).mp h)
  | false => exact Or.inl ((bleRat_false_iff b a).mp h)

/-! ### 2. `RatQ` Ring Identities (`add`, `sub`, `neg`, `mul`) -/

theorem neg_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem ecNegLeNeg {a b : RatQ} (h : RatQ.le a b) : RatQ.le (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

theorem neg_lt_neg {a b : RatQ} (h : RatQ.lt a b) : RatQ.lt (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) < (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_lt_neg h

theorem neg_neg_eqv (a : RatQ) : RatQ.eqv (RatQ.neg (RatQ.neg a)) a := by
  show (- -a.num) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem add_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.add a b) (RatQ.add a' b') :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv ha) (RatQ.le_of_eqv hb))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_of_eqv (RatQ.eqv_symm hb)))

theorem sub_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.sub a b) (RatQ.sub a' b') :=
  add_eqv_congr ha (neg_eqv_congr hb)

theorem mul_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.mul a b) (RatQ.mul a' b') := by
  show (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num b.num (a'.den : Int) (b'.den : Int)]
  rw [RatQ.int_mul4 a'.num b'.num (a.den : Int) (b.den : Int)]
  rw [ha, hb]

theorem add_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem zero_add_eqv (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (add_zero_eqv a)

theorem add_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  have hd : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hd]
  apply congrArg (fun x => x * (((a.den * b.den) * c.den : Nat) : Int))
  rw [Int.add_mul, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [Int.mul_assoc b.num (a.den : Int) (c.den : Int), Int.mul_comm (a.den : Int) (c.den : Int),
      ← Int.mul_assoc b.num (c.den : Int) (a.den : Int)]
  rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num (b.den : Int) (a.den : Int)]
  rw [Int.add_assoc]

theorem add_neg_self_eqv (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem sub_self_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  add_neg_self_eqv a

theorem mul_one_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem one_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (mul_one_eqv a)

theorem mul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem zero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (mul_zero_eqv a)

theorem mul_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_neg_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem neg_mul_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem mul_add_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
        (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
        ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have hL :
      (a.num * (b.num * (c.den : Int))) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      ((a.num * b.num) * ((a.den : Int) * (c.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => (a.num * b.num) * x)
    rw [Int.mul_comm (c.den : Int) (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))]
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) ((a.den : Int) * (b.den : Int)) (c.den : Int)]
    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have hR :
      (a.num * (c.num * (b.den : Int))) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      ((a.num * c.num) * ((a.den : Int) * (b.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun x => (a.num * c.num) * x)
    rw [Int.mul_comm (b.den : Int)]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int)) (b.den : Int)]
    apply congrArg (fun x => ((a.den : Int) * (b.den : Int)) * x)
    rw [Int.mul_assoc (a.den : Int) (c.den : Int) (b.den : Int), Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [hL, hR]

theorem add_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  refine RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.add a b) c) ?_
  refine RatQ.eqv_trans (mul_add_eqv c a b) ?_
  exact add_eqv_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)

theorem mul_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (mul_add_eqv a b (RatQ.neg c))
    (add_eqv_congr (RatQ.eqv_refl _) (mul_neg_eqv a c))

theorem sub_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (add_mul_eqv a (RatQ.neg b) c)
    (add_eqv_congr (RatQ.eqv_refl _) (neg_mul_eqv b c))

theorem sub_nonneg_iff (a b : RatQ) : RatQ.le RatQ.zero (RatQ.sub a b) ↔ RatQ.le b a := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ a.num * (b.den : Int) + (-b.num) * (a.den : Int) ↔
       b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg

theorem sub_pos_iff (a b : RatQ) : RatQ.lt RatQ.zero (RatQ.sub a b) ↔ RatQ.lt b a := by
  rw [zero_lt_iff]
  show (0 : Int) < a.num * (b.den : Int) + (-b.num) * (a.den : Int) ↔
       b.num * (a.den : Int) < a.num * (b.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos

theorem sub_eqv_zero_iff (a b : RatQ) : RatQ.eqv (RatQ.sub a b) RatQ.zero ↔ RatQ.eqv a b := by
  rw [eqv_zero_iff]
  show a.num * (b.den : Int) + (-b.num) * (a.den : Int) = 0 ↔
       a.num * (b.den : Int) = b.num * (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_eq_zero

theorem add_le_add_left_iff (a b c : RatQ) :
    RatQ.le (RatQ.add c a) (RatQ.add c b) ↔ RatQ.le a b := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add (RatQ.le_refl (RatQ.neg c)) h
    have hl : RatQ.eqv (RatQ.add (RatQ.neg c) (RatQ.add c a)) a := by
      refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg c) c a)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg c) c) (add_neg_self_eqv c)) (RatQ.eqv_refl a)) ?_
      exact zero_add_eqv a
    have hr : RatQ.eqv (RatQ.add (RatQ.neg c) (RatQ.add c b)) b := by
      refine RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv (RatQ.neg c) c b)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg c) c) (add_neg_self_eqv c)) (RatQ.eqv_refl b)) ?_
      exact zero_add_eqv b
    exact le_congr hl hr h1
  · intro h
    exact RatQ.add_le_add (RatQ.le_refl c) h

theorem sub_le_iff_le_add (a b c : RatQ) :
    RatQ.le (RatQ.sub a b) c ↔ RatQ.le a (RatQ.add c b) := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl b)
    have hl : RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
      unfold RatQ.sub
      refine RatQ.eqv_trans (add_assoc_eqv a (RatQ.neg b) b) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl a)
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (add_neg_self_eqv b))) ?_
      exact add_zero_eqv a
    exact le_congr hl (RatQ.eqv_refl _) h1
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg b))
    have hr : RatQ.eqv (RatQ.add (RatQ.add c b) (RatQ.neg b)) c := by
      refine RatQ.eqv_trans (add_assoc_eqv c b (RatQ.neg b)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl c) (add_neg_self_eqv b)) ?_
      exact add_zero_eqv c
    exact le_congr (RatQ.eqv_refl _) hr h1

theorem le_sub_iff_add_le (a b c : RatQ) :
    RatQ.le a (RatQ.sub b c) ↔ RatQ.le (RatQ.add a c) b := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl c)
    have hr : RatQ.eqv (RatQ.add (RatQ.sub b c) c) b := by
      unfold RatQ.sub
      refine RatQ.eqv_trans (add_assoc_eqv b (RatQ.neg c) c) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl b)
        (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg c) c) (add_neg_self_eqv c))) ?_
      exact add_zero_eqv b
    exact le_congr (RatQ.eqv_refl _) hr h1
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg c))
    have hl : RatQ.eqv (RatQ.add (RatQ.add a c) (RatQ.neg c)) a := by
      refine RatQ.eqv_trans (add_assoc_eqv a c (RatQ.neg c)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl a) (add_neg_self_eqv c)) ?_
      exact add_zero_eqv a
    exact le_congr hl (RatQ.eqv_refl _) h1

theorem mul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  rw [zero_lt_iff] at ha hb ⊢
  exact RatQ.int_mul_pos ha hb

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have hsub : RatQ.lt RatQ.zero (RatQ.sub b a) := (sub_pos_iff b a).mpr h
  have hprod : RatQ.lt RatQ.zero (RatQ.mul c (RatQ.sub b a)) := mul_pos hc hsub
  have hprod2 : RatQ.lt RatQ.zero (RatQ.sub (RatQ.mul c b) (RatQ.mul c a)) :=
    lt_congr (RatQ.eqv_refl _) (mul_sub_eqv c b a) hprod
  exact (sub_pos_iff (RatQ.mul c b) (RatQ.mul c a)).mp hprod2

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  lt_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b) (mul_lt_mul_of_pos_left h hc)

theorem le_of_mul_le_mul_of_pos_left {a b c : RatQ}
    (h : RatQ.le (RatQ.mul c a) (RatQ.mul c b)) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le a b := by
  cases lt_or_ge b a with
  | inl hlt =>
    exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_left hlt hc) h)
  | inr hle => exact hle

theorem le_of_mul_le_mul_of_pos_right {a b c : RatQ}
    (h : RatQ.le (RatQ.mul a c) (RatQ.mul b c)) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le a b :=
  le_of_mul_le_mul_of_pos_left
    (le_congr (RatQ.mul_comm_eqv a c) (RatQ.mul_comm_eqv b c) h) hc

theorem ecPowQ_nonneg {a : RatQ} (ha : RatQ.le RatQ.zero a) :
    ∀ k : Nat, RatQ.le RatQ.zero (ecPowQ a k)
  | 0 => (RatQ.zero_le_iff RatQ.one).mpr (by decide)
  | k + 1 => RatQ.mul_nonneg ha (ecPowQ_nonneg ha k)

theorem ecOfNat_add_eqv (m n : Nat) :
    RatQ.eqv (ecOfNat (m + n)) (RatQ.add (ecOfNat m) (ecOfNat n)) := by
  show ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
       (((m : Int) * ((1 : Nat) : Int) + (n : Int) * ((1 : Nat) : Int)) * ((1 : Nat) : Int))
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.natCast_add]

theorem ecOfNat_mul_eqv (m n : Nat) :
    RatQ.eqv (ecOfNat (m * n)) (RatQ.mul (ecOfNat m) (ecOfNat n)) := by
  show ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * ((1 : Nat) : Int)
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.natCast_mul]

theorem ecOfNat_le_of_le {m n : Nat} (h : m ≤ n) : RatQ.le (ecOfNat m) (ecOfNat n) := by
  show (m : Int) * ((1 : Nat) : Int) ≤ (n : Int) * ((1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.mul_one]
  exact Int.ofNat_le.mpr h

theorem ecItePos {α : Sort u} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

theorem ecIteNeg {α : Sort u} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · next hp => exact False.elim (h hp)
  · rfl

theorem natMin_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := Nat.min_eq_left h
theorem natMin_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := Nat.min_eq_right h

theorem ecDitePos {α : Sort u} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

theorem ecDiteNeg {α : Sort u} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by
  split
  · next hp => exact False.elim (h hp)
  · rfl

/-! ### 3. Exact Division (`ecDivRaw` & `RatQ.divPos`) -/

theorem divPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbpos)
  show ((a.num * (b.den : Int)) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  rw [Int.mul_assoc a.num (b.den : Int) b.num]
  rw [Int.mul_assoc a.num ((b.den : Int) * b.num) (a.den : Int)]
  apply congrArg (fun x => a.num * x)
  rw [Int.mul_comm ((b.den : Int) * b.num) (a.den : Int)]
  rw [Int.mul_comm (b.den : Int) b.num, ← Int.mul_assoc (a.den : Int) b.num (b.den : Int)]

theorem mul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul b (RatQ.divPos a b hb)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b (RatQ.divPos a b hb)) (divPos_mul_cancel a b hb)

theorem divPos_le_iff_of_pos (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a b hb) c ↔ RatQ.le a (RatQ.mul c b) := by
  constructor
  · intro h
    have h1 := RatQ.mul_le_mul_of_nonneg_right h (ecLeOfLt hb)
    exact le_congr (divPos_mul_cancel a b hb) (RatQ.eqv_refl _) h1
  · intro h
    have h1 : RatQ.le (RatQ.mul (RatQ.divPos a b hb) b) (RatQ.mul c b) :=
      le_congr (RatQ.eqv_symm (divPos_mul_cancel a b hb)) (RatQ.eqv_refl _) h
    exact le_of_mul_le_mul_of_pos_right h1 hb

theorem le_divPos_iff_of_pos (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le c (RatQ.divPos a b hb) ↔ RatQ.le (RatQ.mul c b) a := by
  constructor
  · intro h
    have h1 := RatQ.mul_le_mul_of_nonneg_right h (ecLeOfLt hb)
    exact le_congr (RatQ.eqv_refl _) (divPos_mul_cancel a b hb) h1
  · intro h
    have h1 : RatQ.le (RatQ.mul c b) (RatQ.mul (RatQ.divPos a b hb) b) :=
      le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (divPos_mul_cancel a b hb)) h
    exact le_of_mul_le_mul_of_pos_right h1 hb

theorem divPos_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.divPos a b hb) := by
  rw [le_divPos_iff_of_pos a b RatQ.zero hb]
  exact le_congr (RatQ.eqv_symm (zero_mul_eqv b)) (RatQ.eqv_refl a) ha

theorem ecDivRaw_eqv_divPos (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (ecDivRaw a b) (RatQ.divPos a b hb) := by
  have hpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  unfold ecDivRaw RatQ.divPos
  split
  · exact RatQ.eqv_refl _
  · next hnot => exact False.elim (hnot hpos)

theorem ecDivRaw_mul_cancel {a b : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (ecDivRaw a b) b) a :=
  RatQ.eqv_trans (mul_eqv_congr (ecDivRaw_eqv_divPos a b hb) (RatQ.eqv_refl b))
    (divPos_mul_cancel a b hb)

theorem ecDivRaw_le_iff_of_pos {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (ecDivRaw a b) c ↔ RatQ.le a (RatQ.mul c b) := by
  constructor
  · intro h
    exact (divPos_le_iff_of_pos a b c hb).mp
      (le_congr (ecDivRaw_eqv_divPos a b hb) (RatQ.eqv_refl c) h)
  · intro h
    exact le_congr (RatQ.eqv_symm (ecDivRaw_eqv_divPos a b hb)) (RatQ.eqv_refl c)
      ((divPos_le_iff_of_pos a b c hb).mpr h)

theorem le_ecDivRaw_iff_of_pos {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le c (ecDivRaw a b) ↔ RatQ.le (RatQ.mul c b) a := by
  constructor
  · intro h
    exact (le_divPos_iff_of_pos a b c hb).mp
      (le_congr (RatQ.eqv_refl c) (ecDivRaw_eqv_divPos a b hb) h)
  · intro h
    exact le_congr (RatQ.eqv_refl c) (RatQ.eqv_symm (ecDivRaw_eqv_divPos a b hb))
      ((le_divPos_iff_of_pos a b c hb).mpr h)

/-! ### 4. `ecMin` and `ecMax` Lattice Laws -/

theorem ecMin_le_left (a b : RatQ) : RatQ.le (ecMin a b) a := by
  unfold ecMin
  cases h : RatQ.bleRat a b with
  | true => exact RatQ.le_refl a
  | false => exact ecLeOfLt ((bleRat_false_iff a b).mp h)

theorem ecMin_le_right (a b : RatQ) : RatQ.le (ecMin a b) b := by
  unfold ecMin
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_true_iff a b).mp h
  | false => exact RatQ.le_refl b

theorem le_ecMin {a b c : RatQ} (ha : RatQ.le c a) (hb : RatQ.le c b) :
    RatQ.le c (ecMin a b) := by
  unfold ecMin
  cases RatQ.bleRat a b with
  | true => exact ha
  | false => exact hb

theorem ecMin_mono {a a' b b' : RatQ} (ha : RatQ.le a a') (hb : RatQ.le b b') :
    RatQ.le (ecMin a b) (ecMin a' b') :=
  le_ecMin (RatQ.le_trans (ecMin_le_left a b) ha) (RatQ.le_trans (ecMin_le_right a b) hb)

theorem le_ecMax_left (a b : RatQ) : RatQ.le a (ecMax a b) := by
  unfold ecMax
  cases h : RatQ.bleRat a b with
  | true => exact (bleRat_true_iff a b).mp h
  | false => exact RatQ.le_refl a

theorem le_ecMax_right (a b : RatQ) : RatQ.le b (ecMax a b) := by
  unfold ecMax
  cases h : RatQ.bleRat a b with
  | true => exact RatQ.le_refl b
  | false => exact ecLeOfLt ((bleRat_false_iff a b).mp h)

theorem ecMax_le {a b c : RatQ} (ha : RatQ.le a c) (hb : RatQ.le b c) :
    RatQ.le (ecMax a b) c := by
  unfold ecMax
  cases RatQ.bleRat a b with
  | true => exact hb
  | false => exact ha

/-! ### 5. Exact Finite Sums Over `ConstellationCore.LinAlg.sumFinRatQ` -/

theorem sumFinRatQ_eqv_congr {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i : Fin n, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ih =>
    exact add_eqv_congr
      (ih (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i : Fin n, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ k ih =>
    exact RatQ.add_le_add
      (ih (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinRatQ_zero (n : Nat) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ih =>
    exact RatQ.eqv_trans (add_eqv_congr ih (RatQ.eqv_refl RatQ.zero)) (add_zero_eqv RatQ.zero)

theorem sumFinRatQ_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (add_zero_eqv RatQ.zero)
  | succ k ih =>
    let sf := sumFinRatQ (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let sg := sumFinRatQ (fun j : Fin k => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let a := f ⟨k, Nat.lt_succ_self k⟩
    let b := g ⟨k, Nat.lt_succ_self k⟩
    have hstep : RatQ.eqv (RatQ.add (RatQ.add sf sg) (RatQ.add a b))
                          (RatQ.add (RatQ.add sf a) (RatQ.add sg b)) := by
      refine RatQ.eqv_trans (add_assoc_eqv sf sg (RatQ.add a b)) ?_
      refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl sf)
        (RatQ.eqv_trans (RatQ.eqv_symm (add_assoc_eqv sg a b))
          (RatQ.eqv_trans (add_eqv_congr (RatQ.add_comm_eqv sg a) (RatQ.eqv_refl b))
            (add_assoc_eqv a sg b)))) ?_
      exact RatQ.eqv_symm (add_assoc_eqv sf a (RatQ.add sg b))
    exact RatQ.eqv_trans
      (add_eqv_congr (ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                         (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                     (RatQ.eqv_refl _))
      hstep

theorem sumFinRatQ_neg {n : Nat} (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.neg (f i))) (RatQ.neg (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ k ih =>
    have hneg_add : ∀ x y : RatQ, RatQ.eqv (RatQ.add (RatQ.neg x) (RatQ.neg y)) (RatQ.neg (RatQ.add x y)) := by
      intro x y
      show ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int) =
           (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int)
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    exact RatQ.eqv_trans
      (add_eqv_congr (ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (RatQ.eqv_refl _))
      (hneg_add _ _)

theorem sumFinRatQ_sub {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (f i) (g i)))
             (RatQ.sub (sumFinRatQ f) (sumFinRatQ g)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (sumFinRatQ_add f (fun i => RatQ.neg (g i)))
    (add_eqv_congr (RatQ.eqv_refl _) (sumFinRatQ_neg g))

theorem sumFinRatQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (mul_zero_eqv c)
  | succ k ih =>
    exact RatQ.eqv_trans
      (add_eqv_congr (ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (RatQ.eqv_refl _))
      (RatQ.eqv_symm (mul_add_eqv c _ _))

theorem sumFinRatQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (f i) c)) (RatQ.mul (sumFinRatQ f) c) :=
  RatQ.eqv_trans
    (sumFinRatQ_eqv_congr (fun i => RatQ.mul_comm_eqv (f i) c))
    (RatQ.eqv_trans (sumFinRatQ_mul_left c f) (RatQ.mul_comm_eqv c (sumFinRatQ f)))

theorem sumFinRatQ_const (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => c)) (RatQ.mul (ecOfNat n) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (zero_mul_eqv c)
  | succ k ih =>
    have hsucc : RatQ.eqv (ecOfNat (k + 1)) (RatQ.add (ecOfNat k) RatQ.one) :=
      ecOfNat_add_eqv k 1
    refine RatQ.eqv_trans (add_eqv_congr ih (RatQ.eqv_refl c)) ?_
    refine RatQ.eqv_trans (add_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (one_mul_eqv c))) ?_
    refine RatQ.eqv_trans (RatQ.eqv_symm (add_mul_eqv (ecOfNat k) RatQ.one c)) ?_
    exact mul_eqv_congr (RatQ.eqv_symm hsucc) (RatQ.eqv_refl c)

theorem sumFinRatQ_term_le_of_nonneg {n : Nat} (f : Fin n → RatQ)
    (hnn : ∀ i : Fin n, RatQ.le RatQ.zero (f i)) (idx : Fin n) :
    RatQ.le (f idx) (sumFinRatQ f) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ idx.isLt)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ idx.isLt) with
    | inl hlt =>
      have hsub := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                      (fun j => hnn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                      ⟨idx.val, hlt⟩
      have hlast : RatQ.le RatQ.zero (f ⟨k, Nat.lt_succ_self k⟩) := hnn ⟨k, Nat.lt_succ_self k⟩
      exact le_congr (add_zero_eqv _) (RatQ.eqv_refl _) (RatQ.add_le_add hsub hlast)
    | inr heq =>
      have hidx : idx = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hidx]
      have hpre : RatQ.le RatQ.zero (sumFinRatQ (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) :=
        sumFinRatQ_nonneg (fun j => hnn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      exact le_congr (zero_add_eqv _) (RatQ.eqv_refl _) (RatQ.add_le_add hpre (RatQ.le_refl _))

theorem sumFinRatQ_swap {m n : Nat} (f : Fin m → Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => sumFinRatQ (fun j => f i j)))
             (sumFinRatQ (fun j => sumFinRatQ (fun i => f i j))) := by
  induction m with
  | zero =>
    exact RatQ.eqv_symm (sumFinRatQ_zero n)
  | succ k ih =>
    refine RatQ.eqv_trans
      (add_eqv_congr (ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) (RatQ.eqv_refl _)) ?_
    exact RatQ.eqv_symm (sumFinRatQ_add
      (fun j => sumFinRatQ (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
      (fun j => f ⟨k, Nat.lt_succ_self k⟩ j))

/-! ### 6. Outward Exact Rational Interval Arithmetic (`RatInterval`) -/

/-- Exact rational interval `[lo, hi]` with `lo <= hi`. -/
structure RatInterval where
  lo : RatQ
  hi : RatQ
  valid : RatQ.le lo hi

def InInterval (iv : RatInterval) (x : RatQ) : Prop :=
  RatQ.le iv.lo x ∧ RatQ.le x iv.hi

def ivPoint (x : RatQ) : RatInterval := ⟨x, x, RatQ.le_refl x⟩

def ivAdd (a b : RatInterval) : RatInterval :=
  ⟨RatQ.add a.lo b.lo, RatQ.add a.hi b.hi, RatQ.add_le_add a.valid b.valid⟩

def ivNeg (a : RatInterval) : RatInterval :=
  ⟨RatQ.neg a.hi, RatQ.neg a.lo, ecNegLeNeg a.valid⟩

def ivSub (a b : RatInterval) : RatInterval := ivAdd a (ivNeg b)

def ivMulNonneg (a b : RatInterval)
    (ha : RatQ.le RatQ.zero a.lo) (hb : RatQ.le RatQ.zero b.lo) : RatInterval :=
  ⟨RatQ.mul a.lo b.lo, RatQ.mul a.hi b.hi,
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right a.valid hb)
      (RatQ.mul_le_mul_of_nonneg_left b.valid (RatQ.le_trans ha a.valid))⟩

theorem ivPoint_contains (x : RatQ) : InInterval (ivPoint x) x :=
  ⟨RatQ.le_refl x, RatQ.le_refl x⟩

theorem ivAdd_contains {a b : RatInterval} {x y : RatQ}
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivAdd a b) (RatQ.add x y) :=
  ⟨RatQ.add_le_add hx.1 hy.1, RatQ.add_le_add hx.2 hy.2⟩

theorem ivNeg_contains {a : RatInterval} {x : RatQ} (hx : InInterval a x) :
    InInterval (ivNeg a) (RatQ.neg x) :=
  ⟨ecNegLeNeg hx.2, ecNegLeNeg hx.1⟩

theorem ivSub_contains {a b : RatInterval} {x y : RatQ}
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivSub a b) (RatQ.sub x y) :=
  ivAdd_contains hx (ivNeg_contains hy)

theorem ivMulNonneg_contains {a b : RatInterval} {x y : RatQ}
    (ha : RatQ.le RatQ.zero a.lo) (hb : RatQ.le RatQ.zero b.lo)
    (hx : InInterval a x) (hy : InInterval b y) :
    InInterval (ivMulNonneg a b ha hb) (RatQ.mul x y) :=
  ⟨RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hx.1 hb)
     (RatQ.mul_le_mul_of_nonneg_left hy.1 (RatQ.le_trans ha hx.1)),
   RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hx.2 (RatQ.le_trans hb hy.1))
     (RatQ.mul_le_mul_of_nonneg_left hy.2 (RatQ.le_trans ha (RatQ.le_trans hx.1 hx.2)))⟩

end EClosureCert.Core
