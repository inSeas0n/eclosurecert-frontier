/-
  EClosureCert.Proofs.CompositionalSafety — Pillar 5 Proofs (EC09, EC10, Outward Interval Gate,
  Pairwise W1-W8 Separation & WireJson Hygiene)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Actively consumes ConstellationCore.{RatQ, LinAlg, CertComb, WireJson, PairwiseWitness}.
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core
import EClosureCert.Spec.CompositionalSafety

namespace EClosureCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open EClosureCert.Spec
open EClosureCert.Core

/-! ### 1. Outward IEEE-754 Interval Gate Soundness & Mutual Exclusivity -/

theorem outwardLeGate_sound (ivLhs ivRhs : RatInterval) (lhs rhs : RatQ)
    (hL : InInterval ivLhs lhs) (hR : InInterval ivRhs rhs) :
    (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedValid → RatQ.le lhs rhs) ∧
    (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedInvalid → RatQ.lt rhs lhs) ∧
    ¬ (outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedValid ∧
       outwardLeGate ivLhs ivRhs = IntervalVerdict.certifiedInvalid) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    unfold outwardLeGate at hv
    cases h1 : RatQ.bleRat ivLhs.hi ivRhs.lo with
    | true =>
      have hhi := (bleRat_true_iff ivLhs.hi ivRhs.lo).mp h1
      exact RatQ.le_trans hL.2 (RatQ.le_trans hhi hR.1)
    | false =>
      rw [h1] at hv
      cases h2 : RatQ.bltRat ivRhs.hi ivLhs.lo with
      | true => rw [h2] at hv; cases hv
      | false => rw [h2] at hv; cases hv
  · intro hi
    unfold outwardLeGate at hi
    cases h1 : RatQ.bleRat ivLhs.hi ivRhs.lo with
    | true => rw [h1] at hi; cases hi
    | false =>
      rw [h1] at hi
      cases h2 : RatQ.bltRat ivRhs.hi ivLhs.lo with
      | true =>
        have hlt := (bltRat_true_iff ivRhs.hi ivLhs.lo).mp h2
        exact RatQ.lt_of_le_of_lt hR.2 (RatQ.lt_of_lt_of_le hlt hL.1)
      | false => rw [h2] at hi; cases hi
  · intro ⟨h1, h2⟩
    rw [h1] at h2
    cases h2

/-- Multi-constraint compositional upper-bound checker soundness via `ConstellationCore.CertComb.checkAllZip`. -/
theorem checkAllUpperBounds_sound (vals caps : List RatQ)
    (h : checkAllUpperBounds vals caps = true) :
    vals.length = caps.length ∧
    ∀ (i : Nat) (hv : i < vals.length) (hc : i < caps.length),
      RatQ.le vals[i] caps[i] := by
  have hz := checkAllZip_sound RatQ.bleRat vals caps h
  refine ⟨hz.1, fun i hv hc => (bleRat_true_iff vals[i] caps[i]).mp (hz.2 i hv hc)⟩

/-! ### 2. EC09 — Compositional 5-Pillar Safety (Simultaneous Elimination of All 8 Defect Classes) -/

theorem ec09_compositional_five_pillar_safety
    (g1 g2 g3 g4 g5 g6 g7 g8 f1 f2 f3 f4 f5 f6 f7 f8 : Prop)
    (h1 : g1 → ¬ f1) (h2 : g2 → ¬ f2) (h3 : g3 → ¬ f3) (h4 : g4 → ¬ f4)
    (h5 : g5 → ¬ f5) (h6 : g6 → ¬ f6) (h7 : g7 → ¬ f7) (h8 : g8 → ¬ f8)
    (hall : g1 ∧ g2 ∧ g3 ∧ g4 ∧ g5 ∧ g6 ∧ g7 ∧ g8) :
    ¬ (f1 ∨ f2 ∨ f3 ∨ f4 ∨ f5 ∨ f6 ∨ f7 ∨ f8) := by
  intro hf
  rcases hall with ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
  rcases hf with hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7 | hf8
  · exact h1 hg1 hf1
  · exact h2 hg2 hf2
  · exact h3 hg3 hf3
  · exact h4 hg4 hf4
  · exact h5 hg5 hf5
  · exact h6 hg6 hf6
  · exact h7 hg7 hf7
  · exact h8 hg8 hf8

/-! ### 3. EC10 — Anti-Goodhart Dual-TCB Dominance & Gaming Counterexample -/

/-- EC10 (Discharging Tier-1 `DualTcbDominanceSpec`): Ex-vendor `<= 5%` strictly implies
    inclusive `<= 5%` for any vendored canon size (including `5,525` LOC `ConstellationCore v1.6.0`). -/
theorem ec10_dual_tcb_dominance (tier1 owned vendor : Nat) :
    DualTcbDominanceSpec tier1 owned vendor := by
  intro hEx
  have hAdd : 5 * owned ≤ 5 * (owned + vendor) :=
    Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor)
  exact Nat.le_trans hEx hAdd

/-- Anti-Goodhart sharpness witness: `tcbGamingWitness` (`tier1 = 200`, `owned = 1000`, `vendor = 5525`)
    passes inclusive `<= 5%` (`20000 <= 32625`) yet fails ex-vendor `<= 5%` (`20000 > 5000`). -/
theorem ec10_anti_goodhart_gaming_detected :
    tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.fullRepoLoc ∧
    ¬ (tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.projectOwnedLoc) := by
  exact ⟨by decide, by decide⟩

/-! ### 4. Pairwise W1-W8 Witness Separation via `ConstellationCore.PairwiseWitness` -/

theorem pairwise_w1_to_w8_cert_ok :
    checkWitnessCert tagMatchesId strictIdLt w1ToW8Tags w1ToW8Ids = true := by
  decide

/-- Every pair `(i < j)` among witnesses `W1..W8` has strictly distinct `defectId`
    proved via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`. -/
theorem pairwise_w1_to_w8_strictly_distinct :
    ∀ (i j : Nat) (hi : i < w1ToW8Tags.length) (hj : j < w1ToW8Tags.length),
      i < j → w1ToW8Tags[i].defectId < w1ToW8Tags[j].defectId := by
  refine witness_pairwise_lift tagMatchesId strictIdLt
    (fun a b => a.defectId < b.defectId) w1ToW8Tags w1ToW8Ids pairwise_w1_to_w8_cert_ok ?_
  intro f1 f2 s1 s2 hv1 hv2 hp
  have h1 : f1.defectId = s1 := (of_decide_eq_true hv1).1
  have h2 : f2.defectId = s2 := (of_decide_eq_true hv2).1
  have hlt : s1 < s2 := Nat.le_of_ble_eq_true hp
  rw [h1, h2]
  exact hlt

/-! ### 5. `ConstellationCore.WireJson` LF Hygiene Certificate -/

theorem eclosure_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

end EClosureCert.Proofs
