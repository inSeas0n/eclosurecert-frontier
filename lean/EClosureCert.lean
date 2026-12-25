/-
  EClosureCert — Root Aggregator & Master Capstone for #90 EClosureCert-Frontier (arXiv:2610.35821)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Consumes 6/12 pillars of vendored ConstellationCore v1.6.0:
  RatQ, LinAlg, CertComb, WireJson, PairwiseWitness, BugCert.
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Spec.SecuritySpec
import EClosureCert.Core
import EClosureCert.Spec.GeneralizedEClosure
import EClosureCert.Spec.CrcRecertification
import EClosureCert.Spec.NonconvexAndAccounting
import EClosureCert.Spec.RandomizedEbh
import EClosureCert.Spec.CompositionalSafety
import EClosureCert.Proofs.GeneralizedEClosure
import EClosureCert.Proofs.CrcRecertification
import EClosureCert.Proofs.NonconvexAndAccounting
import EClosureCert.Proofs.RandomizedEbh
import EClosureCert.Proofs.CompositionalSafety
import EClosureCert.BugInjection.All

namespace EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open EClosureCert.Spec
open EClosureCert.Core
open EClosureCert.Proofs
open EClosureCert.BugInjection

/-- WireJson LF-hygiene re-export theorem (zero axioms). -/
theorem eclosurecert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  eclosure_wire_json_lf_hygiene cs

/-- Master 5-pillar + 8-witness + 8-BugCert capstone pack certifying the full
    arXiv:2610.35821 formal tower simultaneously. -/
theorem eclosurecert_frontier_complete_pack :
    -- P1 sharpness witnesses (Thm. 2.1, Prop. 2.2)
    RatQ.lt w1Alpha (LinAlg.sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (w1Losses i))) ∧
    RatQ.lt w2Alpha (LinAlg.sumFinRatQ (fun i : Fin 2 => RatQ.mul (w1Probs i) (RatQ.add (w2G i) (w2W i)))) ∧
    -- P2 two-type Table 1 + W3/W4 traps
    twoTypeValid twoTypeLimit ∧
    ¬ twoTypeValid twoTypePointwiseMin ∧
    ¬ LooCrcValidSpec w3NaiveLosses w3Alpha ∧
    -- P3 discrete-grid fixed-point trap W5 & U-eBH slack W6
    twoTypeValid (twoTypeGridProp37Sweep twoTypeEnv) ∧
    RatQ.lt (twoTypeGridProp37Sweep twoTypeEnv).aLL twoTypeEnv.aLL ∧
    RatQ.lt (uebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩)
            (ruebhTail (by decide : 0 < 3) w6Alpha w6E ⟨0, by decide⟩) ∧
    -- P4 RU-eBH / RC-eBH strict dominance W7/W8 + zero LP duality gap + Rem. 4.4 random-T trap
    RatQ.lt (ruebhTail (by decide : 0 < 3) w8Alpha w8E ⟨1, by decide⟩)
            (rcebhTail w8Alpha w8E ⟨1, by decide⟩) ∧
    RatQ.eqv (lpDualObjective w8Alpha w8E w8LpDualCert) (LinAlg.sumFinRatQ (rcebhTail w8Alpha w8E)) ∧
    -- P5 Dual-TCB anti-Goodhart + 8/8 PairwiseWitness + 8/8 BugCert disproofs
    tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.fullRepoLoc ∧
    ¬ (tcbGamingWitness.tier1Loc * 100 ≤ 5 * tcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass ecAllBugSlots = true := by
  refine ⟨w1_invalid_evalue_breaches_risk.2.2.2.2,
          w2_overspend_breaches_recert.2.2,
          twoType_table1_exact_values.2.2.1,
          w4_incomparable_admissible_min_breaks_HLL.2.2.2.2.2.2,
          w3_missing_share_breaches_loo.2.2.2.2.2,
          w5_discrete_grid_fixed_point_trap.2.2.2.2.2.2.1,
          w5_discrete_grid_fixed_point_trap.2.2.2.2.2.2.2.2,
          w6_uebh_unused_slack.2.2,
          w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap.2.2.2.2.2.2.1,
          w8_rcebh_strictly_dominates_ruebh_with_zero_lp_gap.2.2.2.2.2.2.2.2.2.2,
          ec10_anti_goodhart_gaming_detected.1,
          ec10_anti_goodhart_gaming_detected.2,
          ec_all_eight_bug_slots_verified.1⟩

end EClosureCert
