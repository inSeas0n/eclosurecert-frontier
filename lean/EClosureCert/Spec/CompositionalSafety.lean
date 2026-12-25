/-
  EClosureCert.Spec.CompositionalSafety — Pillar 5 Tier-2 Models (Compositional, Dual-TCB,
  Outward Interval Gate, Pairwise Witness Matrix & WireJson)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, axioms <= {propext}).
  Actively consumes ConstellationCore.{RatQ, LinAlg, CertComb, WireJson, PairwiseWitness, BugCert}.
-/
import Vendor.ConstellationCoreSingle
import EClosureCert.Core

namespace EClosureCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open EClosureCert.Core

/-- 3-way verified outward-interval verdict (fail-closed `unresolvedNumerical` on straddle). -/
inductive IntervalVerdict where
  | certifiedValid
  | certifiedInvalid
  | unresolvedNumerical
deriving DecidableEq, Repr

/-- Outward-interval gate checking `lhs <= rhs` given enclosing intervals `ivLhs`, `ivRhs`:
    - `certifiedValid` iff `ivLhs.hi <= ivRhs.lo`
    - `certifiedInvalid` iff `ivRhs.hi < ivLhs.lo`
    - `unresolvedNumerical` otherwise. -/
def outwardLeGate (ivLhs ivRhs : RatInterval) : IntervalVerdict :=
  if RatQ.bleRat ivLhs.hi ivRhs.lo then
    IntervalVerdict.certifiedValid
  else if RatQ.bltRat ivRhs.hi ivLhs.lo then
    IntervalVerdict.certifiedInvalid
  else
    IntervalVerdict.unresolvedNumerical

/-- Multi-constraint compositional certificate checker delegating directly to
    `ConstellationCore.CertComb.checkAllZip`. -/
def checkAllUpperBounds (vals caps : List RatQ) : Bool :=
  checkAllZip RatQ.bleRat vals caps

/-- 8-witness defect classification descriptor for pairwise separation via
    `ConstellationCore.PairwiseWitness`. -/
structure DefectWitnessTag where
  defectId : Nat
  pillarId : Nat
  code : Nat
deriving DecidableEq, Repr

/-- Canonical defect-tag list for W1-W8 (strictly increasing `defectId` 1..8). -/
def w1ToW8Tags : List DefectWitnessTag :=
  [ ⟨1, 1, 101⟩, ⟨2, 1, 102⟩, ⟨3, 2, 201⟩, ⟨4, 2, 202⟩,
    ⟨5, 3, 301⟩, ⟨6, 3, 302⟩, ⟨7, 4, 401⟩, ⟨8, 4, 402⟩ ]

/-- Shifted-witness natural tag list matching `w1ToW8Tags` for `PairwiseWitness.checkWitnessCert`. -/
def w1ToW8Ids : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- Strict ordering predicate on defect witness IDs. -/
def strictIdLt (a b : Nat) : Bool := Nat.blt a b

/-- Tag-to-ID validity predicate for `PairwiseWitness.checkWitnessCert`. -/
def tagMatchesId (t : DefectWitnessTag) (n : Nat) : Bool :=
  decide (t.defectId = n ∧ 1 ≤ t.pillarId ∧ t.pillarId ≤ 4)

/-- 5-strata Dual-TCB accounting record (ConstellationCore v1.6.0 = 5,525 raw lines). -/
structure DualTcbCounts where
  tier1Loc : Nat
  tier2Loc : Nat
  proofsLoc : Nat
  safeHostLoc : Nat
  vendorLoc : Nat
deriving DecidableEq, Repr

def DualTcbCounts.projectOwnedLoc (c : DualTcbCounts) : Nat :=
  c.tier1Loc + c.tier2Loc + c.proofsLoc + c.safeHostLoc

def DualTcbCounts.fullRepoLoc (c : DualTcbCounts) : Nat :=
  c.projectOwnedLoc + c.vendorLoc

/-- Concrete anti-Goodhart gaming counterexample: `tier1 = 200`, `owned = 1000` (20% > 5%),
    `vendor = 5525` (`full = 6525`, inclusive `200/6525 = 3.06% <= 5%`). -/
def tcbGamingWitness : DualTcbCounts :=
  ⟨200, 300, 300, 200, 5525⟩

end EClosureCert.Spec
