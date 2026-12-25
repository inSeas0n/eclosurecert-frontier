/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator
  Emits 128 balanced exact-rational golden vectors across 8 families (16 each) using
  `ConstellationCore.WireJson`:
    1. eclosure_menu                (16 vectors: Thm. 2.1 certified menu / Prop. 2.2 recert + W1, W2)
    2. crc_loo_equal_share          (16 vectors: Lem. 3.1 / Thm. 3.2 equal-share budgets + W3)
    3. two_type_iter_contraction    (16 vectors: Table 1 exact two-type recurrence k=0..11 + crc + limit + alt + W4)
    4. nonconvex_grid_sweep         (16 vectors: Prop. 3.7 count-weighted update & App. B.5 grid sweep W5)
    5. charge_accounting_identities (16 vectors: Sec. 4.3 charge accounting & E[kappa] identities)
    6. ruebh_vs_uebh_dominance      (16 vectors: Prop. 4.1 e-BH <= U-eBH <= RU-eBH incl. W6, W7)
    7. rcebh_minorant_lp_duality    (16 vectors: Prop. 4.2 O(K) minorant S^#, q^#, E[kappa^#] incl. W8)
    8. rem44_and_interval_gate      (16 vectors: 8 Rem. 4.4 random-T states + 8 outward interval gates)

  CLI: `lake exe emit_golden_vectors --stdout`
-/
import EClosureCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson
open EClosureCert.Core
open EClosureCert.Spec

/-! ### 1. Canonical Reduced Rational & Vector JSON Serialization (`ConstellationCore.WireJson`) -/

private def mkQ (num : Int) (den : Nat) : RatQ :=
  if h : 0 < den then ⟨num, den, h⟩ else RatQ.ofInt num

private def reduceRat (q : RatQ) : RatQ :=
  if q.num == 0 then RatQ.zero
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else
      let d' := Nat.div q.den g
      if h : 0 < d' then ⟨q.num / (g : Int), d', h⟩ else q

private def jRat (q : RatQ) : String :=
  let r := reduceRat q
  jArr [jInt r.num, jNat r.den]

private def finToList {n : Nat} (f : Fin n → α) : List α :=
  (List.finRange n).map f

private def jRatVec {n : Nat} (v : Fin n → RatQ) : String :=
  jArr ((finToList v).map jRat)

private def jRatList (xs : List RatQ) : String :=
  jArr (xs.map jRat)

private def mkSafeIv (lo hi : RatQ) : RatInterval :=
  match h : RatQ.bleRat lo hi with
  | true => ⟨lo, hi, (bleRat_true_iff lo hi).mp h⟩
  | false => ⟨hi, lo, ecLeOfLt ((bleRat_false_iff lo hi).mp h)⟩

private def ivVerdictStr : IntervalVerdict → String
  | IntervalVerdict.certifiedValid => "CERTIFIED_VALID"
  | IntervalVerdict.certifiedInvalid => "CERTIFIED_INVALID"
  | IntervalVerdict.unresolvedNumerical => "UNRESOLVED_NUMERICAL"

/-! ### 2. Family 1: `eclosure_menu` (16 vectors: Thm. 2.1 + Prop. 2.2 + W1/W2) -/

private def buildFamily1 : List String :=
  -- 8 generalized e-closure menu checks (including W1 at idx 0)
  let eMenuCases : List (Nat × RatQ × List RatQ × List RatQ × List RatQ) := [
    (0, mkQ 1 10, [mkQ 1 2, mkQ 1 2], [mkQ 3 1, mkQ 0 1], [mkQ 7 32, mkQ 0 1]),
    (1, mkQ 1 10, [mkQ 1 2, mkQ 1 2], [mkQ 1 1, mkQ 1 1], [mkQ 1 10, mkQ 1 10]),
    (2, mkQ 1 5,  [mkQ 1 3, mkQ 2 3], [mkQ 3 2, mkQ 3 4], [mkQ 3 10, mkQ 3 20]),
    (3, mkQ 1 4,  [mkQ 1 4, mkQ 3 4], [mkQ 2 1, mkQ 2 3], [mkQ 1 2, mkQ 1 6]),
    (4, mkQ 1 10, [mkQ 1 4, mkQ 1 4, mkQ 1 2], [mkQ 2 1, mkQ 1 1, mkQ 1 2], [mkQ 1 5, mkQ 1 10, mkQ 1 20]),
    (5, mkQ 1 5,  [mkQ 1 5, mkQ 2 5, mkQ 2 5], [mkQ 5 2, mkQ 1 1, mkQ 1 4], [mkQ 1 2, mkQ 1 5, mkQ 1 20]),
    (6, mkQ 1 8,  [mkQ 1 2, mkQ 1 2], [mkQ 3 1, mkQ 1 1], [mkQ 3 8, mkQ 1 8]),
    (7, mkQ 3 20, [mkQ 2 5, mkQ 3 5], [mkQ 5 4, mkQ 5 6], [mkQ 3 16, mkQ 1 8])
  ]
  let f1a := eMenuCases.map fun (idx, alpha, probs, evals, losses) =>
    let expE := probs.zip evals |>.foldl (fun acc (p, e) => RatQ.add acc (RatQ.mul p e)) RatQ.zero
    let expL := probs.zip losses |>.foldl (fun acc (p, l) => RatQ.add acc (RatQ.mul p l)) RatQ.zero
    let eValid := RatQ.bleRat expE RatQ.one
    let certAction := (losses.zip evals).all fun (l, e) => RatQ.bleRat l (RatQ.mul alpha e)
    let riskValid := RatQ.bleRat expL alpha
    jObj [
      jField "id" (jStr s!"f1_eclosure_{idx}"),
      jField "family" (jStr "eclosure_menu"),
      jField "kind" (jStr "eclosure_menu"),
      jField "alpha" (jRat alpha),
      jField "probs" (jRatList probs),
      jField "e_vals" (jRatList evals),
      jField "losses" (jRatList losses),
      jField "exp_e" (jRat expE),
      jField "exp_loss" (jRat expL),
      jField "e_valid" (jBool eValid),
      jField "action_certified" (jBool certAction),
      jField "risk_controlled" (jBool riskValid)
    ]
  -- 8 conditional recertification checks (Prop. 2.2, including W2 at idx 0)
  let recertCases : List (Nat × RatQ × List RatQ × List RatQ × List RatQ × List RatQ × List RatQ) := [
    (0, mkQ 1 5,  [mkQ 1 2, mkQ 1 2], [RatQ.zero, RatQ.zero], [RatQ.zero, RatQ.zero], [mkQ 1 5, mkQ 1 5], [RatQ.ofInt 2, RatQ.zero]),
    (1, mkQ 1 5,  [mkQ 1 2, mkQ 1 2], [mkQ 1 10, mkQ 1 20], [mkQ 1 8, mkQ 1 10], [mkQ 1 5, mkQ 1 5], [mkQ 3 40, mkQ 1 10]),
    (2, mkQ 1 4,  [mkQ 1 3, mkQ 2 3], [mkQ 1 10, mkQ 1 5],  [mkQ 3 20, mkQ 1 5], [mkQ 1 4, mkQ 1 4], [mkQ 1 10, mkQ 1 20]),
    (3, mkQ 1 10, [mkQ 1 4, mkQ 3 4], [mkQ 1 20, mkQ 1 25], [mkQ 3 50, mkQ 1 20],[mkQ 1 10, mkQ 1 10],[mkQ 1 25, mkQ 1 20]),
    (4, mkQ 3 10, [mkQ 1 2, mkQ 1 2], [mkQ 1 10, mkQ 1 5],  [mkQ 1 5, mkQ 1 4],  [mkQ 3 10, mkQ 3 10],[mkQ 1 10, mkQ 1 20]),
    (5, mkQ 1 5,  [mkQ 1 2, mkQ 1 2], [mkQ 1 10, mkQ 1 10], [mkQ 1 10, mkQ 1 10],[mkQ 1 5, mkQ 1 5], [mkQ 1 5, mkQ 1 10]),
    (6, mkQ 1 8,  [mkQ 1 3, mkQ 1 3, mkQ 1 3], [mkQ 1 20, mkQ 1 16, mkQ 1 40], [mkQ 1 16, mkQ 1 12, mkQ 1 20], [mkQ 1 8, mkQ 1 8, mkQ 1 8], [mkQ 1 16, mkQ 1 24, mkQ 3 40]),
    (7, mkQ 1 4,  [mkQ 2 5, mkQ 3 5], [mkQ 1 8, mkQ 1 10], [mkQ 3 16, mkQ 3 20], [mkQ 1 4, mkQ 1 4], [mkQ 1 16, mkQ 1 10])
  ]
  let f1b := recertCases.map fun (idx, alpha, probs, gs, hs, bs, ws) =>
    let expGW := probs.zip (gs.zip ws) |>.foldl (fun acc (p, (g, w)) => RatQ.add acc (RatQ.mul p (RatQ.add g w))) RatQ.zero
    let expB := probs.zip bs |>.foldl (fun acc (p, b) => RatQ.add acc (RatQ.mul p b)) RatQ.zero
    let slackOk := ((hs.zip bs).zip ws).all fun ((h, b), w) => RatQ.bleRat RatQ.zero w && RatQ.bleRat w (RatQ.sub b h)
    let gLeH := (gs.zip hs).all fun (g, h) => RatQ.bleRat g h
    let bOk := RatQ.bleRat expB alpha
    let recertRiskOk := RatQ.bleRat expGW alpha
    jObj [
      jField "id" (jStr s!"f1_cond_recert_{idx}"),
      jField "family" (jStr "eclosure_menu"),
      jField "kind" (jStr "cond_recert"),
      jField "alpha" (jRat alpha),
      jField "probs" (jRatList probs),
      jField "g_cond" (jRatList gs),
      jField "h_bound" (jRatList hs),
      jField "b_bound" (jRatList bs),
      jField "w_cond" (jRatList ws),
      jField "exp_g_plus_w" (jRat expGW),
      jField "assumptions_ok" (jBool (slackOk && gLeH && bOk)),
      jField "risk_controlled" (jBool recertRiskOk)
    ]
  f1a ++ f1b

/-! ### 3. Family 2: `crc_loo_equal_share` (16 vectors: Lem. 3.1 / Thm. 3.2 + W3) -/

private def emitCrcLooVector {n : Nat} (vid : String) (alpha : RatQ)
    (rA rNew : Fin (n + 1) → RatQ) : String :=
  let tA := reduceRat (crcTotalLoss rA)
  let tNew := reduceRat (crcTotalLoss rNew)
  let cap := reduceRat (RatQ.mul (ecOfNat (n + 1)) alpha)
  let delta := reduceRat (crcUnusedBudget rA alpha)
  let share := reduceRat (crcEqualShare rA alpha)
  let budgets := crcEqualBudget rA alpha
  let validA := RatQ.bleRat tA cap
  let validNew := RatQ.bleRat tNew cap
  let stepOk := (List.finRange (n + 1)).all fun i => RatQ.bleRat (RatQ.sub (rNew i) (rA i)) share
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "crc_loo_equal_share"),
    jField "kind" (jStr "crc_loo_step"),
    jField "n" (jNat n),
    jField "alpha" (jRat alpha),
    jField "r_base" (jRatVec rA),
    jField "r_new" (jRatVec rNew),
    jField "total_base" (jRat tA),
    jField "total_new" (jRat tNew),
    jField "budget_cap" (jRat cap),
    jField "unused_budget" (jRat delta),
    jField "equal_share" (jRat share),
    jField "equal_budgets" (jRatVec budgets),
    jField "base_valid" (jBool validA),
    jField "step_feasible" (jBool stepOk),
    jField "new_valid" (jBool validNew)
  ]

private def mkFinVec {m : Nat} (xs : List RatQ) : Fin m → RatQ :=
  fun i => xs.getD i.val RatQ.zero

private def buildFamily2 : List String := [
  emitCrcLooVector (n := 2) "f2_w3_missing_share" w3Alpha w3BaseLosses w3NaiveLosses,
  emitCrcLooVector (n := 2) "f2_w3_fixed_share" w3Alpha w3BaseLosses (mkFinVec [mkQ 1 2, mkQ 1 2, mkQ 1 2]),
  emitCrcLooVector (n := 2) "f2_n2_tight_zero_slack" (mkQ 1 2) (mkFinVec [mkQ 1 2, mkQ 1 2, mkQ 1 2]) (mkFinVec [mkQ 1 2, mkQ 1 2, mkQ 1 2]),
  emitCrcLooVector (n := 2) "f2_n2_asymmetric_valid" (mkQ 2 5) (mkFinVec [mkQ 1 5, mkQ 2 5, mkQ 3 10]) (mkFinVec [mkQ 3 10, mkQ 1 2, mkQ 2 5]),
  emitCrcLooVector (n := 3) "f2_n3_valid_equal" (mkQ 1 4) (mkFinVec [mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8]) (mkFinVec [mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4]),
  emitCrcLooVector (n := 3) "f2_n3_overshoot_one" (mkQ 1 4) (mkFinVec [mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8]) (mkFinVec [mkQ 3 4, mkQ 1 4, mkQ 1 4, mkQ 1 4]),
  emitCrcLooVector (n := 4) "f2_n4_valid_step" (mkQ 1 5) (mkFinVec [mkQ 1 10, mkQ 1 10, mkQ 1 5, mkQ 1 10, mkQ 0 1]) (mkFinVec [mkQ 1 5, mkQ 1 5, mkQ 3 10, mkQ 1 5, mkQ 1 10]),
  emitCrcLooVector (n := 4) "f2_n4_strict_slack" (mkQ 3 10) (mkFinVec [mkQ 1 10, mkQ 1 5, mkQ 1 5, mkQ 1 10, mkQ 1 5]) (mkFinVec [mkQ 1 5, mkQ 3 10, mkQ 3 10, mkQ 1 5, mkQ 3 10]),
  emitCrcLooVector (n := 5) "f2_n5_valid" (mkQ 1 3) (mkFinVec [mkQ 1 6, mkQ 1 6, mkQ 1 3, mkQ 1 6, mkQ 1 6, mkQ 1 3]) (mkFinVec [mkQ 5 18, mkQ 5 18, mkQ 4 9, mkQ 5 18, mkQ 5 18, mkQ 4 9]),
  emitCrcLooVector (n := 5) "f2_n5_infeasible_step" (mkQ 1 6) (mkFinVec [mkQ 1 6, mkQ 1 6, mkQ 1 6, mkQ 1 6, mkQ 1 6, mkQ 1 12]) (mkFinVec [mkQ 1 3, mkQ 1 3, mkQ 1 6, mkQ 1 6, mkQ 1 6, mkQ 1 12]),
  emitCrcLooVector (n := 7) "f2_n7_valid_uniform" (mkQ 1 4) (mkFinVec [mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8]) (mkFinVec [mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4, mkQ 1 4]),
  emitCrcLooVector (n := 7) "f2_n7_valid_sparse" (mkQ 1 8) (mkFinVec [mkQ 1 2, mkQ 0 1, mkQ 0 1, mkQ 0 1, mkQ 0 1, mkQ 0 1, mkQ 0 1, mkQ 0 1]) (mkFinVec [mkQ 9 16, mkQ 1 16, mkQ 1 16, mkQ 1 16, mkQ 1 16, mkQ 1 16, mkQ 1 16, mkQ 1 16]),
  emitCrcLooVector (n := 1) "f2_n1_exact_half" (mkQ 1 2) (mkFinVec [mkQ 1 4, mkQ 1 4]) (mkFinVec [mkQ 1 2, mkQ 1 2]),
  emitCrcLooVector (n := 1) "f2_n1_breach" (mkQ 1 2) (mkFinVec [mkQ 1 4, mkQ 1 4]) (mkFinVec [mkQ 3 4, mkQ 3 4]),
  emitCrcLooVector (n := 9) "f2_n9_valid_10" (mkQ 1 10) (mkFinVec [mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20]) (mkFinVec [mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10]),
  emitCrcLooVector (n := 9) "f2_n9_breach_10" (mkQ 1 10) (mkFinVec [mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20]) (mkFinVec [mkQ 1 2, mkQ 1 2, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20, mkQ 1 20])
]

/-! ### 4. Family 3: `two_type_iter_contraction` (16 vectors: Table 1 exact recurrence + W4) -/

private def twoTypeValidBool (A : TwoTypeCtrl) : Bool :=
  let cap := mkQ 3 2
  let h := twoTypeH A
  let u := twoTypeU A
  let v := twoTypeV A
  RatQ.bleRat RatQ.zero A.aHH && RatQ.bleRat A.aHH RatQ.one &&
  RatQ.bleRat RatQ.zero A.aHL && RatQ.bleRat A.aHL RatQ.one &&
  RatQ.bleRat RatQ.zero A.aLL && RatQ.bleRat A.aLL RatQ.one &&
  RatQ.bleRat (RatQ.mul (RatQ.ofInt 3) h) cap &&
  RatQ.bleRat (RatQ.add (RatQ.mul ecTwo u) (RatQ.mul ecHalf h)) cap &&
  RatQ.bleRat (RatQ.add u v) cap &&
  RatQ.bleRat (RatQ.mul (mkQ 3 2) v) cap

private def emitTwoTypeVector (vid label : String) (kIter : Nat) (isIter : Bool) (A : TwoTypeCtrl) : String :=
  let h := reduceRat (twoTypeH A)
  let u := reduceRat (twoTypeU A)
  let v := reduceRat (twoTypeV A)
  let cHHH := reduceRat (RatQ.mul (RatQ.ofInt 3) h)
  let cHHL := reduceRat (RatQ.add (RatQ.mul ecTwo u) (RatQ.mul ecHalf h))
  let cHLL := reduceRat (RatQ.add u v)
  let cLLL := reduceRat (RatQ.mul (mkQ 3 2) v)
  let rhoPow := reduceRat (ecPowQ (crcRho 2) kIter)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "two_type_iter_contraction"),
    jField "kind" (jStr "two_type_ctrl"),
    jField "label" (jStr label),
    jField "is_iter" (jBool isIter),
    jField "k" (jNat kIter),
    jField "a_HH" (jRat A.aHH),
    jField "a_HL" (jRat A.aHL),
    jField "a_LL" (jRat A.aLL),
    jField "c_HHH" (jRat cHHH),
    jField "c_HHL" (jRat cHHL),
    jField "c_HLL" (jRat cHLL),
    jField "c_LLL" (jRat cLLL),
    jField "valid" (jBool (twoTypeValidBool A)),
    jField "rho_pow_k" (jRat rhoPow)
  ]

private def buildFamily3 : List String :=
  let iters := (List.range 12).map fun k =>
    emitTwoTypeVector s!"f3_iter_k{k}" s!"iter_k{k}" k true (twoTypeIter k)
  iters ++ [
    emitTwoTypeVector "f3_crc_baseline" "crc_baseline" 0 false twoTypeCrc,
    emitTwoTypeVector "f3_limit_exact" "limit_exact" 0 false twoTypeLimit,
    emitTwoTypeVector "f3_alt_admissible" "alt_admissible" 0 false twoTypeAltAdmissible,
    emitTwoTypeVector "f3_w4_pointwise_min" "w4_pointwise_min" 0 false twoTypePointwiseMin
  ]

/-! ### 5. Family 4: `nonconvex_grid_sweep` (16 vectors: Prop. 3.7 count-weighted update + App. B.5 W5) -/

private def buildFamily4 : List String :=
  -- 8 exact Prop. 3.7 count-weighted update checks (Eq. 3.13)
  let p37Cases : List (Nat × Nat × Nat × RatQ × RatQ × RatQ × RatQ) := [
    (0, 2, 1, mkQ 1 1,  mkQ 9 10, mkQ 3 4, mkQ 1 2),
    (1, 2, 2, mkQ 1 1,  mkQ 9 10, mkQ 3 4, mkQ 1 2),
    (2, 2, 0, mkQ 11 10, mkQ 9 10, mkQ 3 4, mkQ 1 2),
    (3, 4, 2, mkQ 3 2,  mkQ 4 5,  mkQ 1 2, mkQ 1 2),
    (4, 4, 3, mkQ 3 2,  mkQ 4 5,  mkQ 1 2, mkQ 1 2),
    (5, 9, 4, mkQ 4 1,  mkQ 3 5,  mkQ 2 5, mkQ 1 2),
    (6, 9, 4, mkQ 9 2,  mkQ 3 5,  mkQ 2 5, mkQ 1 2),
    (7, 5, 1, mkQ 2 1,  mkQ 1 1,  mkQ 1 2, mkQ 1 2)
  ]
  let f4a := p37Cases.map fun (idx, n, nu, tOld, lNew, lOld, alpha) =>
    let cap := reduceRat (RatQ.mul (ecOfNat (n + 1)) alpha)
    let delta := reduceRat (RatQ.sub cap tOld)
    let cost := reduceRat (RatQ.mul (ecOfNat (nu + 1)) (RatQ.sub lNew lOld))
    let tNew := reduceRat (RatQ.add tOld cost)
    let feasible := RatQ.bleRat cost delta
    jObj [
      jField "id" (jStr s!"f4_prop37_{idx}"),
      jField "family" (jStr "nonconvex_grid_sweep"),
      jField "kind" (jStr "prop37_update"),
      jField "n" (jNat n),
      jField "nu" (jNat nu),
      jField "t_old" (jRat tOld),
      jField "l_new" (jRat lNew),
      jField "l_old" (jRat lOld),
      jField "alpha" (jRat alpha),
      jField "delta" (jRat delta),
      jField "cost" (jRat cost),
      jField "t_new" (jRat tNew),
      jField "feasible" (jBool feasible)
    ]
  -- 8 two-type discrete-grid R_grid vs Prop. 3.7 sweep vectors (starting from valid controllers)
  let starts : List (Nat × TwoTypeCtrl) := [
    (0, twoTypeEnv),
    (1, twoTypeCrc),
    (2, ⟨mkQ 1 2, mkQ 1 2, mkQ 1 2⟩),
    (3, ⟨mkQ 1 2, mkQ 1 2, mkQ 2 5⟩),
    (4, ⟨mkQ 1 2, mkQ 1 2, mkQ 1 4⟩),
    (5, ⟨mkQ 1 2, mkQ 2 5, mkQ 1 2⟩),
    (6, ⟨mkQ 1 2, mkQ 2 5, mkQ 2 5⟩),
    (7, twoTypeAltAdmissible)
  ]
  let gridVals : List RatQ := [mkQ 1 10, mkQ 1 4, mkQ 2 5, mkQ 1 2, RatQ.one]
  let f4b := starts.map fun (idx, c0) =>
    let rG := twoTypeGridRStep c0
    let sw := twoTypeGridProp37Sweep c0
    jObj [
      jField "id" (jStr s!"f4_grid_sweep_{idx}"),
      jField "family" (jStr "nonconvex_grid_sweep"),
      jField "kind" (jStr "two_type_grid_sweep"),
      jField "grid" (jRatList gridVals),
      jField "start" (jRatList [c0.aHH, c0.aHL, c0.aLL]),
      jField "r_grid" (jRatList [rG.aHH, rG.aHL, rG.aLL]),
      jField "prop37_sweep" (jRatList [sw.aHH, sw.aHL, sw.aLL]),
      jField "r_grid_valid" (jBool (twoTypeValidBool rG)),
      jField "sweep_valid" (jBool (twoTypeValidBool sw))
    ]
  f4a ++ f4b

/-! ### 6. Family 5: `charge_accounting_identities` (16 vectors: Sec. 4.3 arbitrary `K`) -/

private def emitAccountingVector {K : Nat} (vid : String) (pk : Fin K → RatQ) : String :=
  let tails := boostTail pk
  let charges := boostCharge pk
  let cumCharges := boostCumCharge pk
  let expRej := reduceRat (boostExpRej pk)
  let sumTails := reduceRat (sumFinRatQ tails)
  let sumOdd := reduceRat (sumFinRatQ (fun r : Fin K => RatQ.mul (ecOfNat (2 * r.val + 1)) (charges r)))
  let sumCum := reduceRat (sumFinRatQ (fun s : Fin K => RatQ.mul (if s.val = 0 then RatQ.one else ecTwo) (cumCharges s)))
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "charge_accounting_identities"),
    jField "kind" (jStr "charge_accounting"),
    jField "K" (jNat K),
    jField "pk" (jRatVec pk),
    jField "tails" (jRatVec tails),
    jField "charges" (jRatVec charges),
    jField "cum_charges" (jRatVec cumCharges),
    jField "exp_rej" (jRat expRej),
    jField "sum_tails" (jRat sumTails),
    jField "sum_odd_charges" (jRat sumOdd),
    jField "sum_weighted_cum" (jRat sumCum)
  ]

private def buildFamily5 : List String := [
  emitAccountingVector (K := 2) "f5_acc_k2_0" (mkFinVec [mkQ 1 4, mkQ 1 4]),
  emitAccountingVector (K := 2) "f5_acc_k2_1" (mkFinVec [mkQ 1 3, mkQ 1 2]),
  emitAccountingVector (K := 2) "f5_acc_k2_2" (mkFinVec [RatQ.zero, mkQ 3 5]),
  emitAccountingVector (K := 3) "f5_acc_k3_0" (mkFinVec [mkQ 1 6, mkQ 1 6, mkQ 1 6]),
  emitAccountingVector (K := 3) "f5_acc_k3_1" (mkFinVec [mkQ 1 10, mkQ 2 15, mkQ 1 5]),
  emitAccountingVector (K := 3) "f5_acc_k3_2" (mkFinVec [mkQ 1 60, RatQ.zero, mkQ 9 20]),
  emitAccountingVector (K := 3) "f5_acc_k3_3" (mkFinVec [mkQ 1 3, mkQ 1 4, mkQ 1 5]),
  emitAccountingVector (K := 4) "f5_acc_k4_0" (mkFinVec [mkQ 1 8, mkQ 1 8, mkQ 1 8, mkQ 1 8]),
  emitAccountingVector (K := 4) "f5_acc_k4_1" (mkFinVec [mkQ 1 10, mkQ 1 5, mkQ 3 20, mkQ 1 4]),
  emitAccountingVector (K := 4) "f5_acc_k4_2" (mkFinVec [RatQ.zero, mkQ 1 4, RatQ.zero, mkQ 1 2]),
  emitAccountingVector (K := 4) "f5_acc_k4_3" (mkFinVec [mkQ 1 12, mkQ 1 6, mkQ 1 12, mkQ 1 3]),
  emitAccountingVector (K := 5) "f5_acc_k5_0" (mkFinVec [mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10, mkQ 1 10]),
  emitAccountingVector (K := 5) "f5_acc_k5_1" (mkFinVec [mkQ 1 20, mkQ 1 10, mkQ 3 20, mkQ 1 5, mkQ 1 4]),
  emitAccountingVector (K := 6) "f5_acc_k6_0" (mkFinVec [mkQ 1 12, mkQ 1 12, mkQ 1 12, mkQ 1 12, mkQ 1 12, mkQ 1 12]),
  emitAccountingVector (K := 6) "f5_acc_k6_1" (mkFinVec [RatQ.zero, mkQ 1 10, mkQ 1 10, mkQ 1 5, mkQ 1 10, mkQ 3 10]),
  emitAccountingVector (K := 1) "f5_acc_k1_0" (mkFinVec [mkQ 3 7])
]

/-! ### 7. Family 6 (`ruebh_vs_uebh_dominance`) & Family 7 (`rcebh_minorant_lp_duality`) -/

private def emitEbhSuiteVector {K : Nat} (hK : 0 < K) (vid family kind : String)
    (alpha : RatQ) (e : Fin K → RatQ) : String :=
  let ebhK := ebhCount alpha e
  let qU := uebhTail hK alpha e
  let qRU := ruebhTail hK alpha e
  let pkRU := ruebhPk hK alpha e
  let cRU := boostCharge pkRU
  let sMinor := List.range (K + 1) |>.map (rcebhMinorant alpha e)
  let cRC := rcebhCharge alpha e
  let qRC := rcebhTail alpha e
  let expU := reduceRat (sumFinRatQ qU)
  let expRU := reduceRat (sumFinRatQ qRU)
  let expRC := reduceRat (sumFinRatQ qRC)
  let verts := (rcebhHullVertices alpha e).map Prod.fst
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr family),
    jField "kind" (jStr kind),
    jField "K" (jNat K),
    jField "alpha" (jRat alpha),
    jField "e_ord" (jRatVec e),
    jField "ebh_count" (jNat ebhK),
    jField "uebh_tails" (jRatVec qU),
    jField "ruebh_tails" (jRatVec qRU),
    jField "ruebh_pk" (jRatVec pkRU),
    jField "ruebh_charges" (jRatVec cRU),
    jField "rcebh_minorant" (jRatList sMinor),
    jField "rcebh_hull_vertices" (jNatList verts),
    jField "rcebh_charges" (jRatVec cRC),
    jField "rcebh_tails" (jRatVec qRC),
    jField "exp_rej_uebh" (jRat expU),
    jField "exp_rej_ruebh" (jRat expRU),
    jField "exp_rej_rcebh" (jRat expRC)
  ]

private def buildFamily6 : List String := [
  emitEbhSuiteVector (by decide : 0 < 3) "f6_w6_uebh_slack" "ruebh_vs_uebh_dominance" "ebh_suite" w6Alpha w6E,
  emitEbhSuiteVector (by decide : 0 < 3) "f6_w7_ruebh_dom" "ruebh_vs_uebh_dominance" "ebh_suite" w7Alpha w7E,
  emitEbhSuiteVector (by decide : 0 < 2) "f6_k2_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 4) (mkFinVec [RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 2) "f6_k2_1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 5) (mkFinVec [RatQ.ofInt 6, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 3) "f6_k3_cap1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 2) (mkFinVec [RatQ.ofInt 5, RatQ.ofInt 3, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 3) "f6_k3_zeros" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 9, RatQ.zero, RatQ.zero]),
  emitEbhSuiteVector (by decide : 0 < 4) "f6_k4_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 10, RatQ.ofInt 6, RatQ.ofInt 3, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 4) "f6_k4_1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 5) (mkFinVec [RatQ.ofInt 12, RatQ.ofInt 8, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 4) "f6_k4_equal" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 8) (mkFinVec [RatQ.ofInt 5, RatQ.ofInt 5, RatQ.ofInt 5, RatQ.ofInt 5]),
  emitEbhSuiteVector (by decide : 0 < 5) "f6_k5_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 15, RatQ.ofInt 9, RatQ.ofInt 6, RatQ.ofInt 3, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 5) "f6_k5_1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 20) (mkFinVec [RatQ.ofInt 25, RatQ.ofInt 12, RatQ.ofInt 8, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 6) "f6_k6_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 20, RatQ.ofInt 12, RatQ.ofInt 9, RatQ.ofInt 5, RatQ.ofInt 3, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 6) "f6_k6_1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 3 20) (mkFinVec [RatQ.ofInt 14, RatQ.ofInt 10, RatQ.ofInt 7, RatQ.ofInt 4, RatQ.ofInt 2, RatQ.zero]),
  emitEbhSuiteVector (by decide : 0 < 8) "f6_k8_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 30, RatQ.ofInt 18, RatQ.ofInt 12, RatQ.ofInt 8, RatQ.ofInt 5, RatQ.ofInt 3, RatQ.ofInt 2, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 8) "f6_k8_1" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 20) (mkFinVec [RatQ.ofInt 50, RatQ.ofInt 25, RatQ.ofInt 15, RatQ.ofInt 10, RatQ.ofInt 6, RatQ.ofInt 4, RatQ.ofInt 2, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 1) "f6_k1_0" "ruebh_vs_uebh_dominance" "ebh_suite" (mkQ 1 5) (mkFinVec [RatQ.ofInt 3])
]

private def buildFamily7 : List String := [
  emitEbhSuiteVector (by decide : 0 < 3) "f7_w8_rcebh_lp" "rcebh_minorant_lp_duality" "ebh_suite" w8Alpha w8E,
  emitEbhSuiteVector (by decide : 0 < 3) "f7_k3_nonconvex_beta" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 10, RatQ.ofInt 5, RatQ.ofInt 5]),
  emitEbhSuiteVector (by decide : 0 < 3) "f7_k3_cap_active" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 4) (mkFinVec [RatQ.ofInt 10, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 4) "f7_k4_hull_pop" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 16, RatQ.ofInt 8, RatQ.ofInt 4, RatQ.ofInt 4]),
  emitEbhSuiteVector (by decide : 0 < 4) "f7_k4_two_faces" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 20, RatQ.ofInt 10, RatQ.ofInt 5, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 4) "f7_k4_flat_tail" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 5) (mkFinVec [RatQ.ofInt 9, RatQ.ofInt 3, RatQ.ofInt 3, RatQ.ofInt 3]),
  emitEbhSuiteVector (by decide : 0 < 5) "f7_k5_geometric" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 32, RatQ.ofInt 16, RatQ.ofInt 8, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 5) "f7_k5_cap_blend" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 5) (mkFinVec [RatQ.ofInt 20, RatQ.ofInt 10, RatQ.ofInt 6, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 5) "f7_k5_heavy_head" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 20) (mkFinVec [RatQ.ofInt 80, RatQ.ofInt 10, RatQ.ofInt 5, RatQ.ofInt 3, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 6) "f7_k6_multi_vertex" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 30, RatQ.ofInt 15, RatQ.ofInt 10, RatQ.ofInt 6, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 6) "f7_k6_cap1_sat" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 4) (mkFinVec [RatQ.ofInt 24, RatQ.ofInt 12, RatQ.ofInt 6, RatQ.ofInt 4, RatQ.ofInt 2, RatQ.ofInt 1]),
  emitEbhSuiteVector (by decide : 0 < 6) "f7_k6_step_cliff" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 18, RatQ.ofInt 18, RatQ.ofInt 18, RatQ.ofInt 2, RatQ.ofInt 2, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 7) "f7_k7_harmonic" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 10) (mkFinVec [RatQ.ofInt 42, RatQ.ofInt 21, RatQ.ofInt 14, RatQ.ofInt 10, RatQ.ofInt 7, RatQ.ofInt 5, RatQ.ofInt 3]),
  emitEbhSuiteVector (by decide : 0 < 8) "f7_k8_convex_minorant" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 20) (mkFinVec [RatQ.ofInt 64, RatQ.ofInt 32, RatQ.ofInt 16, RatQ.ofInt 8, RatQ.ofInt 8, RatQ.ofInt 4, RatQ.ofInt 4, RatQ.ofInt 2]),
  emitEbhSuiteVector (by decide : 0 < 4) "f7_k4_reflex_ab_scale" "rcebh_minorant_lp_duality" "ebh_suite" (mkQ 1 20) (mkFinVec [mkQ 2725 10, mkQ 843 10, mkQ 125 10, mkQ 15 100]),
  emitEbhSuiteVector (by decide : 0 < 2) "f7_k2_rem44_state0" "rcebh_minorant_lp_duality" "ebh_suite" rem44Alpha (mkFinVec [RatQ.ofInt 4, ecTwo])
]

/-! ### 8. Family 8: `rem44_and_interval_gate` (8 Rem. 4.4 random-`T` + 8 Outward Interval Gate) -/

private def emitRem44Vector (vid : String) (alpha p0 : RatQ) (e00 e01 e10 e11 : RatQ) : String :=
  let p1 := reduceRat (RatQ.sub RatQ.one p0)
  let s0 : Fin 2 → RatQ := mkFinVec [e00, e01]
  let s1 : Fin 2 → RatQ := mkFinVec [e10, e11]
  let fdpRu0 := reduceRat (boostCharge (ruebhPk (by decide : 0 < 2) alpha s0) ⟨1, by decide⟩)
  let fdpRu1 := reduceRat (RatQ.add (boostCharge (ruebhPk (by decide : 0 < 2) alpha s1) ⟨0, by decide⟩)
                                    (boostCharge (ruebhPk (by decide : 0 < 2) alpha s1) ⟨1, by decide⟩))
  let fdrRu := reduceRat (RatQ.add (RatQ.mul p0 fdpRu0) (RatQ.mul p1 fdpRu1))
  let fdpRc0 := reduceRat (rcebhCharge alpha s0 ⟨1, by decide⟩)
  let fdpRc1 := reduceRat (RatQ.add (rcebhCharge alpha s1 ⟨0, by decide⟩)
                                    (rcebhCharge alpha s1 ⟨1, by decide⟩))
  let fdrRc := reduceRat (RatQ.add (RatQ.mul p0 fdpRc0) (RatQ.mul p1 fdpRc1))
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "rem44_and_interval_gate"),
    jField "kind" (jStr "rem44_random_T"),
    jField "alpha" (jRat alpha),
    jField "p_state0" (jRat p0),
    jField "e_state0" (jRatVec s0),
    jField "e_state1" (jRatVec s1),
    jField "fdr_ruebh" (jRat fdrRu),
    jField "fdr_rcebh" (jRat fdrRc),
    jField "ruebh_valid" (jBool (RatQ.bleRat fdrRu alpha)),
    jField "rcebh_valid" (jBool (RatQ.bleRat fdrRc alpha))
  ]

private def emitIvGateVector (vid : String) (lLo lHi rLo rHi : RatQ) : String :=
  let ivL : RatInterval := mkSafeIv lLo lHi
  let ivR : RatInterval := mkSafeIv rLo rHi
  let v := outwardLeGate ivL ivR
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "rem44_and_interval_gate"),
    jField "kind" (jStr "outward_interval_gate"),
    jField "lhs_lo" (jRat lLo),
    jField "lhs_hi" (jRat lHi),
    jField "rhs_lo" (jRat rLo),
    jField "rhs_hi" (jRat rHi),
    jField "verdict" (jStr (ivVerdictStr v))
  ]

private def buildFamily8 : List String := [
  emitRem44Vector "f8_rem44_0_canonical" (mkQ 1 4) ecHalf (RatQ.ofInt 4) ecTwo ecTwo RatQ.zero,
  emitRem44Vector "f8_rem44_1_alpha15" (mkQ 1 5) ecHalf (RatQ.ofInt 4) ecTwo ecTwo RatQ.zero,
  emitRem44Vector "f8_rem44_2_alpha110" (mkQ 1 10) ecHalf (RatQ.ofInt 4) ecTwo ecTwo RatQ.zero,
  emitRem44Vector "f8_rem44_3_skew_p" (mkQ 1 4) (mkQ 1 3) (RatQ.ofInt 6) (RatQ.ofInt 3) (mkQ 3 2) RatQ.zero,
  emitRem44Vector "f8_rem44_4_high_e" (mkQ 1 8) ecHalf (RatQ.ofInt 8) ecTwo ecTwo RatQ.zero,
  emitRem44Vector "f8_rem44_5_safe_both" (mkQ 1 4) ecHalf ecTwo ecTwo ecTwo RatQ.zero,
  emitRem44Vector "f8_rem44_6_extreme" (mkQ 1 10) (mkQ 1 4) (RatQ.ofInt 8) (RatQ.ofInt 4) (mkQ 4 3) RatQ.zero,
  emitRem44Vector "f8_rem44_7_balanced" (mkQ 1 6) (mkQ 2 5) (RatQ.ofInt 5) (mkQ 5 2) (mkQ 5 3) RatQ.zero,
  emitIvGateVector "f8_gate_0_valid_strict" (mkQ 9 100) (mkQ 99 1000) (mkQ 1 10) (mkQ 101 1000),
  emitIvGateVector "f8_gate_1_valid_tie" (mkQ 1 10) (mkQ 1 10) (mkQ 1 10) (mkQ 1 10),
  emitIvGateVector "f8_gate_2_invalid_strict" (mkQ 101 1000) (mkQ 102 1000) (mkQ 99 1000) (mkQ 1 10),
  emitIvGateVector "f8_gate_3_unresolved_overlap" (mkQ 999 10000) (mkQ 1001 10000) (mkQ 1 10) (mkQ 1 10),
  emitIvGateVector "f8_gate_4_unresolved_tiny_ulp" (mkQ 999999999 1000000000) (mkQ 1000000001 1000000000) RatQ.one RatQ.one,
  emitIvGateVector "f8_gate_5_valid_zero" RatQ.zero RatQ.zero RatQ.zero (mkQ 1 1000000),
  emitIvGateVector "f8_gate_6_invalid_tiny" (mkQ 1000000001 1000000000) (mkQ 1000000002 1000000000) RatQ.one RatQ.one,
  emitIvGateVector "f8_gate_7_unresolved_nested" (mkQ 1 4) (mkQ 3 4) (mkQ 1 2) (mkQ 1 2)
]

private def renderGoldenVectorsJson : String :=
  let allVecs : List String :=
    buildFamily1 ++ buildFamily2 ++ buildFamily3 ++ buildFamily4 ++
    buildFamily5 ++ buildFamily6 ++ buildFamily7 ++ buildFamily8
  let lines := allVecs.map fun v => "    " ++ v
  let vecsBlock := "[\n" ++ String.intercalate ",\n" lines ++ "\n  ]"
  "{\n" ++
  "  \"schema_version\": \"eclosurecert.golden_vectors.v1\",\n" ++
  "  \"paper_arxiv\": \"2610.35821\",\n" ++
  "  \"total_vectors\": " ++ toString allVecs.length ++ ",\n" ++
  "  \"families\": 8,\n" ++
  "  \"vectors_per_family\": 16,\n" ++
  "  \"vectors\": " ++ vecsBlock ++ "\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := renderGoldenVectorsJson
  if args.contains "--stdout" then
    IO.print payload
  else
    let outPath : System.FilePath := "../artifacts/golden_vectors.json"
    IO.FS.writeFile outPath payload
    IO.println s!"Wrote {outPath} ({payload.length} chars)"
