import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WitnessCeilingComponents
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrehorizonCapWindowAbsence
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def canonicalWitnessTimeCeiling (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2)
  else 1

def canonicalWitnessSpatialCeiling (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose
      (Classical.choose_spec (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2))
  else 1

theorem one_le_cs (ε : ℝ) : 1 ≤ canonicalWitnessSpatialCeiling.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold canonicalWitnessSpatialCeiling
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2))).2.1
  · unfold canonicalWitnessSpatialCeiling
    rw [dite_eq_right h]

def ctHN (ε : ℝ) : ℝ≥0 := max (canonicalWitnessTimeCeiling.{u} ε) (ctHNR.{u} ε)

def csHN (ε : ℝ) : ℝ := max (canonicalWitnessSpatialCeiling.{u} ε) (csHNR.{u} ε)

theorem one_le_csHN (ε : ℝ) : 1 ≤ csHN.{u} ε :=
  (one_le_cs.{u} ε).trans (le_max_left _ _)

theorem csHN0_le_csHN (ε : ℝ) : canonicalWitnessSpatialCeiling.{u} ε ≤ csHN.{u} ε := le_max_left _ _

theorem ctHN0_le_ctHN (ε : ℝ) : canonicalWitnessTimeCeiling.{u} ε ≤ ctHN.{u} ε := le_max_left _ _

theorem csHNR_le_csHN (ε : ℝ) : csHNR.{u} ε ≤ csHN.{u} ε :=
  le_max_right _ _

theorem ctHNR_le_ctHN (ε : ℝ) : ctHNR.{u} ε ≤ ctHN.{u} ε :=
  le_max_right _ _

def p6Coarse (η : ℝ) : ℝ :=
  max (p6CoarseC.{u} η) (max (csHN.{u} η) ((ctHN.{u} η : ℝ≥0) : ℝ))

def p6Bad (Γ : ClosedBirthConstants) : ℝ :=
  max (p6BadC.{u} Γ) (p6Coarse.{u} (p6FineEta Γ.epsilon))

def p6X1HN (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X1std.{u} Γ)
    (max (2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)))
      (csHN.{u} Γ.epsilon))

def p6X2HN (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X2std.{u} Γ)
    (max (1200000 * p6Bad.{u} Γ) (csHN.{u} Γ.epsilon))

def p6CtimeHN (Γ : ClosedBirthConstants) : ℝ≥0 :=
  max (p6Ctime.{u} Γ)
    (max (C1P6.{u} p6X1HN.{u} Γ).toNNReal (ctHN.{u} Γ.epsilon))

theorem p6X1std_le_p6X1HN (Γ : ClosedBirthConstants) :
    p6X1std.{u} Γ ≤ p6X1HN.{u} Γ := le_max_left _ _

theorem p6X2std_le_p6X2HN (Γ : ClosedBirthConstants) :
    p6X2std.{u} Γ ≤ p6X2HN.{u} Γ := le_max_left _ _

theorem C1P6std_le (Γ : ClosedBirthConstants) :
    C1P6.{u} p6X1std.{u} Γ ≤ C1P6.{u} p6X1HN.{u} Γ :=
  max_le_max le_rfl (p6X1std_le_p6X1HN Γ)

theorem C2P6std_le (Γ : ClosedBirthConstants) :
    C2P6.{u} p6X2std.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ :=
  max_le_max le_rfl (p6X2std_le_p6X2HN Γ)

theorem p6Ctime_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    p6Ctime.{u} Γ ≤ p6CtimeHN.{u} Γ := le_max_left _ _

theorem Ctime_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ p6CtimeHN.{u} Γ :=
  (Ctime_le_p6Ctime.{u} Γ).trans (p6Ctime_le_p6CtimeHN Γ)

theorem C1ceil_le (Γ : ClosedBirthConstants) :
    C1ceil.{u} Γ ≤ C1P6.{u} p6X1HN.{u} Γ := le_max_left _ _

theorem C2ceil_le (Γ : ClosedBirthConstants) :
    C2ceil.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ := le_max_left _ _

theorem le_retainedFirstCeiling_of_le_standard {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ C1P6.{u} p6X1std.{u} Γ) :
    x ≤ C1P6.{u} p6X1HN.{u} Γ := h.trans (C1P6std_le Γ)

theorem le_retainedSecondCeiling_of_le_standard {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ C2P6.{u} p6X2std.{u} Γ) :
    x ≤ C2P6.{u} p6X2HN.{u} Γ := h.trans (C2P6std_le Γ)

theorem le_p6CtimeHN_of_std {Γ : ClosedBirthConstants} {x : ℝ≥0}
    (h : x ≤ p6Ctime.{u} Γ) : x ≤ p6CtimeHN.{u} Γ :=
  h.trans (p6Ctime_le_p6CtimeHN Γ)

theorem csHN_le (Γ : ClosedBirthConstants) :
    csHN.{u} Γ.epsilon ≤ C1P6.{u} p6X1HN.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ p6X1HN.{u} Γ).trans
    (X_le p6X1HN.{u} Γ)

theorem combinedSpatialCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    csHN.{u} Γ.epsilon ≤ C2P6.{u} p6X2HN.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ p6X2HN.{u} Γ).trans
    (additional_term_le_second_closed_term_ceiling p6X2HN.{u} Γ)

theorem ctHN_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    ctHN.{u} Γ.epsilon ≤ p6CtimeHN.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem p6CoarseC_le_p6Coarse (η : ℝ) :
    p6CoarseC.{u} η ≤ p6Coarse.{u} η := le_max_left _ _

theorem csHN_le_p6Coarse (η : ℝ) :
    csHN.{u} η ≤ p6Coarse.{u} η :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem ctHN_le_p6Coarse (η : ℝ) :
    ((ctHN.{u} η : ℝ≥0) : ℝ) ≤ p6Coarse.{u} η :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_p6Coarse (η : ℝ) : 1 ≤ p6Coarse.{u} η :=
  (one_le_p6CoarseC.{u} η).trans (p6CoarseC_le_p6Coarse η)

theorem ctHN_le_toNNReal_p6Coarse (η : ℝ) :
    ctHN.{u} η ≤ (p6Coarse.{u} η).toNNReal := by
  have h := Real.toNNReal_le_toNNReal (ctHN_le_p6Coarse.{u} η)
  rwa [Real.toNNReal_coe] at h

theorem p6BadC_le_p6Bad (Γ : ClosedBirthConstants) :
    p6BadC.{u} Γ ≤ p6Bad.{u} Γ := le_max_left _ _

theorem coarseHNFine_le_p6Bad (Γ : ClosedBirthConstants) :
    p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ := le_max_right _ _

theorem coarseFine_le_p6Bad (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ :=
  (p6CoarseC_le_p6Coarse _).trans (coarseHNFine_le_p6Bad Γ)

theorem one_le_p6Bad (Γ : ClosedBirthConstants) : 1 ≤ p6Bad.{u} Γ :=
  (one_le_p6BadC.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem C1ceil_le_p6Bad (Γ : ClosedBirthConstants) :
    C1ceil.{u} Γ ≤ p6Bad.{u} Γ :=
  (C1ceil_le_p6BadC.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem C2ceil_le_p6Bad (Γ : ClosedBirthConstants) :
    C2ceil.{u} Γ ≤ p6Bad.{u} Γ :=
  (C2ceil_le_p6BadC.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem two_mul_badHN_le_p6X1HN (Γ : ClosedBirthConstants) :
    2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤ p6X1HN.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul1200k_badHN_le_p6X2HN (Γ : ClosedBirthConstants) :
    1200000 * p6Bad.{u} Γ ≤ p6X2HN.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem p6BadCH2_le (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ C1P6.{u} p6X1HN.{u} Γ := by
  have h := (two_mul_badHN_le_p6X1HN.{u} Γ).trans (X_le p6X1HN.{u} Γ)
  have hs := Real.sqrt_nonneg (p6Bad.{u} Γ)
  have hm : p6Bad.{u} Γ ≤ max (p6Bad.{u} Γ) 9 := le_max_left _ _
  have h9 : (9 : ℝ) ≤ max (p6Bad.{u} Γ) 9 := le_max_right _ _
  linarith

theorem badConstant_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ := by
  have h := (mul1200k_badHN_le_p6X2HN.{u} Γ).trans (additional_term_le_second_closed_term_ceiling p6X2HN.{u} Γ)
  have h1 := one_le_p6Bad.{u} Γ
  linarith

theorem toNNReal_le_p6CtimeHN (Γ : ClosedBirthConstants) {x : ℝ}
    (hx : x ≤ C1P6.{u} p6X1HN.{u} Γ) : x.toNNReal ≤ p6CtimeHN.{u} Γ :=
  (Real.toNNReal_le_toNNReal hx).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem badTimeHN_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    (p6Bad.{u} Γ).toNNReal ≤ p6CtimeHN.{u} Γ :=
  toNNReal_le_p6CtimeHN Γ (p6BadCH2_le Γ)

theorem coarseTime_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ p6CtimeHN.{u} Γ :=
  le_p6CtimeHN_of_std (coarseTime_le_p6Ctime.{u} Γ)

theorem coarse_le (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ C1P6.{u} p6X1HN.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (coarseCanonicalConstant_le_firstClosedTermCeiling_at_standard.{u} Γ)

theorem coarse_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ C2P6.{u} p6X2HN.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (coarseCanonicalConstant_le_secondClosedTermCeiling_at_standard.{u} Γ)

theorem p6CtimeHN_bounds (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ p6CtimeHN.{u} Γ ∧
      (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ p6CtimeHN.{u} Γ :=
  ⟨Ctime_le_p6CtimeHN Γ, coarseTime_le_p6CtimeHN Γ⟩

theorem coarseHNFineTime_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ p6CtimeHN.{u} Γ :=
  toNNReal_le_p6CtimeHN Γ
    ((coarseHNFine_le_p6Bad Γ).trans (p6BadCH2_le Γ))

theorem coarseFineTime_le_p6CtimeHN (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ p6CtimeHN.{u} Γ :=
  toNNReal_le_p6CtimeHN Γ
    ((coarseFine_le_p6Bad Γ).trans (p6BadCH2_le Γ))

theorem retainedTwoLevelDomination (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ C1P6.{u} p6X1HN.{u} Γ ∧
      p6Bad.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ ∧
      (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ p6CtimeHN.{u} Γ :=
  ⟨p6BadCH2_le Γ, badConstant_le_retainedSecondCeiling Γ, coarseHNFineTime_le_p6CtimeHN Γ⟩

theorem retainedTwoLevelDomination_of_le (Γ : ClosedBirthConstants) {Ctime Ctime₁ : ℝ≥0}
    (hCt : p6CtimeHN.{u} Γ ≤ Ctime) (hCt₁ : Ctime₁ ≤ (p6Bad.{u} Γ).toNNReal) :
    p6Bad.{u} Γ ≤ C1P6.{u} p6X1HN.{u} Γ ∧
      p6Bad.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ ∧ Ctime₁ ≤ Ctime :=
  ⟨p6BadCH2_le Γ, badConstant_le_retainedSecondCeiling Γ,
    hCt₁.trans ((badTimeHN_le_p6CtimeHN Γ).trans hCt)⟩

theorem hdomL_badHN (Γ : ClosedBirthConstants) :
    2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤
        C1P6.{u} p6X1HN.{u} Γ ∧
      1200000 * p6Bad.{u} Γ ≤ C2P6.{u} p6X2HN.{u} Γ :=
  ⟨(two_mul_badHN_le_p6X1HN.{u} Γ).trans (X_le p6X1HN.{u} Γ),
    (mul1200k_badHN_le_p6X2HN.{u} Γ).trans (additional_term_le_second_closed_term_ceiling p6X2HN.{u} Γ)⟩

def htransMBadHN (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6Bad.{u} Γ * Real.sqrt (p6Bad.{u} Γ)))

theorem htransMBadHN_pos (Γ : ClosedBirthConstants) : 0 < htransMBadHN.{u} Γ := by
  have h1 := one_le_p6Bad.{u} Γ
  have hs : 0 < Real.sqrt (p6Bad.{u} Γ) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < 10 * p6Bad.{u} Γ * Real.sqrt (p6Bad.{u} Γ) := by positivity
  exact lt_min (by norm_num) (by positivity)

theorem hrestP_bad_numerics (Γ : ClosedBirthConstants) {C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h1 : C1P6.{u} p6X1HN.{u} Γ ≤ C1)
    (h2 : C2P6.{u} p6X2HN.{u} Γ ≤ C2)
    (ht : p6CtimeHN.{u} Γ ≤ Ctime) :
    p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ ∧
      2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤ C1 ∧
      1200000 * p6Bad.{u} Γ ≤ C2 ∧
      (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ Ctime :=
  ⟨coarseHNFine_le_p6Bad Γ, (hdomL_badHN.{u} Γ).1.trans h1,
    (hdomL_badHN.{u} Γ).2.trans h2, (coarseHNFineTime_le_p6CtimeHN.{u} Γ).trans ht⟩

theorem capCollar_le (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ C1P6.{u} p6X1HN.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (cap_collar_constant_le_first_ceiling.{u} Γ)

theorem capCollarCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ C2P6.{u} p6X2HN.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (capCollarCeiling_le_secondCeiling.{u} Γ)

theorem capCs_le (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ C1P6.{u} p6X1HN.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (capWitnessConstant_le_firstClosedTermCeiling_at_standard.{u} Γ)

theorem capScalarCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ C2P6.{u} p6X2HN.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (capWitnessConstant_le_secondClosedTermCeiling_at_standard.{u} Γ)

theorem capWitness_at_retainedFirstCeiling (Γ : ClosedBirthConstants) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 0 < εcap ∧
    ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : Topology.MetricCutCapEvent P Q a s}
      {fixed : StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m → ∀ x : ThreeBall,
      ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
          (C1P6.{u} p6X1HN.{u} Γ) (C2P6.{u} p6X2HN.{u} Γ)
          (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart Γ.epsilon := by
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hW⟩ :=
    p6CapCs_spec.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
  exact ⟨Rcap, mcap, εcap, hεcap, fun S hS h1 h2 h3 x =>
    hW S hS h1 h2 h3 _ _ (capCs_le Γ) (capScalarCeiling_le_retainedSecondCeiling Γ) x⟩

theorem ctime_le_p6CtimeHN_of_fine {Γf Γ : ClosedBirthConstants}
    (hfine : FineOf.{u} Γf Γ) : Γf.Ctime ≤ p6CtimeHN.{u} Γ :=
  hfine.2.2.2.trans (Ctime_le_p6CtimeHN Γ)

end DifferentialGeometry.RicciFlow.LongTime
