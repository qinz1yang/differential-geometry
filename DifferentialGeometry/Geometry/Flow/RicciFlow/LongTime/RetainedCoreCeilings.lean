module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WitnessCeilingComponents
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrehorizonCapWindowAbsence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

@[expose] public section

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

def combinedTimeCeiling (ε : ℝ) : ℝ≥0 := max (canonicalWitnessTimeCeiling.{u} ε) (jointDriverResidualUniformTimeBound.{u} ε)

def combinedSpatialCeiling (ε : ℝ) : ℝ := max (canonicalWitnessSpatialCeiling.{u} ε) (jointDriverResidualUniformCoefficientBound.{u} ε)

theorem one_le_combinedSpatialCeiling (ε : ℝ) : 1 ≤ combinedSpatialCeiling.{u} ε :=
  (one_le_cs.{u} ε).trans (le_max_left _ _)

theorem canonicalWitnessSpatialCeiling_le_combinedSpatialCeiling (ε : ℝ) : canonicalWitnessSpatialCeiling.{u} ε ≤ combinedSpatialCeiling.{u} ε := le_max_left _ _

theorem canonicalWitnessTimeCeiling_le_combinedTimeCeiling (ε : ℝ) : canonicalWitnessTimeCeiling.{u} ε ≤ combinedTimeCeiling.{u} ε := le_max_left _ _

theorem retainedWitnessSpatialCeiling_le_combinedSpatialCeiling (ε : ℝ) : jointDriverResidualUniformCoefficientBound.{u} ε ≤ combinedSpatialCeiling.{u} ε :=
  le_max_right _ _

theorem retainedWitnessTimeCeiling_le_combinedTimeCeiling (ε : ℝ) : jointDriverResidualUniformTimeBound.{u} ε ≤ combinedTimeCeiling.{u} ε :=
  le_max_right _ _

def p6Coarse (η : ℝ) : ℝ :=
  max (p6CoarseC.{u} η) (max (combinedSpatialCeiling.{u} η) ((combinedTimeCeiling.{u} η : ℝ≥0) : ℝ))

def p6Bad (Γ : ClosedBirthConstants) : ℝ :=
  max (p6BadC.{u} Γ) (p6Coarse.{u} (p6FineEta Γ.epsilon))

def retainedFirstParameter (Γ : ClosedBirthConstants) : ℝ :=
  max (firstStandardAdditionalCeiling.{u} Γ)
    (max (2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)))
      (combinedSpatialCeiling.{u} Γ.epsilon))

def retainedSecondParameter (Γ : ClosedBirthConstants) : ℝ :=
  max (secondStandardAdditionalCeiling.{u} Γ)
    (max (1200000 * p6Bad.{u} Γ) (combinedSpatialCeiling.{u} Γ.epsilon))

def retainedTimeCeiling (Γ : ClosedBirthConstants) : ℝ≥0 :=
  max (p6Ctime.{u} Γ)
    (max (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ).toNNReal (combinedTimeCeiling.{u} Γ.epsilon))

theorem standardFirstParameter_le_retainedFirstParameter (Γ : ClosedBirthConstants) :
    firstStandardAdditionalCeiling.{u} Γ ≤ retainedFirstParameter.{u} Γ := le_max_left _ _

theorem standardSecondParameter_le_retainedSecondParameter (Γ : ClosedBirthConstants) :
    secondStandardAdditionalCeiling.{u} Γ ≤ retainedSecondParameter.{u} Γ := le_max_left _ _

theorem firstCeiling_standard_le_retainedFirstCeiling (Γ : ClosedBirthConstants) :
    firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  max_le_max le_rfl (standardFirstParameter_le_retainedFirstParameter Γ)

theorem secondCeiling_standard_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  max_le_max le_rfl (standardSecondParameter_le_retainedSecondParameter Γ)

theorem standardTimeCeiling_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    p6Ctime.{u} Γ ≤ retainedTimeCeiling.{u} Γ := le_max_left _ _

theorem birthTime_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ retainedTimeCeiling.{u} Γ :=
  (Ctime_le_p6Ctime.{u} Γ).trans (standardTimeCeiling_le_retainedTimeCeiling Γ)

theorem firstCeiling_le_retainedFirstCeiling (Γ : ClosedBirthConstants) :
    surgeryFirstCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ := le_max_left _ _

theorem secondCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    surgerySecondCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ := le_max_left _ _

theorem le_retainedFirstCeiling_of_le_standard {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) :
    x ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ := h.trans (firstCeiling_standard_le_retainedFirstCeiling Γ)

theorem le_retainedSecondCeiling_of_le_standard {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) :
    x ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ := h.trans (secondCeiling_standard_le_retainedSecondCeiling Γ)

theorem le_retainedTimeCeiling_of_le_standard {Γ : ClosedBirthConstants} {x : ℝ≥0}
    (h : x ≤ p6Ctime.{u} Γ) : x ≤ retainedTimeCeiling.{u} Γ :=
  h.trans (standardTimeCeiling_le_retainedTimeCeiling Γ)

theorem combinedSpatialCeiling_le_firstCeiling (Γ : ClosedBirthConstants) :
    combinedSpatialCeiling.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ retainedFirstParameter.{u} Γ).trans
    (X_le retainedFirstParameter.{u} Γ)

theorem combinedSpatialCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    combinedSpatialCeiling.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ retainedSecondParameter.{u} Γ).trans
    (additional_term_le_second_closed_term_ceiling retainedSecondParameter.{u} Γ)

theorem combinedTimeCeiling_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    combinedTimeCeiling.{u} Γ.epsilon ≤ retainedTimeCeiling.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem p6CoarseC_le_p6Coarse (η : ℝ) :
    p6CoarseC.{u} η ≤ p6Coarse.{u} η := le_max_left _ _

theorem combinedSpatialCeiling_le_coarseCeiling (η : ℝ) :
    combinedSpatialCeiling.{u} η ≤ p6Coarse.{u} η :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem combinedTimeCeiling_le_coarseCeiling (η : ℝ) :
    ((combinedTimeCeiling.{u} η : ℝ≥0) : ℝ) ≤ p6Coarse.{u} η :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_p6Coarse (η : ℝ) : 1 ≤ p6Coarse.{u} η :=
  (one_le_p6CoarseC.{u} η).trans (p6CoarseC_le_p6Coarse η)

theorem combinedTimeCeiling_le_toNNReal_coarseCeiling (η : ℝ) :
    combinedTimeCeiling.{u} η ≤ (p6Coarse.{u} η).toNNReal := by
  have h := Real.toNNReal_le_toNNReal (combinedTimeCeiling_le_coarseCeiling.{u} η)
  rwa [Real.toNNReal_coe] at h

theorem p6BadC_le_p6Bad (Γ : ClosedBirthConstants) :
    p6BadC.{u} Γ ≤ p6Bad.{u} Γ := le_max_left _ _

theorem coarseCeiling_fineEta_le_badConstant (Γ : ClosedBirthConstants) :
    p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ := le_max_right _ _

theorem coarseFine_le_p6Bad (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ :=
  (p6CoarseC_le_p6Coarse _).trans (coarseCeiling_fineEta_le_badConstant Γ)

theorem one_le_p6Bad (Γ : ClosedBirthConstants) : 1 ≤ p6Bad.{u} Γ :=
  (one_le_p6BadC.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem firstCeiling_le_badConstant (Γ : ClosedBirthConstants) :
    surgeryFirstCeiling.{u} Γ ≤ p6Bad.{u} Γ :=
  (firstCeiling_le_badPointConstant.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem secondCeiling_le_badConstant (Γ : ClosedBirthConstants) :
    surgerySecondCeiling.{u} Γ ≤ p6Bad.{u} Γ :=
  (secondCeiling_le_badPointConstant.{u} Γ).trans (p6BadC_le_p6Bad Γ)

theorem two_mul_badConstant_le_retainedFirstParameter (Γ : ClosedBirthConstants) :
    2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤ retainedFirstParameter.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul_1200000_badConstant_le_retainedSecondParameter (Γ : ClosedBirthConstants) :
    1200000 * p6Bad.{u} Γ ≤ retainedSecondParameter.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem badConstant_le_firstCeiling (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ := by
  have h := (two_mul_badConstant_le_retainedFirstParameter.{u} Γ).trans (X_le retainedFirstParameter.{u} Γ)
  have hs := Real.sqrt_nonneg (p6Bad.{u} Γ)
  have hm : p6Bad.{u} Γ ≤ max (p6Bad.{u} Γ) 9 := le_max_left _ _
  have h9 : (9 : ℝ) ≤ max (p6Bad.{u} Γ) 9 := le_max_right _ _
  linarith

theorem badConstant_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ := by
  have h := (mul_1200000_badConstant_le_retainedSecondParameter.{u} Γ).trans (additional_term_le_second_closed_term_ceiling retainedSecondParameter.{u} Γ)
  have h1 := one_le_p6Bad.{u} Γ
  linarith

theorem toNNReal_le_retainedTimeCeiling (Γ : ClosedBirthConstants) {x : ℝ}
    (hx : x ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) : x.toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  (Real.toNNReal_le_toNNReal hx).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem badConstant_toNNReal_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    (p6Bad.{u} Γ).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  toNNReal_le_retainedTimeCeiling Γ (badConstant_le_firstCeiling Γ)

theorem coarseConstant_toNNReal_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  le_retainedTimeCeiling_of_le_standard (coarseTime_le_p6Ctime.{u} Γ)

theorem coarse_le (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (coarseCanonicalConstant_le_firstClosedTermCeiling_at_standard.{u} Γ)

theorem coarse_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (coarseCanonicalConstant_le_secondClosedTermCeiling_at_standard.{u} Γ)

theorem birthTime_and_coarseConstant_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ retainedTimeCeiling.{u} Γ ∧
      (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  ⟨birthTime_le_retainedTimeCeiling Γ, coarseConstant_toNNReal_le_retainedTimeCeiling Γ⟩

theorem coarseCeiling_fineEta_toNNReal_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  toNNReal_le_retainedTimeCeiling Γ
    ((coarseCeiling_fineEta_le_badConstant Γ).trans (badConstant_le_firstCeiling Γ))

theorem coarseConstant_fineEta_toNNReal_le_retainedTimeCeiling (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  toNNReal_le_retainedTimeCeiling Γ
    ((coarseFine_le_p6Bad Γ).trans (badConstant_le_firstCeiling Γ))

theorem retainedTwoLevelDomination (Γ : ClosedBirthConstants) :
    p6Bad.{u} Γ ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      p6Bad.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧
      (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ retainedTimeCeiling.{u} Γ :=
  ⟨badConstant_le_firstCeiling Γ, badConstant_le_retainedSecondCeiling Γ, coarseCeiling_fineEta_toNNReal_le_retainedTimeCeiling Γ⟩

theorem retainedTwoLevelDomination_of_le (Γ : ClosedBirthConstants) {Ctime Ctime₁ : ℝ≥0}
    (hCt : retainedTimeCeiling.{u} Γ ≤ Ctime) (hCt₁ : Ctime₁ ≤ (p6Bad.{u} Γ).toNNReal) :
    p6Bad.{u} Γ ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      p6Bad.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧ Ctime₁ ≤ Ctime :=
  ⟨badConstant_le_firstCeiling Γ, badConstant_le_retainedSecondCeiling Γ,
    hCt₁.trans ((badConstant_toNNReal_le_retainedTimeCeiling Γ).trans hCt)⟩

theorem badConstant_bounds_first_and_secondCeilings (Γ : ClosedBirthConstants) :
    2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤
        firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      1200000 * p6Bad.{u} Γ ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  ⟨(two_mul_badConstant_le_retainedFirstParameter.{u} Γ).trans (X_le retainedFirstParameter.{u} Γ),
    (mul_1200000_badConstant_le_retainedSecondParameter.{u} Γ).trans (additional_term_le_second_closed_term_ceiling retainedSecondParameter.{u} Γ)⟩

def retainedTransitionMargin (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6Bad.{u} Γ * Real.sqrt (p6Bad.{u} Γ)))

theorem retainedTransitionMargin_pos (Γ : ClosedBirthConstants) : 0 < retainedTransitionMargin.{u} Γ := by
  have h1 := one_le_p6Bad.{u} Γ
  have hs : 0 < Real.sqrt (p6Bad.{u} Γ) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < 10 * p6Bad.{u} Γ * Real.sqrt (p6Bad.{u} Γ) := by positivity
  exact lt_min (by norm_num) (by positivity)

theorem hrestP_bad_numerics (Γ : ClosedBirthConstants) {C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h1 : firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ≤ C1)
    (h2 : secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ≤ C2)
    (ht : retainedTimeCeiling.{u} Γ ≤ Ctime) :
    p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ ∧
      2 * (max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ)) ≤ C1 ∧
      1200000 * p6Bad.{u} Γ ≤ C2 ∧
      (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ Ctime :=
  ⟨coarseCeiling_fineEta_le_badConstant Γ, (badConstant_bounds_first_and_secondCeilings.{u} Γ).1.trans h1,
    (badConstant_bounds_first_and_secondCeilings.{u} Γ).2.trans h2, (coarseCeiling_fineEta_toNNReal_le_retainedTimeCeiling.{u} Γ).trans ht⟩

theorem capCollar_le (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (cap_collar_constant_le_first_ceiling.{u} Γ)

theorem capCollarCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (capCollarCeiling_le_secondCeiling.{u} Γ)

theorem capCs_le (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  le_retainedFirstCeiling_of_le_standard (capWitnessConstant_le_firstClosedTermCeiling_at_standard.{u} Γ)

theorem capScalarCeiling_le_retainedSecondCeiling (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ :=
  le_retainedSecondCeiling_of_le_standard (capWitnessConstant_le_secondClosedTermCeiling_at_standard.{u} Γ)

theorem capWitness_at_retainedFirstCeiling (Γ : ClosedBirthConstants) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 0 < εcap ∧
    ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : Topology.MetricCutCapEvent P Q a s}
      {fixed : StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m → ∀ x : Topology.Manifold.ThreeBall,
      ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
          (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
          (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart Γ.epsilon := by
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hW⟩ :=
    p6CapCs_spec.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
  exact ⟨Rcap, mcap, εcap, hεcap, fun S hS h1 h2 h3 x =>
    hW S hS h1 h2 h3 _ _ (capCs_le Γ) (capScalarCeiling_le_retainedSecondCeiling Γ) x⟩

theorem birthTime_le_retainedTimeCeiling_of_fine {Γf Γ : ClosedBirthConstants}
    (hfine : FineOf.{u} Γf Γ) : Γf.Ctime ≤ retainedTimeCeiling.{u} Γ :=
  hfine.2.2.2.trans (birthTime_le_retainedTimeCeiling Γ)

end DifferentialGeometry.RicciFlow.LongTime
