module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DecoupledAncientWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapCollarWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def p6CoarseC (η : ℝ) : ℝ :=
  if h : 0 < η ∧ η < 1 / 11 then
    Classical.choose
      ((Classical.choose_spec EventData.ObservedHistory.ancientWitness_decoupled.{u}).2 η h.1 h.2)
  else 1

theorem p6CoarseC_eq {η : ℝ} (h : 0 < η ∧ η < 1 / 11) :
    p6CoarseC.{u} η = Classical.choose
      ((Classical.choose_spec EventData.ObservedHistory.ancientWitness_decoupled.{u}).2 η h.1 h.2) := by
  unfold p6CoarseC
  rw [dite_eq_left h]

theorem one_le_p6CoarseC (η : ℝ) : 1 ≤ p6CoarseC.{u} η := by
  by_cases h : 0 < η ∧ η < 1 / 11
  · rw [p6CoarseC_eq h]
    exact (Classical.choose_spec
      ((Classical.choose_spec EventData.ObservedHistory.ancientWitness_decoupled.{u}).2 η h.1 h.2)).1
  · unfold p6CoarseC
    rw [dite_eq_right h]

def p6CapCs (η : ℝ) : ℝ :=
  if h : 0 < η ∧ η < 1 / 11 then
    Classical.choose
      (EventData.MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose.{u} h.1 h.2)
  else 1

theorem p6CapCs_spec {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ p6CapCs.{u} ε ∧ 0 < εcap ∧
    ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
      {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m →
      ∀ C1 C2 : ℝ, p6CapCs.{u} ε ≤ C1 → p6CapCs.{u} ε ≤ C2 → ∀ x : Topology.Manifold.ThreeBall,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ε C1 C2 (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart ε := by
  unfold p6CapCs
  rw [dite_eq_left ⟨hε, hε'⟩]
  exact Classical.choose_spec
    (EventData.MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose.{u} hε hε')

def p6FineEta (η : ℝ) : ℝ :=
  min (η / 2) (min (Geometry.Neck.neckModelTolerance (η / 2) / 13000)
    (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈η⁻¹⌉₊))

theorem p6FineEta_pos {η : ℝ} (hη : 0 < η) : 0 < p6FineEta η :=
  lt_min (by linarith) (lt_min (div_pos (Geometry.Neck.neckModelTolerance_pos (by linarith)) (by norm_num))
    (Geometry.Metric.backgroundJetSmallness_pos _ _))

theorem p6FineEta_le (η : ℝ) : p6FineEta η ≤ η / 2 :=
  min_le_left _ _

def p6FineC (η : ℝ) : ℝ :=
  max (p6CoarseC.{u} (p6FineEta η))
    (max (p6CapCs.{u} (p6FineEta η)) (capCollarCs.{u} η))

def p6BadC (Γ : ClosedBirthConstants) : ℝ :=
  max (p6FineC.{u} Γ.epsilon) (max (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ) (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ))

def firstClosedTermCeiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) : ℝ :=
  max (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ) (X Γ)

def secondClosedTermCeiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) : ℝ :=
  max (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ) (X Γ)

def firstStandardAdditionalCeiling (Γ : ClosedBirthConstants) : ℝ :=
  max (p6CoarseC.{u} Γ.epsilon)
    (max (2 * (max (p6BadC.{u} Γ) 9 +
        Real.sqrt (p6BadC.{u} Γ)))
      (p6CapCs.{u} Γ.epsilon))

def secondStandardAdditionalCeiling (Γ : ClosedBirthConstants) : ℝ :=
  max (p6CoarseC.{u} Γ.epsilon)
    (max (1200000 * p6BadC.{u} Γ)
      (p6CapCs.{u} Γ.epsilon))

theorem two_mul_max_jointCeiling_add_sqrt_le_firstStandardAdditionalCeiling (Γ : ClosedBirthConstants) :
    2 * (max (p6BadC.{u} Γ) 9 + Real.sqrt (p6BadC.{u} Γ)) ≤ firstStandardAdditionalCeiling.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem jointCeiling_mul_le_secondStandardAdditionalCeiling (Γ : ClosedBirthConstants) :
    1200000 * p6BadC.{u} Γ ≤ secondStandardAdditionalCeiling.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem two_mul_max_smallEtaCeiling_add_sqrt_le_firstStandardAdditionalCeiling (Γ : ClosedBirthConstants) :
    2 * (max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon)) ≤
      firstStandardAdditionalCeiling.{u} Γ := by
  have hc : p6FineC.{u} Γ.epsilon ≤ p6BadC.{u} Γ := le_max_left _ _
  have hm : max (p6FineC.{u} Γ.epsilon) 9 ≤ max (p6BadC.{u} Γ) 9 :=
    max_le_max hc le_rfl
  have hs : Real.sqrt (p6FineC.{u} Γ.epsilon) ≤ Real.sqrt (p6BadC.{u} Γ) :=
    Real.sqrt_le_sqrt hc
  have hX := two_mul_max_jointCeiling_add_sqrt_le_firstStandardAdditionalCeiling.{u} Γ
  linarith

theorem smallEtaCeiling_mul_le_secondStandardAdditionalCeiling (Γ : ClosedBirthConstants) :
    1200000 * p6FineC.{u} Γ.epsilon ≤ secondStandardAdditionalCeiling.{u} Γ := by
  have hc : p6FineC.{u} Γ.epsilon ≤ p6BadC.{u} Γ := le_max_left _ _
  have hX := jointCeiling_mul_le_secondStandardAdditionalCeiling.{u} Γ
  linarith

theorem first_ceiling_le_first_closed_term_ceiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} X Γ :=
  le_max_left _ _

theorem second_ceiling_le_second_closed_term_ceiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} X Γ :=
  le_max_left _ _

theorem X_le (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    X Γ ≤ firstClosedTermCeiling.{u} X Γ :=
  le_max_right _ _

theorem additional_term_le_second_closed_term_ceiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    X Γ ≤ secondClosedTermCeiling.{u} X Γ :=
  le_max_right _ _

theorem oldC1_le (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    max Γ.C1s Γ.Cbirth ≤ firstClosedTermCeiling.{u} X Γ :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC1_le.{u} Γ).trans (first_ceiling_le_first_closed_term_ceiling X Γ)

theorem oldC2_le (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ)) ≤ secondClosedTermCeiling.{u} X Γ :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC2_le.{u} Γ).trans (second_ceiling_le_second_closed_term_ceiling X Γ)

theorem one_le_firstClosedTermCeiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    1 ≤ firstClosedTermCeiling.{u} X Γ :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γ).trans (first_ceiling_le_first_closed_term_ceiling X Γ)

theorem one_le_secondClosedTermCeiling (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    1 ≤ secondClosedTermCeiling.{u} X Γ :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_second_ceiling.{u} Γ).trans (second_ceiling_le_second_closed_term_ceiling X Γ)

theorem coarseCanonicalConstant_le_firstClosedTermCeiling_at_standard (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  le_trans (le_max_left _ _ : _ ≤ firstStandardAdditionalCeiling.{u} Γ) (X_le firstStandardAdditionalCeiling.{u} Γ)

theorem coarseCanonicalConstant_le_secondClosedTermCeiling_at_standard (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  le_trans (le_max_left _ _ : _ ≤ secondStandardAdditionalCeiling.{u} Γ) (additional_term_le_second_closed_term_ceiling secondStandardAdditionalCeiling.{u} Γ)

theorem two_mul_fine_le (Γ : ClosedBirthConstants) :
    2 * max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 ≤
      firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have hc : p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      p6FineC.{u} Γ.epsilon := le_max_left _ _
  have hm : max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 ≤
      max (p6FineC.{u} Γ.epsilon) 9 := max_le_max hc le_rfl
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  have hX := two_mul_max_smallEtaCeiling_add_sqrt_le_firstStandardAdditionalCeiling.{u} Γ
  have hC := X_le firstStandardAdditionalCeiling.{u} Γ
  linarith

theorem thousand_mul_fine_le (Γ : ClosedBirthConstants) :
    1000 * p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have h1 := one_le_p6CoarseC.{u} (p6FineEta Γ.epsilon)
  have hc : p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      p6FineC.{u} Γ.epsilon := le_max_left _ _
  have hX := smallEtaCeiling_mul_le_secondStandardAdditionalCeiling.{u} Γ
  have hC := additional_term_le_second_closed_term_ceiling secondStandardAdditionalCeiling.{u} Γ
  linarith

theorem capWitnessConstant_le_firstClosedTermCeiling_at_standard (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  le_trans (((le_max_right _ _).trans (le_max_right _ _)) : _ ≤ firstStandardAdditionalCeiling.{u} Γ)
    (X_le firstStandardAdditionalCeiling.{u} Γ)

theorem capWitnessConstant_le_secondClosedTermCeiling_at_standard (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  le_trans (((le_max_right _ _).trans (le_max_right _ _)) : _ ≤ secondStandardAdditionalCeiling.{u} Γ)
    (additional_term_le_second_closed_term_ceiling secondStandardAdditionalCeiling.{u} Γ)

theorem epsilon_mem (Γ : ClosedBirthConstants) : 0 < Γ.epsilon ∧ Γ.epsilon < 1 / 11 :=
  ⟨Γ.epsilon_pos, Γ.epsilon_small.trans (by norm_num)⟩

theorem exists_cap_witness_at_canonical_ceiling (Γ : ClosedBirthConstants) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 0 < εcap ∧
    ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
      {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m → ∀ x : Topology.Manifold.ThreeBall,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric Γ.epsilon
          (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ)
          (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart Γ.epsilon := by
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hW⟩ :=
    p6CapCs_spec.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
  exact ⟨Rcap, mcap, εcap, hεcap, fun S hS h1 h2 h3 x =>
    hW S hS h1 h2 h3 _ _ (capWitnessConstant_le_firstClosedTermCeiling_at_standard Γ) (capWitnessConstant_le_secondClosedTermCeiling_at_standard Γ) x⟩

end DifferentialGeometry.RicciFlow.LongTime
