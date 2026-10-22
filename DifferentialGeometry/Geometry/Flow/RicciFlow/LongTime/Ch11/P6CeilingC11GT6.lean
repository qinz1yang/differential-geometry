import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongCeilingStarC11SC
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6AncientWitnessDecoupledP6P
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CapWindowWitnessP6CW
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HcenCollarP6HE

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def p6CoarseC_C11GT6 (η : ℝ) : ℝ :=
  if h : 0 < η ∧ η < 1 / 11 then
    Classical.choose
      ((Classical.choose_spec ObservedHistory.ancientWitness_decoupled_P6P.{u}).2 η h.1 h.2)
  else 1

theorem p6CoarseC_eq_C11GT6 {η : ℝ} (h : 0 < η ∧ η < 1 / 11) :
    p6CoarseC_C11GT6.{u} η = Classical.choose
      ((Classical.choose_spec ObservedHistory.ancientWitness_decoupled_P6P.{u}).2 η h.1 h.2) := by
  unfold p6CoarseC_C11GT6
  rw [dite_eq_left h]

theorem one_le_p6CoarseC_C11GT6 (η : ℝ) : 1 ≤ p6CoarseC_C11GT6.{u} η := by
  by_cases h : 0 < η ∧ η < 1 / 11
  · rw [p6CoarseC_eq_C11GT6 h]
    exact (Classical.choose_spec
      ((Classical.choose_spec ObservedHistory.ancientWitness_decoupled_P6P.{u}).2 η h.1 h.2)).1
  · unfold p6CoarseC_C11GT6
    rw [dite_eq_right h]

def p6CapCs_C11GT6 (η : ℝ) : ℝ :=
  if h : 0 < η ∧ η < 1 / 11 then
    Classical.choose
      (MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose_P6CW.{u} h.1 h.2)
  else 1

theorem p6CapCs_spec_C11GT6 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 1 ≤ p6CapCs_C11GT6.{u} ε ∧ 0 < εcap ∧
    ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : Topology.MetricCutCapEvent P Q a s}
      {fixed : StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m →
      ∀ C1 C2 : ℝ, p6CapCs_C11GT6.{u} ε ≤ C1 → p6CapCs_C11GT6.{u} ε ≤ C2 → ∀ x : ThreeBall,
      ∃ W : SpatialCanonicalWitness E.outputMetric ε C1 C2 (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart ε := by
  unfold p6CapCs_C11GT6
  rw [dite_eq_left ⟨hε, hε'⟩]
  exact Classical.choose_spec
    (MetricCutCapEvent.PresentedStaticCap.exists_capWitness_of_standardClose_P6CW.{u} hε hε')

def p6FineEta_C11GT6 (η : ℝ) : ℝ :=
  min (η / 2) (min (neckModelTolerance (η / 2) / 13000)
    (backgroundJetSmallness ThreeSpace ⌈η⁻¹⌉₊))

theorem p6FineEta_pos_C11GT6 {η : ℝ} (hη : 0 < η) : 0 < p6FineEta_C11GT6 η :=
  lt_min (by linarith) (lt_min (div_pos (neckModelTolerance_pos (by linarith)) (by norm_num))
    (backgroundJetSmallness_pos _ _))

theorem p6FineEta_le_C11GT6 (η : ℝ) : p6FineEta_C11GT6 η ≤ η / 2 :=
  min_le_left _ _

def p6FineC_C11GT6 (η : ℝ) : ℝ :=
  max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 η))
    (max (p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 η)) (capCollarCs_P6HE.{u} η))

def p6BadC_C11G2 (Γ : ClosedBirthConstants) : ℝ :=
  max (p6FineC_C11GT6.{u} Γ.epsilon) (max (C1ceil_C11SC.{u} Γ) (C2ceil_C11SC.{u} Γ))

def C1P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) : ℝ :=
  max (C1ceil_C11SC.{u} Γ) (X Γ)

def C2P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) : ℝ :=
  max (C2ceil_C11SC.{u} Γ) (X Γ)

def p6X1std_C11GT6 (Γ : ClosedBirthConstants) : ℝ :=
  max (p6CoarseC_C11GT6.{u} Γ.epsilon)
    (max (2 * (max (p6BadC_C11G2.{u} Γ) 9 +
        Real.sqrt (p6BadC_C11G2.{u} Γ)))
      (p6CapCs_C11GT6.{u} Γ.epsilon))

def p6X2std_C11GT6 (Γ : ClosedBirthConstants) : ℝ :=
  max (p6CoarseC_C11GT6.{u} Γ.epsilon)
    (max (1200000 * p6BadC_C11G2.{u} Γ)
      (p6CapCs_C11GT6.{u} Γ.epsilon))

theorem two_mul_bad_le_p6X1std_C11G7 (Γ : ClosedBirthConstants) :
    2 * (max (p6BadC_C11G2.{u} Γ) 9 + Real.sqrt (p6BadC_C11G2.{u} Γ)) ≤ p6X1std_C11GT6.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul1200k_bad_le_p6X2std_C11G7 (Γ : ClosedBirthConstants) :
    1200000 * p6BadC_C11G2.{u} Γ ≤ p6X2std_C11GT6.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem two_mul_fine_le_p6X1std_C11G7 (Γ : ClosedBirthConstants) :
    2 * (max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)) ≤
      p6X1std_C11GT6.{u} Γ := by
  have hc : p6FineC_C11GT6.{u} Γ.epsilon ≤ p6BadC_C11G2.{u} Γ := le_max_left _ _
  have hm : max (p6FineC_C11GT6.{u} Γ.epsilon) 9 ≤ max (p6BadC_C11G2.{u} Γ) 9 :=
    max_le_max hc le_rfl
  have hs : Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon) ≤ Real.sqrt (p6BadC_C11G2.{u} Γ) :=
    Real.sqrt_le_sqrt hc
  have hX := two_mul_bad_le_p6X1std_C11G7.{u} Γ
  linarith

theorem mul1200k_fine_le_p6X2std_C11G7 (Γ : ClosedBirthConstants) :
    1200000 * p6FineC_C11GT6.{u} Γ.epsilon ≤ p6X2std_C11GT6.{u} Γ := by
  have hc : p6FineC_C11GT6.{u} Γ.epsilon ≤ p6BadC_C11G2.{u} Γ := le_max_left _ _
  have hX := mul1200k_bad_le_p6X2std_C11G7.{u} Γ
  linarith

theorem C1ceil_le_C1P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    C1ceil_C11SC.{u} Γ ≤ C1P6_C11GT6.{u} X Γ :=
  le_max_left _ _

theorem C2ceil_le_C2P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    C2ceil_C11SC.{u} Γ ≤ C2P6_C11GT6.{u} X Γ :=
  le_max_left _ _

theorem X_le_C1P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    X Γ ≤ C1P6_C11GT6.{u} X Γ :=
  le_max_right _ _

theorem X_le_C2P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    X Γ ≤ C2P6_C11GT6.{u} X Γ :=
  le_max_right _ _

theorem oldC1_le_C1P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    max Γ.C1s Γ.Cbirth ≤ C1P6_C11GT6.{u} X Γ :=
  (oldC1_le_C1ceil_C11SC.{u} Γ).trans (C1ceil_le_C1P6_C11GT6 X Γ)

theorem oldC2_le_C2P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ)) ≤ C2P6_C11GT6.{u} X Γ :=
  (oldC2_le_C2ceil_C11SC.{u} Γ).trans (C2ceil_le_C2P6_C11GT6 X Γ)

theorem one_le_C1P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    1 ≤ C1P6_C11GT6.{u} X Γ :=
  (one_le_C1ceil_C11SC.{u} Γ).trans (C1ceil_le_C1P6_C11GT6 X Γ)

theorem one_le_C2P6_C11GT6 (X : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    1 ≤ C2P6_C11GT6.{u} X Γ :=
  (one_le_C2ceil_C11SC.{u} Γ).trans (C2ceil_le_C2P6_C11GT6 X Γ)

theorem coarse_le_C1P6std_C11GT6 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  le_trans (le_max_left _ _ : _ ≤ p6X1std_C11GT6.{u} Γ) (X_le_C1P6_C11GT6 p6X1std_C11GT6.{u} Γ)

theorem coarse_le_C2P6std_C11GT6 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  le_trans (le_max_left _ _ : _ ≤ p6X2std_C11GT6.{u} Γ) (X_le_C2P6_C11GT6 p6X2std_C11GT6.{u} Γ)

theorem two_mul_fine_le_C1P6std_C11GT6 (Γ : ClosedBirthConstants) :
    2 * max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have hc : p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      p6FineC_C11GT6.{u} Γ.epsilon := le_max_left _ _
  have hm : max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 ≤
      max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := max_le_max hc le_rfl
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  have hX := two_mul_fine_le_p6X1std_C11G7.{u} Γ
  have hC := X_le_C1P6_C11GT6 p6X1std_C11GT6.{u} Γ
  linarith

theorem thousand_mul_fine_le_C2P6std_C11GT6 (Γ : ClosedBirthConstants) :
    1000 * p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have h1 := one_le_p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)
  have hc : p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      p6FineC_C11GT6.{u} Γ.epsilon := le_max_left _ _
  have hX := mul1200k_fine_le_p6X2std_C11G7.{u} Γ
  have hC := X_le_C2P6_C11GT6 p6X2std_C11GT6.{u} Γ
  linarith

theorem capCs_le_C1P6std_C11GT6 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  le_trans (((le_max_right _ _).trans (le_max_right _ _)) : _ ≤ p6X1std_C11GT6.{u} Γ)
    (X_le_C1P6_C11GT6 p6X1std_C11GT6.{u} Γ)

theorem capCs_le_C2P6std_C11GT6 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  le_trans (((le_max_right _ _).trans (le_max_right _ _)) : _ ≤ p6X2std_C11GT6.{u} Γ)
    (X_le_C2P6_C11GT6 p6X2std_C11GT6.{u} Γ)

theorem epsilon_mem_C11GT6 (Γ : ClosedBirthConstants) : 0 < Γ.epsilon ∧ Γ.epsilon < 1 / 11 :=
  ⟨Γ.epsilon_pos, Γ.epsilon_small.trans (by norm_num)⟩

theorem capWitness_at_C1P6std_C11GT6 (Γ : ClosedBirthConstants) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 0 < εcap ∧
    ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : Topology.MetricCutCapEvent P Q a s}
      {fixed : StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m → ∀ x : ThreeBall,
      ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
          (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ)
          (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart Γ.epsilon := by
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hW⟩ :=
    p6CapCs_spec_C11GT6.{u} (epsilon_mem_C11GT6 Γ).1 (epsilon_mem_C11GT6 Γ).2
  exact ⟨Rcap, mcap, εcap, hεcap, fun S hS h1 h2 h3 x =>
    hW S hS h1 h2 h3 _ _ (capCs_le_C1P6std_C11GT6 Γ) (capCs_le_C2P6std_C11GT6 Γ) x⟩

end DifferentialGeometry.RicciFlow.LongTime
