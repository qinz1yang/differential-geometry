module

public import DifferentialGeometry.Geometry.Collapse.BoundarySequenceStageOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseRankTwoIndex
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

theorem exists_boundary_sequence_realization_core (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ D : Collapse.BoundaryEarlyData, D.δStar ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K
          (Collapse.boundaryCounterexampleRatio D.δStar (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio D.δStar (n + 1)) ∧
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A
            (Collapse.boundaryCounterexampleRatio D.δStar (n + 1))) →
        ∃ P : Collapse.BoundaryOutputParameters D, ∀ U : Collapse.BoundaryThresholdsWithDetailedErrors D,
          ∃ T : Collapse.BoundaryThresholdsWithDetailedErrors D,
            Collapse.BoundaryStrategyRefinesWithVolume T (U.withV P.VF P.initial_time_le_volume_scale) ∧
            Collapse.PartialBoundaryFamilyWithOutputParameters K A W g B T P := by
  classical
  obtain ⟨δS, hδS, a₂, ha₂, hP⟩ := eventually_boundary_decomposition_rank_le_two K hK A hA
  refine ⟨δS, hδS, fun D hD W _ g B hs => ?_⟩
  let C1 : ℝ → Prop := fun γ =>
    0 < γ ∧ γ < 1 / 10
  have hP1 := fun (γ : ℝ) (hc : C1 γ) =>
    hP γ hc.1 hc.2
  choose β₀ hβ₀ hβ₀a hP using hP1
  let B0 : ℝ → ℝ := fun γ =>
    if hc : C1 γ then β₀ γ hc else 1
  have B0_pos : ∀ (γ : ℝ), 0 < B0 γ := fun γ => by
    by_cases hc : C1 γ
    · rw [show B0 γ = β₀ γ hc from dite_eq_left hc]
      exact hβ₀ γ hc
    · rw [show B0 γ = 1 from dite_eq_right hc]
      exact one_pos
  let C2 : ℝ → ℝ → ℝ → Prop := fun γ βc γc =>
    C1 γ ∧ (0 < βc ∧ βc < γc / 1000 ∧ 0 < γc ∧ γc < 1 / 100)
  have hP2 := fun (γ βc γc : ℝ) (hc : C2 γ βc γc) =>
    hP γ hc.1 βc γc hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  choose σ₀ hσ₀ Δ₀ hΔ₀ hP using hP2
  let S0 : ℝ → ℝ → ℝ → ℝ := fun γ βc γc =>
    if hc : C2 γ βc γc then σ₀ γ βc γc hc else 1
  have S0_pos : ∀ (γ βc γc : ℝ), 0 < S0 γ βc γc := fun γ βc γc => by
    by_cases hc : C2 γ βc γc
    · rw [show S0 γ βc γc = σ₀ γ βc γc hc from dite_eq_left hc]
      exact hσ₀ γ βc γc hc
    · rw [show S0 γ βc γc = 1 from dite_eq_right hc]
      exact one_pos
  let D0 : ℝ → ℝ → ℝ → ℝ := fun γ βc γc =>
    if hc : C2 γ βc γc then Δ₀ γ βc γc hc else 1
  let C3 : ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc γc β₂ Δ =>
    C2 γ βc γc ∧ (0 < β₂ ∧ β₂ ≤ B0 γ ∧ β₂ < 1 / 100 ∧ 100 / β₂ < Δ ∧ D0 γ βc γc ≤ Δ)
  have hP3 := fun (γ βc γc β₂ Δ : ℝ) (hc : C3 γ βc γc β₂ Δ) =>
    hP γ βc γc hc.1 β₂ Δ hc.2.1 ((hc.2.2.1).trans_eq (dite_eq_left hc.1.1)) hc.2.2.2.1 hc.2.2.2.2.1
        ((dite_eq_left hc.1).symm.trans_le (hc.2.2.2.2.2))
  choose τ₀ hτ₀ bc₀ hbc₀ hP using hP3
  let T0 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ =>
    if hc : C3 γ βc γc β₂ Δ then τ₀ γ βc γc β₂ Δ hc else 1
  have T0_pos : ∀ (γ βc γc β₂ Δ : ℝ), 0 < T0 γ βc γc β₂ Δ := fun γ βc γc β₂ Δ => by
    by_cases hc : C3 γ βc γc β₂ Δ
    · rw [show T0 γ βc γc β₂ Δ = τ₀ γ βc γc β₂ Δ hc from dite_eq_left hc]
      exact hτ₀ γ βc γc β₂ Δ hc
    · rw [show T0 γ βc γc β₂ Δ = 1 from dite_eq_right hc]
      exact one_pos
  let BC : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ =>
    if hc : C3 γ βc γc β₂ Δ then bc₀ γ βc γc β₂ Δ hc else 1
  have BC_pos : ∀ (γ βc γc β₂ Δ : ℝ), 0 < BC γ βc γc β₂ Δ := fun γ βc γc β₂ Δ => by
    by_cases hc : C3 γ βc γc β₂ Δ
    · rw [show BC γ βc γc β₂ Δ = bc₀ γ βc γc β₂ Δ hc from dite_eq_left hc]
      exact hbc₀ γ βc γc β₂ Δ hc
    · rw [show BC γ βc γc β₂ Δ = 1 from dite_eq_right hc]
      exact one_pos
  let C4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc γc β₂ Δ σc ε μ τ s b' s'
      =>
    C3 γ βc γc β₂ Δ ∧ (0 < σc ∧ σc ≤ S0 γ βc γc ∧ σc < 1 ∧ 0 < ε ∧ ε < 1 / 100 ∧ 0 < μ ∧ μ ≤ 1 /
        1000000 ∧ 0 < τ ∧ τ ≤ T0 γ βc γc β₂ Δ ∧ 140 * Real.sqrt τ < ε ^ 2 / 20 ∧ ε ≤ 1 / 10 ^ 8 ∧ μ
        ≤ 1 / 10 ^ 8) ∧ (0 < s ∧ s < 1 / 100 ∧ s < b' / 100000 ∧ s < s' / 100000 ∧ b' < 1 / (1000000
        * Δ) ∧ s' < 1 / (1000000 * Δ) ∧ b' < τ * Δ / 1000000000 ∧ s' < τ * Δ / 1000000000)
  have hP4 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' : ℝ) (hc : C4 γ βc γc β₂ Δ σc ε μ τ s b' s') =>
    hP γ βc γc β₂ Δ hc.1 σc ε μ τ hc.2.1.1 ((hc.2.1.2.1).trans_eq (dite_eq_left hc.1.1))
        hc.2.1.2.2.1 hc.2.1.2.2.2.1 hc.2.1.2.2.2.2.1 hc.2.1.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.1
        hc.2.1.2.2.2.2.2.2.2.1 ((hc.2.1.2.2.2.2.2.2.2.2.1).trans_eq (dite_eq_left hc.1))
        hc.2.1.2.2.2.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2.2.2.2.2 s b' s'
        hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
        hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2
  choose a₀ b₁ ha₀ hb₁ hP using hP4
  let A0 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' =>
    if hc : C4 γ βc γc β₂ Δ σc ε μ τ s b' s' then a₀ γ βc γc β₂ Δ σc ε μ τ s b' s' hc else 1
  have A0_pos : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' : ℝ), 0 < A0 γ βc γc β₂ Δ σc ε μ τ s b' s' := fun γ
      βc γc β₂ Δ σc ε μ τ s b' s' => by
    by_cases hc : C4 γ βc γc β₂ Δ σc ε μ τ s b' s'
    · rw [show A0 γ βc γc β₂ Δ σc ε μ τ s b' s' = a₀ γ βc γc β₂ Δ σc ε μ τ s b' s' hc from
        dite_eq_left hc]
      exact ha₀ γ βc γc β₂ Δ σc ε μ τ s b' s' hc
    · rw [show A0 γ βc γc β₂ Δ σc ε μ τ s b' s' = 1 from dite_eq_right hc]
      exact one_pos
  let B1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' =>
    if hc : C4 γ βc γc β₂ Δ σc ε μ τ s b' s' then b₁ γ βc γc β₂ Δ σc ε μ τ s b' s' hc else 1
  have B1_pos : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' : ℝ), 0 < B1 γ βc γc β₂ Δ σc ε μ τ s b' s' := fun γ
      βc γc β₂ Δ σc ε μ τ s b' s' => by
    by_cases hc : C4 γ βc γc β₂ Δ σc ε μ τ s b' s'
    · rw [show B1 γ βc γc β₂ Δ σc ε μ τ s b' s' = b₁ γ βc γc β₂ Δ σc ε μ τ s b' s' hc from
        dite_eq_left hc]
      exact hb₁ γ βc γc β₂ Δ σc ε μ τ s b' s' hc
    · rw [show B1 γ βc γc β₂ Δ σc ε μ τ s b' s' = 1 from dite_eq_right hc]
      exact one_pos
  let C5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc γc β₂ Δ σc ε μ τ
      s b' s' σ Λ =>
    C4 γ βc γc β₂ Δ σc ε μ τ s b' s' ∧ (0 < σ ∧ σ ≤ a₂ ∧ σ ≤ Collapse.threeSplittingExclusionThreshold.{0, 0}
        ∧ σ ≤ A0 γ βc γc β₂ Δ σc ε μ τ s b' s') ∧ (0 < Λ ∧ Δ * Λ * 2000000 ≤ 1 / 100 ∧ Λ < 1 /
        (1000000 * Δ) ∧ 100 * Δ * Λ ≤ 1 / 1000000 ∧ 2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ +
        3780 * τ) < γc / 1000 ∧ Λ < s' / (100000000 * Δ ^ 2) ∧ 100 * Δ * Λ ≤ 1 / 10 ^ 8)
  have hP5 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ : ℝ) (hc : C5 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ) =>
    hP γ βc γc β₂ Δ σc ε μ τ s b' s' hc.1 σ hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2.1
        ((hc.2.1.2.2.2).trans_eq (dite_eq_left hc.1)) Λ hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2
  choose w₀ hw₀ hP using hP5
  let W0 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ τ s
      b' s' σ Λ =>
    if hc : C5 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ then w₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ hc else 1
  have W0_pos : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ : ℝ), 0 < W0 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ
      := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ => by
    by_cases hc : C5 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ
    · rw [show W0 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ = w₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ hc from
        dite_eq_left hc]
      exact hw₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ hc
    · rw [show W0 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ = 1 from dite_eq_right hc]
      exact one_pos
  let C6 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc γc β₂ Δ σc ε
      μ τ s b' s' σ Λ w =>
    C5 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ ∧ (0 < w ∧ w < W0 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ ∧ w < 4
        * Real.pi / 3)
  have hP6 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w : ℝ) (hc : C6 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w) =>
    hP γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ hc.1 w hc.2.1 ((hc.2.2.1).trans_eq (dite_eq_left hc.1))
        hc.2.2.2
  choose bd₀ hbd₀ hP using hP6
  let BD : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ
      τ s b' s' σ Λ w =>
    if hc : C6 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w then bd₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w hc
        else 1
  have BD_pos : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w : ℝ), 0 < BD γ βc γc β₂ Δ σc ε μ τ s b' s' σ
      Λ w := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w => by
    by_cases hc : C6 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w
    · rw [show BD γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w = bd₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w hc
        from dite_eq_left hc]
      exact hbd₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w hc
    · rw [show BD γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w = 1 from dite_eq_right hc]
      exact one_pos
  let C7 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc
      γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs =>
    C6 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w ∧ (0 < b ∧ b < s / 100000 ∧ b < BC γ βc γc β₂ Δ ∧ b < B1
        γ βc γc β₂ Δ σc ε μ τ s b' s' ∧ 100 * Δ < b⁻¹ ∧ b < BD γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w)
        ∧ (0 < σs ∧ σs ≤ 1 / 100 ∧ 0 < vs)
  have hP7 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ) (hc : C7 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs) =>
    hP γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w hc.1 b hc.2.1.1 hc.2.1.2.1 ((hc.2.1.2.2.1).trans_eq
        (dite_eq_left hc.1.1.1.1)) ((hc.2.1.2.2.2.1).trans_eq (dite_eq_left hc.1.1.1))
        hc.2.1.2.2.2.2.1 ((hc.2.1.2.2.2.2.2).trans_eq (dite_eq_left hc.1)) σs vs hc.2.2.1 hc.2.2.2.1
        hc.2.2.2.2
  choose b₀ hb₀ hP using hP7
  let BZ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun γ βc γc
      β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs =>
    if hc : C7 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs then b₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ
        w b σs vs hc else 1
  have BZ_pos : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ), 0 < BZ γ βc γc β₂ Δ σc ε μ τ s
      b' s' σ Λ w b σs vs := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs => by
    by_cases hc : C7 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs
    · rw [show BZ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs = b₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ
        w b σs vs hc from dite_eq_left hc]
      exact hb₀ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs hc
    · rw [show BZ γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs = 1 from dite_eq_right hc]
      exact one_pos
  let C8 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      Prop := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap =>
    C7 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs ∧ (β 2 = β₂ ∧ 0 < β 1 ∧ β 1 < BZ γ βc γc β₂ Δ σc
        ε μ τ s b' s' σ Λ w b σs vs ∧ β 1 < 1 ∧ β 3 ≤ Collapse.threeSplittingExclusionThreshold.{0, 0}) ∧ (β
        1 < ζ ∧ ζ < 1 ∧ 0 < cap)
  have hP8 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ) (β : ℕ → ℝ) (ζ cap : ℝ) (hc : C8 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap) =>
    hP γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs hc.1 β hc.2.1.1 hc.2.1.2.1
        ((hc.2.1.2.2.1).trans_eq (dite_eq_left hc.1)) hc.2.1.2.2.2.1 hc.2.1.2.2.2.2 ζ cap hc.2.2.1
        hc.2.2.2.1 hc.2.2.2.2
  choose εr δ' Λ' hεr hεr4 hεrcap hδ' hΛ' hP using hP8
  let ER : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap =>
    if hc : C8 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap then εr γ βc γc β₂ Δ σc ε μ τ s
        b' s' σ Λ w b σs vs β ζ cap hc else 1
  let DP : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap =>
    if hc : C8 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap then δ' γ βc γc β₂ Δ σc ε μ τ s
        b' s' σ Λ w b σs vs β ζ cap hc else 1
  let LZ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap =>
    if hc : C8 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap then Λ' γ βc γc β₂ Δ σc ε μ τ s
        b' s' σ Λ w b σs vs β ζ cap hc else 1
  let C9 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ → ℝ → Prop := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e =>
    C8 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap ∧ (0 < T ∧ 20 * LZ γ βc γc β₂ Δ σc ε μ τ
        s b' s' σ Λ w b σs vs β ζ cap ≤ T) ∧ (0 < e ∧ e < 1 / 40)
  have hP9 := fun (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ) (β : ℕ → ℝ) (ζ cap T e : ℝ) (hc : C9 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e) =>
    hP γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap hc.1 T hc.2.1.1 ((congrArg (fun x => 20 *
        x) (dite_eq_left hc.1)).symm.trans_le (hc.2.1.2)) e hc.2.2.1 hc.2.2.2 D.δStar D.δStar_pos hD
        W g B (fun n => (hs n).1) (fun n => (hs n).2)
  choose V hV δ hδ hδδ' hev using hP9
  let VV : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e =>
    if hc : C9 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e then V γ βc γc β₂ Δ σc ε μ τ
        s b' s' σ Λ w b σs vs β ζ cap T e hc else T
  have VV_ge : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ) (β : ℕ → ℝ) (ζ cap T e : ℝ), T ≤
      VV γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e := fun γ βc γc β₂ Δ σc ε μ τ s b'
      s' σ Λ w b σs vs β ζ cap T e => by
    by_cases hc : C9 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e
    · rw [show VV γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e = V γ βc γc β₂ Δ σc ε μ τ
        s b' s' σ Λ w b σs vs β ζ cap T e hc from dite_eq_left hc]
      exact hV γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e hc
    · rw [show VV γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e = T from dite_eq_right hc]
  let DD : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ → ℝ → ℝ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e =>
    if hc : C9 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e then δ γ βc γc β₂ Δ σc ε μ τ
        s b' s' σ Λ w b σs vs β ζ cap T e hc else 1
  let CT : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ → ℝ → ℝ → ℝ → Prop := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q =>
    C9 γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e ∧ 0 < Lmax ∧ 0 < q
  have hTL : ∀ (γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs : ℝ) (β : ℕ → ℝ) (ζ cap T e : ℝ) (Lmax q
      : ℝ) (hc : CT γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q), _ := fun γ βc
      γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q hc =>
    Filter.eventually_atTop.mp (hev γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e hc.1
        Lmax hc.2.1 q q hc.2.2 hc.2.2)
  choose TLd hTLd using hTL
  let TL : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → ℝ → ℝ →
      ℝ → ℝ → ℝ → ℝ → ℕ := fun γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q =>
    if hc : CT γ βc γc β₂ Δ σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q then TLd γ βc γc β₂ Δ
        σc ε μ τ s b' s' σ Λ w b σs vs β ζ cap T e Lmax q hc else 0
  have hthr : (0 : ℝ) < Collapse.threeSplittingExclusionThreshold.{0, 0} :=
      Collapse.threeSplittingExclusionThreshold_pos
  refine ⟨⟨fun _ ci ex er sc b β₁ => ER ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ
      er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ
      er.co.ε₀, fun _ ci ex er sc b β₁ => DP ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ
      er.bd.τ er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ
      er.co.ε₀,
    fun _ ci ex er sc b β₁ => LZ ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s
        er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ er.co.ε₀,
        fun _ ci ex er sc b β₁ T₀ => VV ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ
        er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ
        er.co.ε₀ T₀ er.co.e₀,
    fun _ ci ex er sc b β₁ T₀ => DD ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ
        er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ
        er.co.ε₀ T₀ er.co.e₀, fun _ ci ex er sc b β₁ T₀ => VV_ge ci.γ ci.βc ci.γc ex.β₂ ex.Δ
        er.co.qe er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs
        er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ er.co.ε₀ T₀ er.co.e₀⟩,
    fun U => ?_⟩
  refine ⟨{
    ϑUp := U.ϑUp, ϑUp_pos := U.ϑUp_pos, shortUp := U.shortUp, shortUp_pos := U.shortUp_pos
    bcgUp := U.bcgUp, bcgUp_pos := U.bcgUp_pos
    interior := fun ϑ sh bc => {
      Nb := (U.interior ϑ sh bc).Nb, Nb_nonneg := (U.interior ϑ sh bc).Nb_nonneg, cw := (U.interior
          ϑ sh bc).cw, cw_nonneg := (U.interior ϑ sh bc).cw_nonneg
      circleUp := fun st θs θe θ₂ => min ((U.interior ϑ sh bc).circleUp st θs θe θ₂) (1 / 100)
      circleUp_pos := fun st θs θe θ₂ => lt_min ((U.interior ϑ sh bc).circleUp_pos st θs θe θ₂) (by
          norm_num)
      threeSplittingExclusionBound := min (U.interior ϑ sh bc).threeSplittingExclusionBound Collapse.threeSplittingExclusionThreshold.{0, 0}
      threeSplittingExclusionBound_pos := lt_min (U.interior ϑ sh bc).threeSplittingExclusionBound_pos hthr
      β₂Up := fun st ci β₃ => min ((U.interior ϑ sh bc).β₂Up st ci β₃) (B0 ci.γ)
      β₂Up_pos := fun st ci β₃ => lt_min ((U.interior ϑ sh bc).β₂Up_pos st ci β₃) (B0_pos ci.γ)
      ΔLow := fun st ci β₃ β₂ => max ((U.interior ϑ sh bc).ΔLow st ci β₃ β₂) (max (D0 ci.γ ci.βc
          ci.γc) (504000 * (4000 / ci.γc) ^ 2))
      errorsUp := fun st ci ex => min ((U.interior ϑ sh bc).errorsUp st ci ex) (min (S0 ci.γ ci.βc
          ci.γc) (min (1 / 10 ^ 10) (Collapse.posOr (ci.γc / 8000))))
      errorsUp_pos := fun st ci ex => lt_min ((U.interior ϑ sh bc).errorsUp_pos st ci ex) (lt_min
          (S0_pos _ _ _) (lt_min (by norm_num) (Collapse.posOr_pos _)))
      sectionUp := fun st ci ex co => min ((U.interior ϑ sh bc).sectionUp st ci ex co) (min (T0 ci.γ
          ci.βc ci.γc ex.β₂ ex.Δ) (min (Collapse.posOr ((co.ε ^ 2 / 2800) ^ 2)) (Collapse.posOr ((ci.γc /
          4000) ^ 2 / 3780))))
      sectionUp_pos := fun st ci ex co => lt_min ((U.interior ϑ sh bc).sectionUp_pos st ci ex co)
          (lt_min (T0_pos _ _ _ _ _) (lt_min (Collapse.posOr_pos _) (Collapse.posOr_pos _)))
      coarseBorderBound := fun st ci ex co bd => min ((U.interior ϑ sh bc).coarseBorderBound st ci ex co bd) (min
          (Collapse.posOr (1 / (1000000 * ex.Δ))) (Collapse.posOr (bd.τ * ex.Δ / 1000000000)))
      coarseBorderBound_pos := fun st ci ex co bd => lt_min ((U.interior ϑ sh bc).coarseBorderBound_pos st ci ex co bd)
          (lt_min (Collapse.posOr_pos _) (Collapse.posOr_pos _))
      endpointUp := (U.interior ϑ sh bc).endpointUp, endpointUp_pos := (U.interior ϑ sh
          bc).endpointUp_pos
      σcolUp := fun st ci ex co bd wk s => min ((U.interior ϑ sh bc).σcolUp st ci ex co bd wk s)
          (min a₂ (min Collapse.threeSplittingExclusionThreshold.{0, 0} (A0 ci.γ ci.βc ci.γc ex.β₂ ex.Δ co.qe
          co.ε bd.μ bd.τ s wk.b' wk.s')))
      σcolUp_pos := fun st ci ex co bd wk s => lt_min ((U.interior ϑ sh bc).σcolUp_pos st ci ex co
          bd wk s) (lt_min ha₂ (lt_min hthr (A0_pos _ _ _ _ _ _ _ _ _ _ _ _)))
      I₁ := (U.interior ϑ sh bc).I₁, I₁_pos := (U.interior ϑ sh bc).I₁_pos
      scaleUp := fun st ci ex er => min ((U.interior ϑ sh bc).scaleUp st ci ex er) (Collapse.posOr
          (ci.γc / (1200000 * ex.Δ)))
      scaleUp_pos := fun st ci ex er => lt_min ((U.interior ϑ sh bc).scaleUp_pos st ci ex er)
          (Collapse.posOr_pos _)
      wUp := fun st ci ex er Λ => min ((U.interior ϑ sh bc).wUp st ci ex er Λ) (W0 ci.γ ci.βc ci.γc
          ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s' er.σcol Λ)
      wUp_pos := fun st ci ex er Λ => lt_min ((U.interior ϑ sh bc).wUp_pos st ci ex er Λ) (W0_pos _
          _ _ _ _ _ _ _ _ _ _ _ _ _)
      splitUp := fun st ci ex er sc => min ((U.interior ϑ sh bc).splitUp st ci ex er sc) (min
          (Collapse.posOr (er.s / 100000)) (min (BC ci.γ ci.βc ci.γc ex.β₂ ex.Δ) (min (B1 ci.γ ci.βc
          ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s') (min (Collapse.posOr
          (1 / (100 * ex.Δ))) (BD ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s
          er.wk.b' er.wk.s' er.σcol sc.Λ sc.w)))))
      splitUp_pos := fun st ci ex er sc => lt_min ((U.interior ϑ sh bc).splitUp_pos st ci ex er sc)
          (lt_min (Collapse.posOr_pos _) (lt_min (BC_pos _ _ _ _ _) (lt_min (B1_pos _ _ _ _ _ _ _ _ _ _
          _ _) (lt_min (Collapse.posOr_pos _) (BD_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))
      β₁Up := fun st ci ex er sc b => min ((U.interior ϑ sh bc).β₁Up st ci ex er sc b) (BZ ci.γ
          ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s' er.σcol
          sc.Λ sc.w b er.co.qs er.co.ve)
      β₁Up_pos := fun st ci ex er sc b => lt_min ((U.interior ϑ sh bc).β₁Up_pos st ci ex er sc b)
          (BZ_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      T₀Low := fun st ci ex er sc b β₁ => max ((U.interior ϑ sh bc).T₀Low st ci ex er sc b β₁) (20 *
          LZ ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s'
          er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex) er.co.ζ er.co.ε₀)
      volumeScale := fun _ ci ex er sc b β₁ T₀ => VV ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe er.co.ε er.bd.μ
          er.bd.τ er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve (Collapse.closedBetaByDimension β₁ ex)
          er.co.ζ er.co.ε₀ T₀ er.co.e₀
      T₀_le_volumeScale := fun _ ci ex er sc b β₁ T₀ => VV_ge ci.γ ci.βc ci.γc ex.β₂ ex.Δ er.co.qe
          er.co.ε er.bd.μ er.bd.τ er.s er.wk.b' er.wk.s' er.σcol sc.Λ sc.w b er.co.qs er.co.ve
          (Collapse.closedBetaByDimension β₁ ex) er.co.ζ er.co.ε₀ T₀ er.co.e₀
      LmaxLow := (U.interior ϑ sh bc).LmaxLow, tailLow := (U.interior ϑ sh bc).tailLow, H :=
          (U.interior ϑ sh bc).H, H_tendsto := (U.interior ϑ sh bc).H_tendsto }
    cuspUp := U.cuspUp, cuspUp_pos := U.cuspUp_pos, cuspRadii := U.cuspRadii
    productUp := U.productUp, productUp_pos := U.productUp_pos
    tailLow := fun st ϑ sh bc v q H r => max (U.tailLow st ϑ sh bc v q H r) (TL v.circle.γ
        v.circle.βc v.circle.γc v.excl.β₂ v.excl.Δ v.err.co.qe v.err.co.ε v.err.bd.μ v.err.bd.τ
        v.err.s v.err.wk.b' v.err.wk.s' v.err.σcol v.scale.Λ v.scale.w v.split.b v.err.co.qs
        v.err.co.ve (Collapse.closedBetaByDimension v.split.β₁ v.excl) v.err.co.ζ v.err.co.ε₀ v.split.T₀ v.err.co.e₀
        v.Lmax q)
    fixedConstants := U.fixedConstants }, ?_, ?_⟩
  · exact {
      ϑUp_le := fun _ => le_rfl, shortUp_le := fun _ _ => le_rfl, bcgUp_le := fun _ _ => le_rfl,
      interior_refines := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => min_le_left _ _,
        min_le_left _ _, fun _ _ _ => min_le_left _ _, fun _ _ _ _ => le_max_left _ _,
        fun _ _ _ => min_le_left _ _, fun _ _ _ _ => min_le_left _ _,
        fun _ _ _ _ _ => min_le_left _ _,
        fun _ _ _ _ _ _ _ => min_le_left _ _, fun _ _ _ _ => min_le_left _ _,
        fun _ _ _ _ _ => min_le_left _ _, fun _ _ _ _ _ => min_le_left _ _,
        fun _ _ _ _ _ _ => min_le_left _ _, fun _ _ _ _ _ _ _ => le_max_left _ _,
        fun _ _ _ _ _ _ _ => le_rfl⟩,
      cuspUp_le := fun _ _ _ _ _ => le_rfl, cuspRadii_ge := fun _ _ _ _ _ _ => le_rfl,
      productUp_le := fun _ _ _ _ _ _ _ => le_rfl,
      tailLow_ge := fun _ _ _ _ _ _ _ _ => le_max_left _ _,
      fixed_subset := Finset.Subset.refl _,
      volumeScale_eq := fun _ _ _ => rfl }
  intro R
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hγc0 : 0 < R.later.circle.γc := R.later.γc_pos
  have hε0 : 0 < R.later.err.co.ε := R.later.ε_pos
  have hτ0 : 0 < R.later.err.bd.τ := R.later.τ_pos
  have hε10 : R.later.err.co.ε < 1 / 10 ^ 10 :=
    R.later.ε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hζ10 : R.later.err.co.ζ < 1 / 10 ^ 10 :=
    R.later.ζ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε8000 : R.later.err.co.ε < R.later.circle.γc / 8000 :=
    (R.later.ε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))).trans_eq (Collapse.posOr_eq (by positivity))
  have hroot : 504000 * (4000 / R.later.circle.γc) ^ 2 < R.later.excl.Δ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans_lt R.later.Δ_gt
  have hτε : R.later.err.bd.τ < (R.later.err.co.ε ^ 2 / 2800) ^ 2 :=
    (R.later.τ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _
        _).trans
      (min_le_left _ _))))).trans_eq (Collapse.posOr_eq (by positivity))
  have hτγc : R.later.err.bd.τ < (R.later.circle.γc / 4000) ^ 2 / 3780 :=
    (R.later.τ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _
        _).trans
      (min_le_right _ _))))).trans_eq (Collapse.posOr_eq (by positivity))
  have hΛγc : R.later.scale.Λ < R.later.circle.γc / (1200000 * R.later.excl.Δ) :=
    (R.later.Λ_lt.trans_le (min_le_right _ _)).trans_eq (Collapse.posOr_eq (by positivity))
  have hβ1 : Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl 1 = R.later.split.β₁ := by simp [Collapse.closedBetaByDimension]
  have hβ2 : Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl 2 = R.later.excl.β₂ := by simp [Collapse.closedBetaByDimension]
  have hβ3 : Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl 3 = R.later.excl.β₃ := by simp [Collapse.closedBetaByDimension]
  have hb100 : R.later.split.b < 1 / (100 * R.later.excl.Δ) :=
    (R.later.b_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _
        _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))).trans_eq
      (Collapse.posOr_eq (by positivity))
  have h1 : C1 R.later.circle.γ := ⟨R.later.γ_pos, R.later.γ_lt.trans_le
    (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num))⟩
  have h2 : C2 R.later.circle.γ R.later.circle.βc R.later.circle.γc := ⟨h1, R.later.βc_pos,
      R.later.βc_lt_γc, hγc0,
    R.later.γc_lt.trans_le (min_le_right _ _)⟩
  have h3 : C3 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      := ⟨h2, R.later.β₂_pos,
    (R.later.β₂_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le,
    R.later.β₂_lt_one_millionth.trans (by norm_num), R.later.hundred_div_β₂_lt_Δ,
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans R.later.Δ_gt.le⟩
  have h4 : C4 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' := ⟨h3, ⟨R.later.qe_pos,
    (R.later.qe_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _
        _)))).le,
    R.later.qe_lt_one, hε0, hε10.trans (by norm_num), R.later.μ_pos,
    (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le, hτ0,
    (R.later.τ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _
        _)))).le,
    Collapse.sqrt_lt_of_lt_sq_div hε0 hτ0.le hτε, (hε10.trans (by norm_num)).le, R.later.μ_lt_hundred_millionth.le⟩,
    R.later.s_pos, R.later.s_lt_one_millionth.trans (by norm_num), R.later.s_lt_b',
    R.later.s_lt_s',
    (R.later.b'_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _
        _)))).trans_eq
      (Collapse.posOr_eq (by positivity)),
    (R.later.s'_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _
        _)))).trans_eq
      (Collapse.posOr_eq (by positivity)),
    (R.later.b'_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _
        _)))).trans_eq
      (Collapse.posOr_eq (by positivity)),
    (R.later.s'_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _
        _)))).trans_eq
      (Collapse.posOr_eq (by positivity))⟩
  have hσlt := R.later.σcol_lt
  have h5 : C5 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ := ⟨h4,
      ⟨R.later.σcol_pos,
    (hσlt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le,
    (hσlt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))).le,
    (hσlt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))).le⟩,
    R.later.Λ_pos, by linarith only [R.later.regScale_two],
    by
      have h := R.later.regScale_L
      unfold Collapse.closedLongLength at h
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [h],
    (R.later.hundred_mul_Δ_mul_scale_lt.trans (by norm_num)).le,
    Collapse.c14_staged_budget hγc0 hε8000 hroot hΛγc hτ0.le hτγc,
    R.later.scale_lt_s'.trans_eq (by norm_num), R.later.hundred_mul_Δ_mul_scale_lt.le⟩
  have h6 : C6 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w := ⟨h5,
      R.later.w_pos,
    R.later.w_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    R.later.w_lt.trans_le (min_le_right _ _)⟩
  have hblt := R.later.b_lt
  have h7 : C7 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve := ⟨h6, ⟨R.later.b_pos,
    (hblt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq
      (Collapse.posOr_eq (by have := R.later.s_pos; positivity)),
    hblt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))),
    hblt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))),
    by
      have hb0 := R.later.b_pos
      have hb' : R.later.split.b < (100 * R.later.excl.Δ)⁻¹ := hb100.trans_eq (one_div _)
      exact (lt_inv_comm₀ (by positivity) hb0).mpr hb',
    hblt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))⟩,
    R.later.qs_pos, R.later.qs_le_hundredth, R.later.ve_pos⟩
  have h8 : C8 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ := ⟨h7, ⟨hβ2, hβ1 ▸ R.later.β₁_pos,
    hβ1 ▸ R.later.β₁_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
    hβ1 ▸ R.later.β₁_lt_β₂.trans (R.later.β₂_lt_one_millionth.trans (by norm_num)),
    hβ3 ▸ (R.later.β₃_lt.trans_le (min_le_right _ _)).le⟩,
    hβ1 ▸ R.later.β₁_lt_ζ, hζ10.trans (by norm_num), R.later.ε₀_pos⟩
  have h9 : C9 R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ := ⟨h8,
      ⟨R.later.T₀_pos,
    (le_max_right _ _).trans ((le_max_right _ _).trans R.later.T₀_ge)⟩,
    R.later.e₀_pos, R.later.e₀_lt_fortieth⟩
  have hCT : CT R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ R.later.Lmax
      R.cuspQuality := ⟨h9, R.later.Lmax_pos, R.cuspQuality_pos⟩
  have eER : ER R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ = εr R.later.circle.γ R.later.circle.βc R.later.circle.γc
      R.later.excl.β₂ R.later.excl.Δ R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ
      R.later.err.bd.τ R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol
      R.later.scale.Λ R.later.scale.w R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension
      R.later.split.β₁ R.later.excl) R.later.err.co.ζ R.later.err.co.ε₀ h8 := dite_eq_left h8
  have eDP : DP R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ = δ' R.later.circle.γ R.later.circle.βc R.later.circle.γc
      R.later.excl.β₂ R.later.excl.Δ R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ
      R.later.err.bd.τ R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol
      R.later.scale.Λ R.later.scale.w R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension
      R.later.split.β₁ R.later.excl) R.later.err.co.ζ R.later.err.co.ε₀ h8 := dite_eq_left h8
  have eLZ : LZ R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ = Λ' R.later.circle.γ R.later.circle.βc R.later.circle.γc
      R.later.excl.β₂ R.later.excl.Δ R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ
      R.later.err.bd.τ R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol
      R.later.scale.Λ R.later.scale.w R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension
      R.later.split.β₁ R.later.excl) R.later.err.co.ζ R.later.err.co.ε₀ h8 := dite_eq_left h8
  have eDD : DD R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ = δ R.later.circle.γ
      R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ R.later.err.co.qe
      R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s R.later.err.wk.b'
      R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w R.later.split.b
      R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.err.co.ζ
      R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ h9 := dite_eq_left h9
  have eV : R.later.split.V = V R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂
      R.later.excl.Δ R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ
      R.later.scale.w R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension
      R.later.split.β₁ R.later.excl) R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀
      R.later.err.co.e₀ h9 := R.later.V_eq.trans (dite_eq_left h9)
  have eTL : TL R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ R.later.Lmax
      R.cuspQuality = TLd R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂
      R.later.excl.Δ R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ
      R.later.scale.w R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension
      R.later.split.β₁ R.later.excl) R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀
      R.later.err.co.e₀ R.later.Lmax R.cuspQuality hCT :=
    dite_eq_left hCT
  simp only [Collapse.PartialBoundaryFamilyOnSeqWithDelta]
  refine ⟨eER ▸ hεr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8, eER ▸ hεr4 _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ h8, eER ▸ hεrcap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8,
    eDP ▸ hδ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8, eLZ ▸ hΛ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ h8, le_max_right _ _,
    eDD ▸ hδ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h9, eDD ▸ eDP ▸ hδδ' _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ h9, fun n hn => ?_⟩
  have hmT : TLd R.later.circle.γ R.later.circle.βc R.later.circle.γc R.later.excl.β₂ R.later.excl.Δ
      R.later.err.co.qe R.later.err.co.ε R.later.err.bd.μ R.later.err.bd.τ R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.σcol R.later.scale.Λ R.later.scale.w
      R.later.split.b R.later.err.co.qs R.later.err.co.ve (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.err.co.ζ R.later.err.co.ε₀ R.later.split.T₀ R.later.err.co.e₀ R.later.Lmax
      R.cuspQuality hCT ≤ n :=
    (le_of_eq eTL.symm).trans ((le_max_right _ _).trans (R.tail_ge.trans hn))
  have hOut := hTLd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCT n hmT
  rw [eER, eLZ, eDD, eV]
  exact hOut

theorem exists_boundary_sequence_supply (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ D : Collapse.BoundaryEarlyData, D.δStar ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K
          (Collapse.boundaryCounterexampleRatio D.δStar (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio D.δStar (n + 1)) ∧
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A
            (Collapse.boundaryCounterexampleRatio D.δStar (n + 1))) →
        ∃ P : Collapse.BoundaryOutputParameters D, ∀ U : Collapse.BoundaryThresholdsWithDetailedErrors D,
          Collapse.PartialBoundaryThresholdValidityWithCollarBounds K D U →
          ∃ T : Collapse.BoundaryThresholdsWithDetailedErrors D,
            Collapse.BoundaryStrategyRefinesWithVolume T (U.withV P.VF P.initial_time_le_volume_scale) ∧
            Collapse.PartialBoundaryThresholdValidityWithCollarBounds K D T ∧
            Collapse.PartialBoundaryFamilyWithOutputParameters K A W g B T P := by
  obtain ⟨δS, hδS, h⟩ := exists_boundary_sequence_realization_core K hK A hA
  refine ⟨δS, hδS, fun D hD W _ g B hs => ?_⟩
  obtain ⟨P, hP⟩ := h D hD W g B hs
  refine ⟨P, fun U hv => ?_⟩
  obtain ⟨T, hT, hF⟩ := hP U
  exact ⟨T, hT, hv.of_withV_refines hT, hF⟩

theorem exists_sourced_boundary_sequence_supply (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ (n + 1)) ∧
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ (n + 1))) →
        ∃ P : Collapse.BoundaryOutputParameters (Collapse.boundaryEarlyDataSrc K δ hδ),
        ∃ T : Collapse.BoundaryThresholdsWithDetailedErrors (Collapse.boundaryEarlyDataSrc K δ hδ),
          Collapse.PartialBoundaryThresholdValidityWithCollarBounds K (Collapse.boundaryEarlyDataSrc K δ hδ) T ∧
          Collapse.PartialBoundaryFamilyWithOutputParameters K A W g B T P := by
  obtain ⟨δS, hδS, h⟩ := exists_boundary_sequence_supply K hK A hA
  obtain ⟨δB, hδB, hsrc⟩ := Collapse.exists_sourced_boundaryEarlyData K
  refine ⟨min δS δB, lt_min hδS hδB, fun W _ g B hs => ?_⟩
  obtain ⟨P, hP⟩ := h (Collapse.boundaryEarlyDataSrc K _ (lt_min hδS hδB)) (min_le_left _ _) W g B hs
  obtain ⟨T, -, hv, hF⟩ := hP _ (hsrc _ (lt_min hδS hδB) (min_le_right _ _))
  exact ⟨P, T, hv, hF⟩

theorem exists_realized_boundaryRegister (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ (n + 1)) ∧
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ (n + 1))) →
        ∃ T : Collapse.BoundaryThresholdsWithDetailedErrors (Collapse.boundaryEarlyDataSrc K δ hδ),
          Collapse.PartialBoundaryThresholdValidityWithCollarBounds K (Collapse.boundaryEarlyDataSrc K δ hδ) T ∧
          ∃ R : Collapse.BoundaryRegisterWithRefinedErrors (Collapse.boundaryEarlyDataSrc K δ hδ) T, ∃ N : ℕ, R.tail ≤ N ∧
            ∀ n : ℕ, N ≤ n →
              ∃ Pk : Collapse.BoundaryCollarWithProductOrSeparation (W n) (g n) K A (Collapse.boundaryCounterexampleRatio δ (n + 1))
                (Collapse.cuspTolerance (Collapse.closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
                  R.cuspQuality), Pk.cusp = B n := by
  obtain ⟨δ, hδ, h⟩ := exists_sourced_boundary_sequence_supply K hK A hA
  refine ⟨δ, hδ, fun W _ g B hs => ?_⟩
  obtain ⟨P, T, hv, hF⟩ := h W g B hs
  obtain ⟨R⟩ := Collapse.exists_boundaryRegisterWithDetailedErrors _ T
  obtain ⟨N, hN, -, hn⟩ := hF.exists_tail R
  exact ⟨T, hv, R, N, hN, hn⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
