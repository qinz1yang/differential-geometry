module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithSlimApproximationAndZeroShellSplitting

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

structure LocalChartFamilyWithZeroCurvatureAndEdgeSections (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    extends
      LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        vs ζ Λz
    where
  zero_curvature : ∀ c (hc : c ∈ zero.centres), ∀ y ∈ ball c (400 * (zero.zero c hc).radius),
    SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * ((zero.zero c hc).radius)⁻¹ ^ 2))
  edge_section : ∀ j (hj : j ∈ edge.centres),
    let c := edge.chart j hj
    let Fs := edge.smoothing
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → X, Continuous sec ∧
      ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), c.coord (sec a) = a ∧
        Fs (sec a) / ρ j / (ρ (sec a) / ρ j) < Δ / 100 ∧ dist (sec a) j < 10 * Δ

end DifferentialGeometry.Geometry.Collapse

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

structure LocalChartFamilyWithWeakEdgeDensity (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    extends
      LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        vs ζ Λz
    where
  weak_edge_density : ∀ p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1,
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∀ q : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s' →
      dist q p < 10 * Δ * ρ p →
      ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
        dist q a < ρ a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem LocalChartFamilyWithWeakEdgeDensity.weak_edge_centre
    (P : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    {p : X} (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q : X} (hq : @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s')
    (hqp : dist q p < 10 * Δ * ρ p) :
    ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
      dist q a < ρ a ∧ ∃ j ∈ P.edge.centres, dist a j < Δ * ρ j ∧ dist q j < (Δ + 2) * ρ j := by
  obtain ⟨a, ha, hqa⟩ := P.weak_edge_density p hp hns q hq hqp
  obtain ⟨j, hj, haj⟩ := P.edge.covers_strong a ha
  refine ⟨a, ha, hqa, j, hj, haj, ?_⟩
  have hlip := P.lipschitz_scale.dist_le_mul a j
  rw [Real.dist_eq, Real.coe_toNNReal _ hΛ] at hlip
  have hρj := hρ j
  have hΛΔ : Λ * Δ ≤ 1 := by nlinarith
  have hρa : ρ a ≤ 2 * ρ j := by
    have h1 := (abs_le.mp hlip).2
    have h2 : Λ * dist a j ≤ Λ * (Δ * ρ j) := mul_le_mul_of_nonneg_left haj.le hΛ
    have h3 : (Λ * Δ) * ρ j ≤ 1 * ρ j := mul_le_mul_of_nonneg_right hΛΔ hρj.le
    nlinarith
  calc dist q j ≤ dist q a + dist a j := dist_triangle _ _ _
    _ < ρ a + Δ * ρ j := add_lt_add hqa haj
    _ ≤ (Δ + 2) * ρ j := by nlinarith

theorem LocalChartFamilyWithWeakEdgeDensity.weak_edge_centre_two
    (P : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hΔ : 2 ≤ Δ)
    {p : X} (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q : X} (hq : @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s')
    (hqp : dist q p < 10 * Δ * ρ p) :
    ∃ j ∈ P.edge.centres, dist q j < 2 * Δ * ρ j := by
  obtain ⟨-, -, -, j, hj, -, hqj⟩ := P.weak_edge_centre hΛ hΔΛ hp hns hq hqp
  refine ⟨j, hj, hqj.trans_le ?_⟩
  have hρj := hρ j
  nlinarith

end DifferentialGeometry.Geometry.Collapse

end

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem LocalChartFamilyWithWeakEdgeDensity.replacement_centre
    (P : LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hΔ : 2 ≤ Δ)
    {i : X} (hi : i ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q' : X} (hq' : @isEdgePoint.{0, 0} X (mX.rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s')
    (hq'i : dist q' i < 41 / 10 * Δ * ρ i) :
    ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
      dist q' a < ρ a ∧ ∃ j ∈ P.edge.centres, dist a j < Δ * ρ j ∧
        dist q' j < (Δ + 2) * ρ j ∧ dist q' j < 2 * Δ * ρ j := by
  have hρi := hρ i
  have h10 : dist q' i < 10 * Δ * ρ i := by
    have := mul_pos (by linarith : (0 : ℝ) < Δ) hρi
    linarith
  obtain ⟨a, ha, hq'a, j, hj, haj, hq'j⟩ := P.weak_edge_centre hΛ hΔΛ hi hns hq' h10
  refine ⟨a, ha, hq'a, j, hj, haj, hq'j, hq'j.trans_le ?_⟩
  have hρj := hρ j
  nlinarith

end DifferentialGeometry.Geometry.Collapse

end
