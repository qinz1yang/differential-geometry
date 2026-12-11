module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullbackOne
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

namespace SlimCentre

variable {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimCentre.fibre_standard_type (c : Collapse.SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hK : 5 ≤ K)
    (hΔ : 1 ≤ Δ) (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (Fin (Module.finrank ℝ E3 -
        Module.finrank ℝ ℝ) → ℝ) F),
      IsManifold 𝓘S ∞ F ∧ CompactSpace F ∧ ConnectedSpace F ∧
      (Nonempty (F ≃ₘ⟮𝓘S, 𝓡 2⟯ ClosureSphere.{0}) ∨ Nonempty (F ≃ₘ⟮𝓘S, torusModel⟯ Topology.Torus)) ∧
      ∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ ι : F → X, ContMDiff 𝓘S 𝓘(ℝ, E3) ∞ ι ∧
        Topology.IsEmbedding ι ∧ (∀ y, Injective (mfderiv 𝓘S 𝓘(ℝ, E3) ι y)) ∧
        range ι = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a} := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let P := c.zeroLevelChart
  let PM := c.model
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  let i₀ := P.fibreChartedSpace le_rfl (Collapse.SlimChart.zeroPoint hΔ0)
  obtain ⟨hman, -, hcpt, hconn, -, -⟩ :=
    P.smooth_fibre_type hΔ0 le_rfl (Collapse.SlimChart.zeroPoint hΔ0)
  obtain ⟨Q⟩ := Collapse.SlimProductModel.nonempty_slimSurfaceFactor_of_oriented_source hK hΔ PM oM
  have htype := P.toSlimChart.zero_fibre_standard_type.{0} hK hΔ PM Q
  refine ⟨_, _, i₀, hman, hcpt, hconn, htype, fun a ha => ?_⟩
  let a' : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
    ⟨a, DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr (by rw [Real.norm_eq_abs]; exact ha)⟩
  obtain ⟨ι, hsm, hemb, hinj, hrange⟩ := P.exists_embedding_fibre hΔ0 a'
  refine ⟨ι, hsm, hemb, hinj, ?_⟩
  rw [hrange]
  ext x
  have hr := hρ j
  constructor
  · rintro ⟨hx, hxa⟩
    refine ⟨?_, hxa⟩
    have h' : (ρ j)⁻¹ * @dist X mX.toDist x j < 10 ^ 6 * Δ := hx
    rw [inv_mul_lt_iff₀ hr] at h'
    change @dist X mX.toDist x j < 10 ^ 6 * Δ * ρ j
    linarith
  · rintro ⟨hx, hxa⟩
    refine ⟨?_, hxa⟩
    have h2 : (ρ j)⁻¹ * @dist X mX.toDist x j < 10 ^ 6 * Δ :=
      @DifferentialGeometry.Metric.inv_mul_dist_lt_of_mem_ball X mX ρ j x _ hr hx
    exact h2

end SlimCentre

variable {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem _root_.DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes.slim_fibre_standard_type
    (P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) {j : X} (hj : j ∈ P.slim.centres) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (Fin (Module.finrank ℝ E3 -
        Module.finrank ℝ ℝ) → ℝ) F),
      IsManifold 𝓘S ∞ F ∧ CompactSpace F ∧ ConnectedSpace F ∧
      (Nonempty (F ≃ₘ⟮𝓘S, 𝓡 2⟯ ClosureSphere.{0}) ∨ Nonempty (F ≃ₘ⟮𝓘S, torusModel⟯ Topology.Torus)) ∧
      ∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ ι : F → X, ContMDiff 𝓘S 𝓘(ℝ, E3) ∞ ι ∧
        Topology.IsEmbedding ι ∧ (∀ y, Injective (mfderiv 𝓘S 𝓘(ℝ, E3) ι y)) ∧
        range ι = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ (P.slim.centre j hj).coord x = a} :=
  (P.slim.centre j hj).fibre_standard_type hK hΔ oM

theorem _root_.DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes.slim_level_standard_embedding
    (P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) {j : X} (hj : j ∈ P.slim.centres) :
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ f : ClosureSphere.{0} → X,
      IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ (P.slim.centre j hj).coord x = a}) ∨
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ f : Topology.Torus → X,
      IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ (P.slim.centre j hj).coord x = a}) := by
  obtain ⟨F, tF, cF, hF, -, -, htype, hemb⟩ := P.slim_fibre_standard_type hK hΔ hj
  rcases htype with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · refine Or.inl fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
