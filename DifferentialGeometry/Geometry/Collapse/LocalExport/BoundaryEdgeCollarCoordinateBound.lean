module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBoundConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Final

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithRankBoundOn.edgeB_collar_circle_of_coord_bound
    (F : LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ) (hΔ : 1 ≤ Δ)
    {j : X} (hj : j ∈ F.edgeB.centres) {x : X} (hx : dist x j < 100 * Δ * ρ j)
    (hη : let c := F.edgeB.chart j hj
      let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : CompleteSpace X :=
        (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
      |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F.edgeB.smoothing x / ρ x) (hF2 : F.edgeB.smoothing x / ρ x ≤ 10 * Δ) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 ∧ x ∈ U₁ ∧
      ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
        dist x a < 2 * ρ a ∧
        (let c := F.circle.chart a ha
         letI := mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))
         ‖c.coord x‖ < 2 * (1 + γ)) :=
  F.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_collar_circle h3βc hβ2 hγ hΔ hj hx hη hF1 hF2
    (F.edgeB_collar_no_three hj hx)

end Final

end DifferentialGeometry.Geometry.Collapse
