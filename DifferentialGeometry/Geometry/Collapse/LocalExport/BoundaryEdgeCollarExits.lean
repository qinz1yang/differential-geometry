module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBoundConsequences
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarConorm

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edgeB_collar_centres_no_euclideanSplitting
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {j : X} (hj : j ∈ F.edgeB.centres) :
    j ∈ Ue₁ ∧ ∀ x, dist x j < 100 * Δ * ρ j → x ∈ U₁ ∧
      ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3 (β 3) := by
  refine ⟨F.edgeB.centres_subset hj, fun x hx => ?_⟩
  have hd := dist_nonneg (x := x) (y := j)
  exact F.toLocalChartFamilyWithRankBoundOn.edgeB_domain_no_three j hj x (by linarith)

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edgeB_collar_twoStratum
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1)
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
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 :=
  F.edgeB.collar_two_stratum h3βc hβ2 hj hx hη hF1 hF2
    ((F.edgeB_collar_centres_no_euclideanSplitting hj).2 x hx).2

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edgeB_collar_coveredByCircle
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ)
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
    x ∈ U₁ ∧ ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
      dist x a < 2 * ρ a ∧
      (let c := F.circle.chart a ha
       letI := mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))
       ‖c.coord x‖ < 2 * (1 + γ)) ∧ F.circle.cutoff a x = 1 := by
  have hxU := ((F.edgeB_collar_centres_no_euclideanSplitting hj).2 x hx).1
  have h2 := F.edgeB_collar_twoStratum h3βc hβ2 hj hx hη hF1 hF2
  obtain ⟨a, ha, hsub, hxa, hc⟩ := F.toLocalChartFamilyWithZeroModelsOn.circle_chart_of_two hγ hxU h2
  exact ⟨hxU, a, ha, hsub, hxa, hc, F.circle.plateau a ha x (mem_ball.mpr hxa)⟩

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edgeB_collar_band_twoStratum
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hΔ : 1 ≤ Δ) {h : ℝ}
    (hh : h ≤ 1 / 1000) {j : X} (hj : j ∈ F.edgeB.centres) {x : X}
    (hx : dist x j < 100 * Δ * ρ j)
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
      |c.coord x| < 401 / 100 * Δ)
    (ht : |F.edgeB.smoothing x / ρ x - 4 * Δ| < h) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 := by
  obtain ⟨hη', hF1, hF2⟩ := band_mem_band hΔ hh hη ht
  exact F.edgeB_collar_twoStratum h3βc hβ2 hj hx hη' hF1 hF2

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edgeB_collar_band_coveredByCircle
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ)
    (hΔ : 1 ≤ Δ) {h : ℝ} (hh : h ≤ 1 / 1000) {j : X} (hj : j ∈ F.edgeB.centres) {x : X}
    (hx : dist x j < 100 * Δ * ρ j)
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
      |c.coord x| < 401 / 100 * Δ)
    (ht : |F.edgeB.smoothing x / ρ x - 4 * Δ| < h) :
    x ∈ U₁ ∧ ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
      dist x a < 2 * ρ a ∧
      (let c := F.circle.chart a ha
       letI := mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))
       ‖c.coord x‖ < 2 * (1 + γ)) ∧ F.circle.cutoff a x = 1 := by
  obtain ⟨hη', hF1, hF2⟩ := band_mem_band hΔ hh hη ht
  exact F.edgeB_collar_coveredByCircle h3βc hβ2 hγ hj hx hη' hF1 hF2

end DifferentialGeometry.Geometry.Collapse
