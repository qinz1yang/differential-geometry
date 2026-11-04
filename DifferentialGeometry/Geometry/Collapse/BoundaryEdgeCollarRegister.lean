module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStaticRegister
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarExits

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

theorem BoundaryStaticRegister.collar_side_conditions {D : BoundaryEarlyData} {T : BoundaryStaticThresholds D}
    (R : BoundaryStaticRegister D T) :
    3 * R.later.circle.βc ≤ R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧ 0 ≤ R.later.circle.γ ∧
      1 ≤ R.later.excl.Δ := by
  refine ⟨R.later.three_mul_βc_le_β₂, ?_, R.later.γ_pos.le, ?_⟩
  · have := R.later.β₂_lt_audit
    linarith
  · have := R.later.hundred_lt_Δ
    linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc Lmax τ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
  {D : BoundaryEarlyData} {Tb : BoundaryStaticThresholds D}

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edge_b_collar_two_stratum (R : BoundaryStaticRegister D Tb)
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β R.later.excl.Δ σs K σc μ b s b' s' ε γc
      R.later.circle.βc Lmax τ R.later.circle.γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hβ : β 2 = R.later.excl.β₂) {j : X} (hj : j ∈ F.edgeB.centres) {x : X}
    (hx : dist x j < 100 * R.later.excl.Δ * ρ j)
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
      |c.coord x| ≤ 10 * R.later.excl.Δ)
    (hF1 : R.later.excl.Δ / 10 ≤ F.edgeB.smoothing x / ρ x)
    (hF2 : F.edgeB.smoothing x / ρ x ≤ 10 * R.later.excl.Δ) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 := by
  obtain ⟨h3, hβ2, -, -⟩ := R.collar_side_conditions
  rw [← hβ] at h3 hβ2
  exact F.edgeB_collar_twoStratum h3 hβ2 hj hx hη hF1 hF2

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edge_b_collar_covered_by_circle (R : BoundaryStaticRegister D Tb)
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β R.later.excl.Δ σs K σc μ b s b' s' ε γc
      R.later.circle.βc Lmax τ R.later.circle.γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hβ : β 2 = R.later.excl.β₂) {j : X} (hj : j ∈ F.edgeB.centres) {x : X}
    (hx : dist x j < 100 * R.later.excl.Δ * ρ j)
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
      |c.coord x| ≤ 10 * R.later.excl.Δ)
    (hF1 : R.later.excl.Δ / 10 ≤ F.edgeB.smoothing x / ρ x)
    (hF2 : F.edgeB.smoothing x / ρ x ≤ 10 * R.later.excl.Δ) :
    x ∈ U₁ ∧ ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
      dist x a < 2 * ρ a ∧
      (let c := F.circle.chart a ha
       letI := mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))
       ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) ∧ F.circle.cutoff a x = 1 := by
  obtain ⟨h3, hβ2, hγ, -⟩ := R.collar_side_conditions
  rw [← hβ] at h3 hβ2
  exact F.edgeB_collar_coveredByCircle h3 hβ2 hγ hj hx hη hF1 hF2

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.edge_b_band_covered_by_circle (R : BoundaryStaticRegister D Tb)
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β R.later.excl.Δ σs K σc μ b s b' s' ε γc
      R.later.circle.βc Lmax τ R.later.circle.γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hβ : β 2 = R.later.excl.β₂) {h : ℝ} (hh : h ≤ 1 / 1000) {j : X}
    (hj : j ∈ F.edgeB.centres) {x : X} (hx : dist x j < 100 * R.later.excl.Δ * ρ j)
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
      |c.coord x| < 401 / 100 * R.later.excl.Δ)
    (ht : |F.edgeB.smoothing x / ρ x - 4 * R.later.excl.Δ| < h) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 ∧ x ∈ U₁ ∧
      ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
      dist x a < 2 * ρ a ∧
      (let c := F.circle.chart a ha
       letI := mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))
       ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) ∧ F.circle.cutoff a x = 1 := by
  obtain ⟨h3, hβ2, hγ, hΔ⟩ := R.collar_side_conditions
  rw [← hβ] at h3 hβ2
  exact ⟨F.edgeB_collar_band_twoStratum h3 hβ2 hΔ hh hj hx hη ht,
    F.edgeB_collar_band_coveredByCircle h3 hβ2 hγ hΔ hh hj hx hη ht⟩

theorem exists_boundary_static_register_edge_b_collar (D : BoundaryEarlyData)
    (Tb : BoundaryStaticThresholds D) :
    ∃ R : BoundaryStaticRegister D Tb,
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc Lmax τ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β R.later.excl.Δ σs K σc μ b s b' s' ε γc
          R.later.circle.βc Lmax τ R.later.circle.γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM),
        β 2 = R.later.excl.β₂ → ∀ j (hj : j ∈ F.edgeB.centres), j ∈ Ue₁ ∧
          ∀ x, dist x j < 100 * R.later.excl.Δ * ρ j → x ∈ U₁ ∧
            ((let c := F.edgeB.chart j hj
              let hMc : CompleteSpace X := ‹CompleteSpace X›
              letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
              letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
              letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
                Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
              letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
                radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
              letI : CompleteSpace X :=
                (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
              |c.coord x| ≤ 10 * R.later.excl.Δ) →
            R.later.excl.Δ / 10 ≤ F.edgeB.smoothing x / ρ x →
            F.edgeB.smoothing x / ρ x ≤ 10 * R.later.excl.Δ →
            x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 ∧
              ∃ a ∈ F.circle.centres, dist x a < 2 * ρ a ∧ F.circle.cutoff a x = 1) := by
  obtain ⟨R⟩ := exists_boundary_static_register D Tb
  refine ⟨R, ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc Lmax τ δ εr e T V vs ζ
    Λz U₁ U₂ Ue₁ Ue₂ oM F hβ j hj
  have hEligible := F.edgeB_collar_centres_no_euclideanSplitting hj
  refine ⟨hEligible.1, ?_⟩
  intro x hx
  refine ⟨(hEligible.2 x hx).1, ?_⟩
  intro hη hF1 hF2
  have hTwo := F.edge_b_collar_two_stratum R hβ hj hx hη hF1 hF2
  have hCircle := F.edge_b_collar_covered_by_circle R hβ hj hx hη hF1 hF2
  obtain ⟨a, ha, hCover⟩ := hCircle.2
  exact ⟨hTwo, a, ha, hCover.2.1, hCover.2.2.2⟩

end DifferentialGeometry.Geometry.Collapse
