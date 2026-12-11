module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeConstantComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimDerivative
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X]
  {Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}

local instance instMetricSpaceNBoundaryPortSlimConstantComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNBoundaryPortSlimConstantComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCBoundaryPortSlimConstantComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem slim_chart_coordinate_comparison_of_scaled
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.slim.centres) {x x' : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hx' : x' ∈ ball j (10 ^ 6 * Δ / σs * ρ j)) (hd : 10 ^ 6 * Δ * ρ j < dist x x')
    (w₀ : TangentSpace 𝓘(ℝ, E3) x) (hw₀ : g.inner x w₀ w₀ = 1)
    (hgeo : ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x (R • w₀) (dist x x') = x') :
    |ρ j * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hj).coord x w₀ -
      ρ j / dist x x' * (slimRawCoord L j x' - slimRawCoord L j x)| < σs := by
  have hrj := hρ j
  have hgj := hgeo (ρ j) hrj
  have hxR : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  have hx'R : (ρ j)⁻¹ * dist x' j < 10 ^ 6 * Δ / σs := inv_mul_dist_lt_of_mem_ball hrj hx'
  have hdR : 10 ^ 6 * Δ < (ρ j)⁻¹ * dist x x' := by
    rw [lt_inv_mul_iff₀ hrj]
    linarith
  have hunit : (scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).inner x (ρ j • w₀)
      (ρ j • w₀) = 1 := by
    rw [scaleMetric_inner, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
    field_simp
  rw [slimRawCoord_eq_of_mem_centres L hj, slimRawCoord_eq_of_mem_centres L hj]
  have he : ∀ a : ℝ, a / ((ρ j)⁻¹ * dist x x') = ρ j / dist x x' * a := fun a => by
    field_simp
  have hlin : mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hj).coord x (ρ j • w₀) =
      ρ j * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hj).coord x w₀ := by
    rw [map_smul, smul_eq_mul]
  let S := L.slim.centre j hj
  let _ := S.instZ
  have hT : |mvfderiv 𝓘(ℝ, E3) S.coord x (ρ j • w₀) -
      ((@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ S.split
        x').fst -
        (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ S.split
          x).fst) / ((ρ j)⁻¹ * @dist X mX.toDist x x')| < σs := by
    let P := S.zeroLevelChart
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)
    let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hrj)
    let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).toContinuousRiemannianMetric)
    let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hrj)
    let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hrj)).mpr hMc
    have hxB : x ∈ ball j (10 ^ 6 * Δ) := hxR
    have hx'B : x' ∈ ball j (10 ^ 6 * Δ / σs) := hx'R
    have hdB : 10 ^ 6 * Δ < dist x x' := hdR
    exact P.test x hxB x' hx'B hdB (ρ j • w₀) hunit hgj
  rw [hlin, he] at hT
  exact hT

theorem slim_comparison_slim_lift (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ L.slim.centres) {x : X} {Rx t : ℝ} (hx : dist x j < Rx * ρ j)
    (ht : 0 ≤ t) (hroom : Rx + t + 2 * β 1 ≤ (β 1)⁻¹) :
    ∃ y, |(ρ j)⁻¹ * dist x y - t| ≤ 3 * β 1 ∧
      |slimRawCoord L j y - slimRawCoord L j x - t| < 2 * β 1 ∧
        (ρ j)⁻¹ * dist y j < Rx + t + 4 * β 1 := by
  have hrj := hρ j
  let Sj := L.slim.centre j hj
  let _ := Sj.instZ
  obtain ⟨f', hf'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split Sj.split
  have hxR : @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist x j < Rx := by
    rw [MetricSpace.rescale_dist, inv_mul_lt_iff₀ hrj]
    linarith
  have hξ : ‖(EuclideanSpace.single 0 1 : ℝ¹)‖ = 1 := by simp
  obtain ⟨y, -, h1, h2, h3⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_unit_product_lift X Sj.Z (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj))
    Sj.instZ 1 j Sj.z (β 1) f' x Rx t hxR _ hξ ht hroom
  rw [MetricSpace.rescale_dist] at h1 h3
  refine ⟨y, h1, ?_, h3⟩
  have hy : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ Sj.split
      y).fst = slimRawCoord L j y := (slimRawCoord_eq_of_mem_centres L hj y).symm
  have hx' : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ Sj.split
      x).fst = slimRawCoord L j x := (slimRawCoord_eq_of_mem_centres L hj x).symm
  rw [hf' y, hf' x, hy, hx'] at h2
  have he : EuclideanSpace.single (0 : Fin 1) (slimRawCoord L j y) -
      EuclideanSpace.single 0 (slimRawCoord L j x) - t • EuclideanSpace.single 0 (1 : ℝ) =
      EuclideanSpace.single 0 (slimRawCoord L j y - slimRawCoord L j x - t) := by
    ext k
    fin_cases k
    simp
  rw [he, PiLp.norm_single, Real.norm_eq_abs] at h2
  exact h2

theorem abs_slimRawCoord_sub_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.slim.centres) {y z : X} (hy : (ρ j)⁻¹ * dist y j < (β 1)⁻¹)
    (hz : (ρ j)⁻¹ * dist z j < (β 1)⁻¹) :
    |slimRawCoord L j y - slimRawCoord L j z| ≤ (ρ j)⁻¹ * dist y z + β 1 := by
  have hrj := hρ j
  let Sj := L.slim.centre j hj
  let _ := Sj.instZ
  have hyB : y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toPseudoMetricSpace j (β 1)⁻¹ := by
    change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist y j < (β 1)⁻¹
    rw [MetricSpace.rescale_dist]; exact hy
  have hzB : z ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toPseudoMetricSpace j (β 1)⁻¹ := by
    change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist z j < (β 1)⁻¹
    rw [MetricSpace.rescale_dist]; exact hz
  have hd := @KleinerLottApprox.distortion X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _
    Sj.split y hyB z hzB
  rw [MetricSpace.rescale_dist] at hd
  have hfst := WithLp.dist_fst_le (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹
    (inv_pos.mpr hrj)) _ _ _ _ Sj.split y) (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹
    (inv_pos.mpr hrj)) _ _ _ _ Sj.split z)
  rw [Real.dist_eq, ← slimRawCoord_eq_of_mem_centres L hj y, ← slimRawCoord_eq_of_mem_centres L hj z] at hfst
  linarith [(abs_le.mp hd).2]

theorem slim_coord_mvfderiv_lower_bound
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.slim.centres) {x y : X} (hxL : x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hyL : y ∈ ball j (10 ^ 6 * Δ / σs * ρ j)) (hΔ : 1 ≤ Δ) (hbpos : 0 < β 1)
    (hb1 : β 1 ≤ 1 / 1000)
    (hD1 : (10 * (10 ^ 6 * Δ) - 3 * β 1) * ρ j ≤ dist x y)
    (hD2 : dist x y ≤ (10 * (10 ^ 6 * Δ) + 3 * β 1) * ρ j)
    (hlift : |slimRawCoord L j y - slimRawCoord L j x - 10 * (10 ^ 6 * Δ)| < 2 * β 1)
    (w₀ : TangentSpace 𝓘(ℝ, E3) x) (hw₀ : g.inner x w₀ w₀ = 1)
    (hgy : ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x (R • w₀) (dist x y) = y) :
    1 - (σs + β 1) ≤ ρ j * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hj).coord x w₀ := by
  have hrj := hρ j
  have hDpos : 0 < dist x y := lt_of_lt_of_le
    (mul_pos (by linarith only [hΔ, hb1]) hrj) hD1
  have hT := slim_chart_coordinate_comparison_of_scaled L hj hxL hyL (by nlinarith only [hD1, hΔ, hb1, hrj]) w₀ hw₀ hgy
  have hq : 1 / (10 * (10 ^ 6 * Δ) + 3 * β 1) ≤ ρ j / dist x y := by
    rw [div_le_div_iff₀ (by positivity) hDpos]
    linarith only [hD2]
  exact long_test_scalar (by nlinarith) hbpos.le hb1 hq
    (by linarith [(abs_lt.mp hlift).1]) hT

theorem circleCoord_mvfderiv_lower_bound_of_slim_alignment
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.slim.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x y z : X} (hx : x ∈ ball i (10 * ρ i))
    (hxjd : dist x j < (91 / 100 * (10 ^ 6 * Δ) + 4 * 10) * ρ j) (hΔ : 1 ≤ Δ)
    (hbinv : 100 * (10 ^ 6 * Δ) ≤ (β 1)⁻¹) (hb0 : 0 ≤ β 1) (hb1 : β 1 ≤ 1 / 1000)
    (hdxy : |(ρ j)⁻¹ * dist x y - 10 * (10 ^ 6 * Δ)| ≤ 3 * β 1)
    (hyj : (ρ j)⁻¹ * dist y j < 91 / 100 * (10 ^ 6 * Δ) + 4 * 10 + 10 * (10 ^ 6 * Δ) + 4 * β 1)
    (hlift : |slimRawCoord P j y - slimRawCoord P j x -
      10 * (10 ^ 6 * Δ)| < 2 * β 1)
    (hxz : dist x z = 400 * ρ i) (hzy : dist z y = dist x y - 400 * ρ i)
    (w₀ : TangentSpace 𝓘(ℝ, E3) x) (hw₀ : g.inner x w₀ w₀ = 1)
    (hgz : ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x (R • w₀) (dist x z) = z)
    {E₀ : ℝ} (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ∀ z, dist z i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j i)‖ < E₀) :
    1 - (γ + E₀ + β 1) ≤
      A (ρ i • mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w₀) 0 := by
  have hri := hρ i
  have hrj := hρ j
  obtain ⟨hs1, hs2⟩ := hs
  have hrj2 : 99 / 100 * ρ i < ρ j := by rwa [lt_div_iff₀ hri] at hs1
  have hxi : dist x i < 10 * ρ i := mem_ball.mp hx
  have hxi2 : x ∈ ball i (200 * ρ i) := by rw [mem_ball]; linarith only [hxi, hri]
  have hzi : dist z i < 410 * ρ i := by
    have := dist_triangle z x i
    rw [dist_comm z x] at this
    linarith only [this, hxz, hxi]
  have hzi2 : z ∈ ball i (201 * 10000 * ρ i) := by rw [mem_ball]; linarith only [hzi, hri]
  have hT := circle_test_at_scale P hi hxi2 hzi2 (by linarith only [hxz, hri]) w₀ hw₀ hgz
  rw [hxz] at hT
  have hq4 : ρ i / (400 * ρ i) = 1 / 400 := by field_simp
  rw [hq4] at hT
  have hyjb : (ρ j)⁻¹ * dist y j < (β 1)⁻¹ := by linarith only [hyj, hbinv, hΔ, hb1]
  have hzjb : (ρ j)⁻¹ * dist z j < (β 1)⁻¹ := by
    have h1 := dist_triangle z x j
    rw [dist_comm z x] at h1
    have h2 : dist z j < ρ j * (500 + 91 / 100 * (10 ^ 6 * Δ)) := by nlinarith only [h1, hxz, hxjd, hrj2, hri, hrj]
    have := (inv_mul_lt_iff₀ hrj).mpr h2
    linarith only [this, hbinv, hΔ]
  have hco := abs_slimRawCoord_sub_le P hj hyjb hzjb
  rw [dist_comm y z, hzy] at hco
  have h4 : (ρ j)⁻¹ * (400 * ρ i) = 400 * (ρ i / ρ j) := by field_simp
  have hdd : (ρ j)⁻¹ * (dist x y - 400 * ρ i) ≤
      10 * (10 ^ 6 * Δ) + 3 * β 1 - 400 * (ρ i / ρ j) := by
    rw [mul_sub, h4]
    linarith only [(abs_le.mp hdxy).2]
  have hgz' : 400 * (ρ i / ρ j) - 6 * β 1 ≤
      slimRawCoord P j z - slimRawCoord P j x := by
    linarith only [(abs_lt.mp hlift).1, (abs_le.mp hco).2, hdd]
  have hs0 : 0 ≤ ρ j / ρ i := (div_pos hrj hri).le
  have h5 : (ρ j / ρ i) * (400 * (ρ i / ρ j)) = 400 := by field_simp
  have hgain : 400 - 6 * (ρ j / ρ i) * β 1 ≤ (ρ j / ρ i) *
      (slimRawCoord P j z - slimRawCoord P j x) := by
    have := mul_le_mul_of_nonneg_left hgz' hs0
    rw [mul_sub, h5] at this
    linarith only [this]
  have hR := rank_one_reference_side A hA (hTR z (by linarith only [hzi, hri])) (hTR x (by linarith only [hxi, hri])) hgain hT
  have hsb : 6 * (ρ j / ρ i) * β 1 ≤ 400 * β 1 := by
    have : ρ j / ρ i ≤ 101 / 100 := hs2.le
    nlinarith only [this, hb0]
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; positivity)
    exact (norm_nonneg _).trans this.le
  have h6 : 1 - β 1 - E₀ ≤ (400 - 6 * (ρ j / ρ i) * β 1 - 2 * E₀) / 400 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hsb, hE0]
  linarith only [hR, h6]

theorem exists_unit_vector_slim_and_circle_lower_bound
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.slim.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x : X} (hx : x ∈ ball i (10 * ρ i))
    (hxj : x ∈ ball j ((91 / 100 * (10 ^ 6 * Δ) + 4 * 10) * ρ j)) (hΔ : 1 ≤ Δ)
    (hσs : 0 < σs) (hσs12 : σs ≤ 1 / 12) (hb : β 1 ≤ 1 / (100 * (10 ^ 6 * Δ)))
    {E₀ : ℝ} (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ∀ z, dist z i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j i)‖ < E₀) :
    ∃ w₀ : TangentSpace 𝓘(ℝ, E3) x, g.inner x w₀ w₀ = 1 ∧
      1 - (γ + σs + E₀ + β 1) ≤ ρ j * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w₀ ∧
      1 - (γ + σs + E₀ + β 1) ≤
        A (ρ i • mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w₀) 0 := by
  have hri := hρ i
  have hrj := hρ j
  have hrj2 : 99 / 100 * ρ i < ρ j := by have := hs.1; rwa [lt_div_iff₀ hri] at this
  have hγ0 := circle_adaptation_error_nonneg P hi
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; positivity)
    exact (norm_nonneg _).trans this.le
  have hbpos : 0 < β 1 := by
    let Sj := P.slim.centre j hj
    let _ := Sj.instZ
    exact @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ Sj.split
  have hΔ0 : 0 < Δ := by linarith
  set Lr : ℝ := 10 ^ 6 * Δ with hLr
  have hL : 1000000 ≤ Lr := by rw [hLr]; linarith
  have hbinv : 100 * Lr ≤ (β 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hbpos]
    rwa [one_div] at hb
  have hb1 : β 1 ≤ 1 / 1000 := hb.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hxjd : dist x j < (91 / 100 * Lr + 4 * 10) * ρ j := mem_ball.mp hxj
  obtain ⟨y, hdxy, hlift, hyj⟩ := slim_comparison_slim_lift P hj (t := 10 * Lr) hxjd
    (by positivity) (by linarith)
  have hD1 : (10 * Lr - 3 * β 1) * ρ j ≤ dist x y := by
    have h' : 10 * Lr - 3 * β 1 ≤ (ρ j)⁻¹ * dist x y := by linarith [(abs_le.mp hdxy).1]
    have := (le_inv_mul_iff₀ hrj).mp h'
    linarith
  have hD2 : dist x y ≤ (10 * Lr + 3 * β 1) * ρ j := by
    have h' : (ρ j)⁻¹ * dist x y ≤ 10 * Lr + 3 * β 1 := by linarith [(abs_le.mp hdxy).2]
    have := (inv_mul_le_iff₀ hrj).mp h'
    linarith
  have hDpos : 0 < dist x y := lt_of_lt_of_le (by nlinarith) hD1
  have hxy : x ≠ y := fun h => by rw [h, dist_self] at hDpos; exact lt_irrefl _ hDpos
  have h400 : 400 * ρ i ≤ dist x y := by nlinarith
  obtain ⟨w₀, hw₀, hseg⟩ := exists_unit_speed_minimizing_segment_rescaled g hmetric hxy
  obtain ⟨z, hxz, hzy, hgz⟩ := hseg (400 * ρ i) (by positivity) h400
  obtain ⟨y', -, hy'y, hgy⟩ := hseg (dist x y) dist_nonneg le_rfl
  have hyy : y' = y := dist_le_zero.mp (by linarith)
  rw [hyy] at hgy
  have hxL : x ∈ ball j (Lr * ρ j) := by rw [mem_ball]; nlinarith
  have hyL : y ∈ ball j (Lr / σs * ρ j) := by
    rw [mem_ball]
    have h12 : 12 * Lr ≤ Lr / σs := by
      rw [le_div_iff₀ hσs]
      nlinarith
    have h' : (ρ j)⁻¹ * dist y j < Lr / σs := by linarith
    have := (inv_mul_lt_iff₀ hrj).mp h'
    linarith
  have hown := slim_coord_mvfderiv_lower_bound P hj hxL hyL hΔ hbpos hb1 hD1 hD2 hlift w₀
    hw₀ hgy
  have href := circleCoord_mvfderiv_lower_bound_of_slim_alignment P hi hj hs hx hxjd hΔ hbinv hbpos.le hb1 hdxy hyj
      hlift hxz
    hzy w₀ hw₀ hgz A hA hTR
  exact ⟨w₀, hw₀, by linarith, by linarith⟩

theorem slim_chart_derivative_comparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.slim.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x : X} (hx : x ∈ ball i (10 * ρ i))
    (hxj : x ∈ ball j ((91 / 100 * (10 ^ 6 * Δ) + 4 * 10) * ρ j)) (hΔ : 1 ≤ Δ)
    (hσs : 0 < σs) (hσs12 : σs ≤ 1 / 12) (hb : β 1 ≤ 1 / (100 * (10 ^ 6 * Δ)))
    {E₀ : ℝ} (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ∀ z, dist z i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P j i)‖ < E₀)
    (w : TangentSpace 𝓘(ℝ, E3) x) :
    ‖(ρ j / ρ i) • EuclideanSpace.single 0
          (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
        A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
      2 * Real.sqrt (4 * (γ + σs + E₀ + β 1) + (γ + σs + E₀ + β 1) ^ 2) *
        Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hrj := hρ j
  let _ := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr hri)
  have hnorm : ∀ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ = Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) :=
    norm_tangent_radialScaled g hri x
  have hγ0 := circle_adaptation_error_nonneg P hi
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; positivity)
    exact (norm_nonneg _).trans this.le
  have hbpos : 0 < β 1 := by
    let Sj := P.slim.centre j hj
    let _ := Sj.instZ
    exact @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ Sj.split
  set ε' := γ + σs + E₀ + β 1 with hε'
  have hε0 : 0 ≤ ε' := by positivity
  have hxi : x ∈ ball i (200 * ρ i) := by
    rw [mem_ball]; have := mem_ball.mp hx; linarith
  have hxL : x ∈ ball j (10 ^ 6 * Δ * ρ j) := by
    rw [mem_ball]; have := mem_ball.mp hxj; nlinarith
  set f : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ¹ := (ρ j / ρ i) •
    (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) with hfdef
  set gg : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ² :=
    mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x with hgdef
  have hfv : ∀ v, f v = (ρ j / ρ i) • EuclideanSpace.single 0
      (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x v) := fun v => by
    rw [hfdef, smul_apply, EuclideanSpace.smulRight_single_apply]
  have hlipd : ∀ v, |mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x v| ≤
      (1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x v v) := fun v =>
    (P.slim.centre j hj).abs_mvfderiv_le hσs.le hxL v
  have hrows : ∀ a : Fin 1, ‖(EuclideanSpace.proj a : StrongDual ℝ ℝ¹).comp f‖ ≤ 1 + ε' := by
    intro a
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hfa : ((EuclideanSpace.proj a : StrongDual ℝ ℝ¹).comp f) v =
        (ρ j / ρ i) * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x v := by
      fin_cases a
      change (f v) 0 = _
      rw [hfv]
      simp
    rw [hfa, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hrj hri), hnorm v]
    have hsq : (ρ j / ρ i) * ((1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x v v)) =
        (1 + σs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hri).le]
      field_simp
    have hv0 := Real.sqrt_nonneg ((ρ i)⁻¹ ^ 2 * g.inner x v v)
    calc ρ j / ρ i * |mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x v|
        ≤ ρ j / ρ i * ((1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x v v)) :=
          mul_le_mul_of_nonneg_left (hlipd v) (div_pos hrj hri).le
      _ = (1 + σs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := hsq
      _ ≤ (1 + ε') * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
          have : 1 + σs ≤ 1 + ε' := by linarith
          exact mul_le_mul_of_nonneg_right this hv0
  have hgb : ‖gg‖ ≤ 1 + ε' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h := circleAdapted_gram_upper_local P hγ0 hi hxi v
    rw [hnorm v]
    have hv0 := Real.sqrt_nonneg ((ρ i)⁻¹ ^ 2 * g.inner x v v)
    calc ‖gg v‖ ≤ (1 + γ) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := h
      _ ≤ (1 + ε') * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
          have : 1 + γ ≤ 1 + ε' := by linarith
          exact mul_le_mul_of_nonneg_right this hv0
  have htests : ∀ a : Fin 1, ∃ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖w‖ = 1 ∧ 1 - ε' ≤ f w a ∧ 1 - ε' ≤ A (gg w) a := by
    intro a
    obtain ⟨w₀, hw₀, h1, h2⟩ := exists_unit_vector_slim_and_circle_lower_bound P hi hj hs hx hxj hΔ hσs hσs12
        hb
      A hA hTR
    refine ⟨ρ i • w₀, ?_, ?_, ?_⟩
    · rw [hnorm, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
      have : (ρ i)⁻¹ ^ 2 * (ρ i ^ 2 * 1) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    · fin_cases a
      change 1 - ε' ≤ (f (ρ i • w₀)) 0
      rw [hfv, map_smul, smul_eq_mul]
      have he : ((ρ j / ρ i) • EuclideanSpace.single (0 : Fin 1)
          (ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w₀) : ℝ¹) 0 =
          ρ j * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w₀ := by
        simp
        field_simp
      rw [he]
      exact h1
    · fin_cases a
      have hge : gg (ρ i • w₀) =
          ρ i • mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w₀ := map_smul _ _ _
      change 1 - ε' ≤ A (gg (ρ i • w₀)) 0
      rw [hge]
      exact h2
  have hR := DifferentialGeometry.Analysis.norm_sub_le_of_common_directions f gg A hA
    hε0 hrows hgb htests
  have hw := (f - A.comp gg).le_opNorm w
  rw [hnorm w] at hw
  have hcast : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcast, one_mul] at hR
  have hfw : (f - A.comp gg) w = (ρ j / ρ i) • EuclideanSpace.single 0
      (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
        A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w) := by
    rw [sub_apply, hfv]
    rfl
  rw [← hfw]
  exact hw.trans (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _))

theorem slim_comparison_slim_value
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ P.slim.centres) {x : X} (hx : x ∈ ball j (10 ^ 6 * Δ
            * ρ j)) :
    |(P.slim.centre j hj).coord x - slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j x| < vs := by
  rw [slimRawCoord_eq_of_mem_centres P.toLocalChartFamilyWithEdgeFamilyOn hj]
  exact P.slim_value j hj x hx

theorem slim_chart_value_comparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (hγ : 0 ≤ γ) {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈
            P.slim.centres) {x : X}
    (hx : x ∈ ball i (10 * ρ i)) (hxL : x ∈ ball j (10 ^ 6 * Δ * ρ j)) {E₀ : ℝ}
    (A : ℝ² →L[ℝ] ℝ¹) (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j x) -
        A (circleRawCoord P.toLocalChartFamilyWithEdgeFamilyOn i x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ < E₀) :
    ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
        A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ <
      ρ j / ρ i * vs + E₀ + γ := by
  let P' := P.toLocalChartFamilyWithEdgeFamilyOn
  have hxi : x ∈ ball i (200 * ρ i) := by
    rw [mem_ball]; have := mem_ball.mp hx; have := hρ i; linarith
  have hvj := slim_comparison_slim_value P hj hxL
  have hvi : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x - circleRawCoord P' i x‖ <
      γ := by
    have h := (coord_sub_split_lt_and_lipschitz P' hγ hi).1 x hxi
    rw [circleRawCoord_eq_of_mem_centres P' hi]
    exact h
  have hs0 : 0 < ρ j / ρ i := div_pos (hρ j) (hρ i)
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  set uj := slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j
  set ηj := (P.slim.centre j hj).coord
  have hdec : (ρ j / ρ i) • EuclideanSpace.single 0 (ηj x) -
      A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (uj i) =
      (ρ j / ρ i) • EuclideanSpace.single 0 (ηj x - uj x) +
        ((ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P' i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i)) -
        A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x - circleRawCoord P' i x) := by
    have hsub : (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹) =
        EuclideanSpace.single 0 (ηj x) - EuclideanSpace.single 0 (uj x) :=
      PiLp.single_sub 2 (0 : Fin 1)
    rw [map_sub, hsub, smul_sub]
    abel
  rw [hdec]
  have h3 : ‖A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x - circleRawCoord P' i x)‖ <
      γ := by
    refine lt_of_le_of_lt ?_ hvi
    exact (A.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans_eq (one_mul _))
  have h1 : ‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹)‖ ≤ ρ j / ρ i * vs := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, PiLp.norm_single, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hvj.le hs0.le
  calc _ ≤ ‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹) +
        ((ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P' i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i))‖ +
        ‖A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x - circleRawCoord P' i x)‖ :=
            norm_sub_le _ _
    _ ≤ (‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹)‖ +
        ‖(ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P' i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i)‖) +
        ‖A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x - circleRawCoord P' i x)‖ := by
        gcongr; exact norm_add_le _ _
    _ < ρ j / ρ i * vs + E₀ + γ := by linarith

theorem exists_slim_chart_comparison {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
          vs ζ Λz U₁ U₂ Ue₁ Ue₂),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → γ ≤ γ₀ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 →
      vs ≤ θ / 100 → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres), ∀ j (hj : j ∈ P.slim.centres),
        (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
          (∀ x, dist x i < 1000 * ρ i →
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j x) -
              A (circleRawCoord P.toLocalChartFamilyWithEdgeFamilyOn
                i x) -
              (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ <
              θ ^ 2 / 2000) ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
                A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ ≤
              θ / 2 ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ j / ρ i) • EuclideanSpace.single 0
                    (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
                  A (mvfderiv 𝓘(ℝ, E3) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi) x w)‖ ≤
                θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hE₀ : (0 : ℝ) < θ ^ 2 / 2000 := by positivity
  have hθ2 : θ ^ 2 ≤ θ := by
    calc θ ^ 2 = θ * θ := pow_two θ
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hθ1.le hθ.le
      _ = θ := mul_one θ
  have hquality : θ ^ 2 / 1000 ≤ 1 / 12 := by linarith only [hθ2, hθ1]
  have hten_le_thousand : (10 : ℝ) ≤ 1000 := by norm_num
  have hmillion_pos : (0 : ℝ) < 10 ^ 6 := by norm_num
  have valueBudget : ∀ {q v c : ℝ}, q < 101 / 100 → 0 ≤ v → v ≤ θ / 100 →
      c ≤ θ ^ 2 / 1000 → q * v + θ ^ 2 / 2000 + c ≤ θ / 2 := by
    intro q v c hq hv0 hv hc
    have hp : q * v ≤ 101 / 100 * (θ / 100) :=
      mul_le_mul hq.le hv hv0 (by norm_num)
    linarith only [hp, hc, hθ2, hθ]
  have derivativeBudget : ∀ {c d r : ℝ}, 0 ≤ c → c ≤ θ ^ 2 / 1000 →
      0 ≤ d → d ≤ θ ^ 2 / 1000 → 0 ≤ r → r ≤ θ ^ 2 / 2000 →
      2 * Real.sqrt (4 * (c + d + θ ^ 2 / 2000 + r) +
        (c + d + θ ^ 2 / 2000 + r) ^ 2) ≤ θ / 2 := by
    intro c d r hc0 hc hd0 hd hr0 hr
    let u : ℝ := c + d + θ ^ 2 / 2000 + r
    have hu0 : 0 ≤ u := add_nonneg (add_nonneg (add_nonneg hc0 hd0) hE₀.le) hr0
    have hbudget := riesz_sqrt_two_budget hθ hθ1 (ε := u) hu0 (by
      dsimp only [u]
      linarith only [hc, hd, hr, sq_nonneg θ])
    have hn : 0 ≤ 4 * u + u ^ 2 :=
      add_nonneg (mul_nonneg (by norm_num) hu0) (sq_nonneg u)
    have hm : 2 * Real.sqrt (4 * u + u ^ 2) ≤
        2 * Real.sqrt (2 * (4 * u + u ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith only [hn])) (by norm_num)
    exact hm.trans hbudget
  obtain ⟨σ₁, hσ₁, hσ₁1, h1⟩ := pair_complete hE₀ hν hν1 (j := 1) le_rfl one_le_two
  have hσ₁le1 : σ₁ ≤ 1 := by linarith only [hσ₁1]
  refine ⟨σ₁, hσ₁, hσ₁1, θ ^ 2 / 1000, by positivity, fun Δ hΔ => ?_⟩
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hslim_radius : 91 / 100 * (10 ^ 6 * Δ) + 4 * 10 ≤ 10 ^ 6 * Δ := by
    linarith only [hΔ]
  obtain ⟨η, hη, hk1⟩ := h1 (10 + 2 * (91 / 100 * (10 ^ 6 * Δ))) (by positivity)
  refine ⟨min η (min (θ ^ 2 / 2000) (1 / (100 * (10 ^ 6 * Δ)))),
    lt_min hη (lt_min hE₀ (by positivity)), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁
      U₂ Ue₁ Ue₂ P hΛ hμ
    hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσs hσsθ hvs hσL i hi j hj hmeet
  let P' := P.toLocalChartFamilyWithEdgeFamilyOn
  have hγ0 := circle_adaptation_error_nonneg P' hi
  have hbη : β 1 ≤ η := hb.trans (min_le_left _ _)
  have hbθ : β 1 ≤ θ ^ 2 / 2000 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbΔ : β 1 ≤ 1 / (100 * (10 ^ 6 * Δ)) :=
    hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσs12 : σs ≤ 1 / 12 := hσsθ.trans hquality
  have hsec₁ := sectionalBoundedBelowAt_of_buffer P' hσ₁ hσ₁le1 hσL i
    (P'.circle.centres_subset hi).1
  have hno := CircleFamilyOn.no_three P'.circle hi hν3 hβ3
  obtain ⟨-, -, hslim, -, -, -⟩ := active_support_ncard_sum_le_and_local_geometry P' hΛ hΔ hμ hτ hLΛ hLmax he
      hT i
  obtain ⟨-, hratio, hdist, hsub1, -, -⟩ := hslim j hj hmeet
  obtain ⟨-, -, hS1, -, -⟩ := active_support_comparison_row P' hΛ hΔ hμ hτ hLΛ hLmax he hT hγ0 hi
  obtain ⟨hs, -⟩ := hS1 j hj hmeet
  let Ai := P'.circleAdapted i hi
  let Sj := P'.slim.centre j hj
  let _ := Sj.instZ
  have hs2 : ρ j / ρ i < 101 / 100 := hs.2
  have hs0 : 0 ≤ ρ j / ρ i := (div_pos (hρ j) (hρ i)).le
  have hvs0 : 0 ≤ vs := by
    have := slim_comparison_slim_value P hj
      (mem_ball_self (mul_pos (mul_pos hmillion_pos hΔ0) (hρ j)))
    exact (abs_nonneg _).trans this.le
  have hvalue_budget : ρ j / ρ i * vs + θ ^ 2 / 2000 + γ ≤ θ / 2 :=
    valueBudget hs2 hvs0 hvs hγ
  let ε' : ℝ := γ + σs + θ ^ 2 / 2000 + β 1
  have hε' : ε' = γ + σs + θ ^ 2 / 2000 + β 1 := rfl
  have hbpos : 0 < β 1 :=
    @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _ Sj.split
  have hderivative_budget : 2 * Real.sqrt (4 * ε' + ε' ^ 2) ≤ θ / 2 :=
    derivativeBudget hγ0 hγ hσs.le hσsθ hbpos.le hbθ
  obtain ⟨f, hf⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split Sj.split
  obtain ⟨A, hA, hal⟩ := @hk1 X mX _ _ _ _ g hmetric i j (ρ i) (ρ j) (hρ i) (hρ j) hratio.1
    hratio.2 (by rw [dist_comm]; linarith only [hdist]) hsec₁ hno Sj.Z Ai.Y Sj.instZ Ai.instY Sj.z Ai.a (β 1)
    (β 2) hbη hβ2σ f Ai.split
  have hTR : ∀ x, dist x i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j x) -
        A (circleRawCoord P.toLocalChartFamilyWithEdgeFamilyOn i x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ <
        θ ^ 2 / 2000 := by
    intro x hx
    rw [circleRawCoord_eq_of_mem_centres P.toLocalChartFamilyWithEdgeFamilyOn hi, slimRawCoord_eq_of_mem_centres P.toLocalChartFamilyWithEdgeFamilyOn hj,
      slimRawCoord_eq_of_mem_centres P.toLocalChartFamilyWithEdgeFamilyOn hj]
    have h := hal x hx
    rw [hf x, hf i] at h
    exact h
  refine ⟨A, hA, hTR, fun x hx => ⟨?_, fun w => ?_⟩⟩
  · have hxj : x ∈ ball j ((91 / 100 * (10 ^ 6 * Δ) + 4 * 10) * ρ j) := hsub1 hx
    have hxL : x ∈ ball j (10 ^ 6 * Δ * ρ j) := by
      exact mem_ball.mpr
        ((mem_ball.mp hxj).trans_le (mul_le_mul_of_nonneg_right hslim_radius (hρ j).le))
    have hv :
        ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
            A (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x) -
            (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawCoord P.toLocalChartFamilyWithEdgeFamilyOn j i)‖ <
          ρ j / ρ i * vs + θ ^ 2 / 2000 + γ :=
      slim_chart_value_comparison (E₀ := θ ^ 2 / 2000) P hγ0 hi hj hx hxL A hA
        (hTR x ((mem_ball.mp hx).trans_le
          (mul_le_mul_of_nonneg_right hten_le_thousand (hρ i).le)))
    exact hv.le.trans hvalue_budget
  · have hxj : x ∈ ball j ((91 / 100 * (10 ^ 6 * Δ) + 4 * 10) * ρ j) := hsub1 hx
    have hd :
        ‖(ρ j / ρ i) • EuclideanSpace.single 0
              (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
            A (mvfderiv 𝓘(ℝ, E3) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi) x w)‖ ≤
          2 * Real.sqrt (4 * ε' + ε' ^ 2) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) :=
      slim_chart_derivative_comparison (E₀ := θ ^ 2 / 2000) P.toLocalChartFamilyWithEdgeFamilyOn
        hi hj hs hx hxj hΔ hσs hσs12 hbΔ A hA hTR w
    exact hd.trans (mul_le_mul_of_nonneg_right hderivative_budget (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Collapse
