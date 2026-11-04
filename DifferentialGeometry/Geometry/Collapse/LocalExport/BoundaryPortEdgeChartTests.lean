module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeRawAlignment
public import DifferentialGeometry.Geometry.Fibration.EdgeChartTests
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.RescaledSegments

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open scoped InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian.Exponential

section Actual

universe u

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

theorem intrinsicGeodesic_scaleMetric_swap (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R₁ R₂ : ℝ}
    (h₁ : 0 < R₁) (h₂ : 0 < R₂) (p : X) (v : TangentSpace 𝓘(ℝ, E3) p) (t : ℝ) :
    (let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale R₂⁻¹ (inv_pos.mpr h₂)
    letI := radialScaledBundle g R₂⁻¹ (inv_pos.mpr h₂)
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R₂⁻¹ ^ 2) (pow_pos (inv_pos.mpr h₂) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric R₂⁻¹ (inv_pos.mpr h₂)
    letI : CompleteSpace X := (mX.rescale_completeSpace_iff R₂⁻¹ (inv_pos.mpr h₂)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric (R₂⁻¹ ^ 2) (pow_pos (inv_pos.mpr h₂) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    intrinsicGeodesic gR hnR p ((R₂ / R₁) • v) (R₁ / R₂ * t)) =
      (let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R₁⁻¹ (inv_pos.mpr h₁)
      letI := radialScaledBundle g R₁⁻¹ (inv_pos.mpr h₁)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R₁⁻¹ ^ 2) (pow_pos (inv_pos.mpr h₁) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R₁⁻¹ (inv_pos.mpr h₁)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R₁⁻¹ (inv_pos.mpr h₁)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R₁⁻¹ ^ 2) (pow_pos (inv_pos.mpr h₁) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR p v t) := by
  let bP : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨g.toRiemannianMetric⟩
  have cP : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have rP : IsRiemannianManifold 𝓘(ℝ, E3) X := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have kP : CompleteSpace X := ‹CompleteSpace X›
  have hEn : IsMetricNorm (I := 𝓘(ℝ, E3)) g := isMetricNorm_of_riemannianBundle g
  exact intrinsicGeodesic_radialScaled_swap g hEn h₁ h₂ p v t

variable {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ} {U₁ U₂ : Set X}

theorem EdgeFamilyOn.value (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) :
    |F.coord j x - edgeGraphCoordinate F j x| < μ * Δ := by
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  have hraw : edgeGraphCoordinate F j x = edgeGraphChartCoordinate F hj x := edgeGraphCoordinate_eq_edgeGraphChartCoordinate F hj x
  rw [hraw]
  unfold Collapse.EdgeFamilyOn.coord Collapse.EdgeFamilyOn.coordOfMem
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  let _ := C.instY
  have hmem : x ∈ ball C.center (100 * Δ) := by
    rw [hc']
    exact hd
  exact C.value x hmem

theorem EdgeFamilyOn.test_at_scale (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) {R : ℝ} (hR : 0 < R) {x y : X}
    (hx : x ∈ ball j (100 * Δ * ρ j)) (hy : y ∈ ball j (1000 * Δ * ρ j))
    (hxy : 100 * Δ * ρ j < dist x y) (v : TangentSpace 𝓘(ℝ, E3) x)
    (hv : R⁻¹ ^ 2 * g.inner x v v = 1)
    (hgeo : let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x v (dist x y) = y) :
    |ρ j / R * mvfderiv 𝓘(ℝ, E3) (F.coord j) x v -
      ρ j / R * (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x) / (R⁻¹ * dist x y)| < σc := by
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hswap := intrinsicGeodesic_scaleMetric_swap g hmetric hR hrj x v (R⁻¹ * dist x y)
  have ht : R / ρ j * (R⁻¹ * dist x y) = (ρ j)⁻¹ * dist x y := by field_simp
  rw [ht] at hswap
  have hgeoj := hswap.trans hgeo
  have hxj : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  have hyj : (ρ j)⁻¹ * dist y j < 1000 * Δ := inv_mul_dist_lt_of_mem_ball hrj hy
  have hxyj : 100 * Δ < (ρ j)⁻¹ * dist x y := by
    rw [lt_inv_mul_iff₀ hrj]
    linarith
  have hwj : (scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).inner x
      ((ρ j / R) • v) ((ρ j / R) • v) = 1 := by
    rw [scaleMetric_inner, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← hv]
    field_simp
  have hrawx : edgeGraphCoordinate F j x = edgeGraphChartCoordinate F hj x := edgeGraphCoordinate_eq_edgeGraphChartCoordinate F hj x
  have hrawy : edgeGraphCoordinate F j y = edgeGraphChartCoordinate F hj y := edgeGraphCoordinate_eq_edgeGraphChartCoordinate F hj y
  have hcoord : F.coord j = (let C := F.chart j hj
      let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : CompleteSpace X :=
        (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
      C.coord) := by
    unfold Collapse.EdgeFamilyOn.coord Collapse.EdgeFamilyOn.coordOfMem
    rw [dite_eq_left hj]
  have hlin : mvfderiv 𝓘(ℝ, E3) (F.coord j) x ((ρ j / R) • v) =
      ρ j / R * mvfderiv 𝓘(ℝ, E3) (F.coord j) x v := by
    rw [map_smul, smul_eq_mul]
  have halg : ρ j / R * (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x) / (R⁻¹ * dist x y) =
      (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x) / ((ρ j)⁻¹ * dist x y) := by
    field_simp
  rw [← hlin, halg, hrawx, hrawy, hcoord]
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  let _ := C.instY
  have hxC : x ∈ ball C.center (100 * Δ) := by
    rw [hc']
    exact hxj
  have hyC : y ∈ ball C.center (1000 * Δ) := by
    rw [hc']
    exact hyj
  exact C.test x hxC y hyC hxyj ((ρ j / R) • v) hwj hgeoj

theorem SlimCentreOn.test_at_scale {β₁ Δ σs : ℝ} {K : ℕ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) {R : ℝ} (hR : 0 < R) {x y : X}
    (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) (hy : y ∈ ball j (10 ^ 6 * Δ / σs * ρ j))
    (hxy : 10 ^ 6 * Δ * ρ j < dist x y) (v : TangentSpace 𝓘(ℝ, E3) x)
    (hv : R⁻¹ ^ 2 * g.inner x v v = 1)
    (hgeo : let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x v (dist x y) = y) :
    |ρ j / R * mvfderiv 𝓘(ℝ, E3) c.coord x v -
      ρ j / R * ((splitMap c y).fst - (splitMap c x).fst) / (R⁻¹ * dist x y)| < σs := by
  have hrj := hρ j
  have hswap := intrinsicGeodesic_scaleMetric_swap g hmetric hR hrj x v (R⁻¹ * dist x y)
  have ht : R / ρ j * (R⁻¹ * dist x y) = (ρ j)⁻¹ * dist x y := by field_simp
  rw [ht] at hswap
  have hgeoj := hswap.trans hgeo
  have hxj : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  have hyj : (ρ j)⁻¹ * dist y j < 10 ^ 6 * Δ / σs := inv_mul_dist_lt_of_mem_ball hrj hy
  have hxyj : 10 ^ 6 * Δ < (ρ j)⁻¹ * dist x y := by
    rw [lt_inv_mul_iff₀ hrj]
    linarith
  have hwj : (scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).inner x
      ((ρ j / R) • v) ((ρ j / R) • v) = 1 := by
    rw [scaleMetric_inner, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← hv]
    field_simp
  have hlin : mvfderiv 𝓘(ℝ, E3) c.coord x ((ρ j / R) • v) =
      ρ j / R * mvfderiv 𝓘(ℝ, E3) c.coord x v := by
    rw [map_smul, smul_eq_mul]
  have halg : ρ j / R * ((splitMap c y).fst - (splitMap c x).fst) / (R⁻¹ * dist x y) =
      ((splitMap c y).fst - (splitMap c x).fst) / ((ρ j)⁻¹ * dist x y) := by
    field_simp
  rw [← hlin, halg]
  unfold Collapse.SlimCentreOn.coord
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.test x hxj y hyj hxyj ((ρ j / R) • v) hwj hgeoj

theorem exists_unitTangent_geodesic_scaledMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) {x y : X} (hxy : x ≠ y) :
    ∃ v : TangentSpace 𝓘(ℝ, E3) x, R⁻¹ ^ 2 * g.inner x v v = 1 ∧
      (let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x v (dist x y) = y) := by
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have _ : IsRiemannianManifold 𝓘(ℝ, E3) X := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have _ : CompleteSpace X := ‹CompleteSpace X›
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) g :=
    isMetricNorm_of_riemannianBundle g
  obtain ⟨w, hw, hseg⟩ :=
    exists_unit_speed_minimizing_segment_rescaled (I := 𝓘(ℝ, E3)) (M := X)
      g hEnorm hxy
  refine ⟨R • w, ?_, ?_⟩
  · rw [SmoothRiemannianMetric.metric_inner_smul_self, hw]
    field_simp [hR.ne']
  · obtain ⟨z, hxz, hzy, hzdef⟩ := hseg (dist x y) dist_nonneg le_rfl
    have hzy0 : z = y := by
      have h : dist z y = 0 := by rw [hzy, sub_self]
      exact dist_eq_zero.mp h
    have hzgeod : intrinsicGeodesic (I := 𝓘(ℝ, E3)) g hEnorm x w (dist x y) = y := by
      rw [← hzdef, hzy0]
    have hEq := intrinsicGeodesic_radialScaled_eq g hEnorm hR x (R • w)
    simp only at hEq ⊢
    rw [hEq, intrinsicGeo_smul_apply g hEnorm x _ R, MetricSpace.rescale_dist, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
    exact hzgeod

theorem dist_intrinsicGeodesic_eq_of_minimizing (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) {x y : X} (v : TangentSpace 𝓘(ℝ, E3) x) (hv : R⁻¹ ^ 2 * g.inner x v v = 1)
    (hgeo : let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x v (dist x y) = y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ R⁻¹ * dist x y) :
    let z : X := (let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x v t)
    R⁻¹ * dist x z = t ∧ R⁻¹ * dist z y = R⁻¹ * dist x y - t := by
  intro z
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale R⁻¹ (inv_pos.mpr hR)
  let bR := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hsig : SigmaCompactSpace X := ‹SigmaCompactSpace X›
  have hvR : gR.inner x v v = 1 := by
    rw [scaleMetric_inner]
    exact hv
  have hgeo' : intrinsicGeodesic gR hnR x v (dist x y) = y := hgeo
  have hzdef : z = intrinsicGeodesic gR hnR x v t := rfl
  have h1 := dist_intrinsicGeodesic_le_mul gR hnR x v ht0
  rw [intrinsicGeodesic_zero, hvR, Real.sqrt_one, one_mul, sub_zero, ← hzdef] at h1
  have ht1' : t ≤ dist x y := ht1
  have h2 := dist_intrinsicGeodesic_le_mul gR hnR x v ht1'
  rw [hgeo', hvR, Real.sqrt_one, one_mul, ← hzdef] at h2
  have h3 := dist_triangle x z y
  change dist x z ≤ t at h1
  change dist z y ≤ dist x y - t at h2
  change dist x y ≤ dist x z + dist z y at h3
  constructor
  · change dist x z = t
    exact le_antisymm h1 (calc
      t = dist x y - (dist x y - t) := (sub_sub_cancel _ _).symm
      _ ≤ dist x y - dist z y := sub_le_sub_left h2 _
      _ ≤ dist x z := sub_le_iff_le_add.mpr h3)
  · change dist z y = dist x y - t
    exact le_antisymm h2 (calc
      dist x y - t ≤ dist x y - dist x z := sub_le_sub_left h1 _
      _ ≤ dist z y := sub_le_iff_le_add'.mpr h3)

end Actual

end DifferentialGeometry.Geometry.Collapse
