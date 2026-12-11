module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortConstantComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeConstantComparison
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

theorem exists_unit_speed_minimizing_segment_rescaled (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {x y : X}
    (hxy : x ≠ y) :
    ∃ w₀ : TangentSpace 𝓘(ℝ, E3) x, g.inner x w₀ w₀ = 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
      ∃ z : X, dist x z = t ∧ dist z y = dist x y - t ∧ ∀ (R : ℝ) (hR : 0 < R),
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
        intrinsicGeodesic gR hnR x (R • w₀) (dist x z) = z := by
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have _ : IsRiemannianManifold 𝓘(ℝ, E3) X := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have _ : CompleteSpace X := ‹CompleteSpace X›
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) g := isMetricNorm_of_riemannianBundle g
  obtain ⟨w₀, hw₀, hseg⟩ :=
    _root_.DifferentialGeometry.Geometry.Exponential.FiniteMetric.exists_unit_speed_minimizing_segment_rescaled (I := 𝓘(ℝ, E3)) (M := X)
      g hEnorm hxy
  have hgeo : intrinsicGeodesic (I := 𝓘(ℝ, E3)) g hEnorm x w₀ (dist x y) = y := by
    obtain ⟨z, hxz, hzy, hzdef⟩ := hseg (dist x y) dist_nonneg le_rfl
    have hzy0 : z = y := by
      have h : dist z y = 0 := by rw [hzy, sub_self]
      exact dist_eq_zero.mp h
    rw [← hzdef, hzy0]
  have hunit : Real.sqrt (g.inner x w₀ w₀) = 1 := by rw [hw₀, Real.sqrt_one]
  have hle : ∀ a c : ℝ, a ≤ c → dist (intrinsicGeodesic g hEnorm x w₀ a)
      (intrinsicGeodesic g hEnorm x w₀ c) ≤ c - a := fun a c hac => by
    simpa only [hunit, one_mul] using Geodesic.dist_intrinsicGeodesic_le_mul g hEnorm x w₀ hac
  have h0 : intrinsicGeodesic g hEnorm x w₀ 0 = x := intrinsicGeodesic_zero g hEnorm x w₀
  refine ⟨w₀, hw₀, fun t ht0 ht1 => ?_⟩
  set z := intrinsicGeodesic g hEnorm x w₀ t with hz
  have h1 := hle 0 t ht0
  have h2 := hle t (dist x y) ht1
  rw [h0] at h1
  rw [hgeo] at h2
  have htri := dist_triangle x z y
  have hxz : dist x z = t := by linarith
  refine ⟨z, hxz, by linarith, fun R hR => ?_⟩
  have hEq := intrinsicGeodesic_radialScaled_eq g hEnorm hR x (R • w₀)
  simp only at hEq ⊢
  rw [hEq, intrinsicGeo_smul_apply g hEnorm x _ R, MetricSpace.rescale_dist, ← mul_assoc,
    mul_inv_cancel₀ hR.ne', one_mul, hxz]

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance LocalChartFamilyWithEdgeFamilyOn.instMetricSpaceNBoundaryEdgeComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartFamilyWithEdgeFamilyOn.instChartedSpaceNBoundaryEdgeComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartFamilyWithEdgeFamilyOn.instMetricSpaceCBoundaryEdgeComparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem circle_test_at_scale
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ P.circle.centres) {x z : X} (hx : x ∈ ball j (200 * ρ j))
    (hz : z ∈ ball j (201 * 10000 * ρ j)) (hd : 201 * ρ j < dist x z)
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
        intrinsicGeodesic gR hnR x (R • w₀) (dist x z) = z) :
    ‖ρ j • mvfderiv 𝓘(ℝ, E3) (circleCoord P j hj) x w₀ -
      (ρ j / dist x z) • (circleRawCoord P j z - circleRawCoord P j x)‖ < γ := by
  have hrj := hρ j
  have htest := (P.circleAdapted j hj).test
  have hgj := hgeo (ρ j) hrj
  have hxR : (ρ j)⁻¹ * dist x j < 200 := inv_mul_dist_lt_of_mem_ball hrj hx
  have hzR : (ρ j)⁻¹ * dist z j < 201 * 10000 := by
    have := inv_mul_dist_lt_of_mem_ball hrj hz
    linarith
  have hdR : 201 < (ρ j)⁻¹ * dist x z := by
    rw [lt_inv_mul_iff₀ hrj]
    linarith
  have hunit : (scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).inner x (ρ j • w₀)
      (ρ j • w₀) = 1 := by
    rw [scaleMetric_inner, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
    field_simp
  have hT := htest x hxR z hzR hdR (ρ j • w₀) hunit hgj
  rw [circleRawCoord_eq_of_mem_centres P hj, circleRawCoord_eq_of_mem_centres P hj]
  have hlin : mvfderiv 𝓘(ℝ, E3) (circleCoord P j hj) x (ρ j • w₀) =
      ρ j • mvfderiv 𝓘(ℝ, E3) (circleCoord P j hj) x w₀ := map_smul _ _ _
  have hinv : ((ρ j)⁻¹ * dist x z)⁻¹ = ρ j / dist x z := by
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  change ‖mvfderiv 𝓘(ℝ, E3) (circleCoord P j hj) x (ρ j • w₀) -
    ((ρ j)⁻¹ * dist x z)⁻¹ • _‖ < γ at hT
  rw [hlin, hinv] at hT
  exact hT

theorem edge_test_at_scale
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.edgeB.centres) {x x' : X} (hx : x ∈ ball j (100 * Δ * ρ j))
    (hx' : x' ∈ ball j (1000 * Δ * ρ j)) (hd : 100 * Δ * ρ j < dist x x')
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
    |ρ j * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j) x w₀ -
      ρ j / dist x x' * (edgeRawCoord L j x' - edgeRawCoord L j x)| < σc := by
  have hrj := hρ j
  have hgj := hgeo (ρ j) hrj
  have hxR : (ρ j)⁻¹ * dist x j < 100 * Δ := by
    have := inv_mul_dist_lt_of_mem_ball hrj hx
    linarith
  have hx'R : (ρ j)⁻¹ * dist x' j < 1000 * Δ := by
    have := inv_mul_dist_lt_of_mem_ball hrj hx'
    linarith
  have hdR : 100 * Δ < (ρ j)⁻¹ * dist x x' := by
    rw [lt_inv_mul_iff₀ hrj]
    linarith
  have hunit : (scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrj) 2) g).inner x (ρ j • w₀)
      (ρ j • w₀) = 1 := by
    rw [scaleMetric_inner, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
    field_simp
  have hcen := L.edgeB.chart_center j hj
  unfold EdgeFamilyOn.coord edgeRawCoord
  rw [dite_eq_left hj, dite_eq_left hj]
  let C := L.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  have iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  let _ := C.instY
  have hc' : C.center = j := hcen
  have htest := C.test
  have hxB : x ∈ @ball X mR.toPseudoMetricSpace C.center (100 * Δ) := by
    change (ρ j)⁻¹ * @dist X mX.toDist x C.center < 100 * Δ
    rw [hc']
    exact hxR
  have hx'B : x' ∈ @ball X mR.toPseudoMetricSpace C.center (1000 * Δ) := by
    change (ρ j)⁻¹ * @dist X mX.toDist x' C.center < 1000 * Δ
    rw [hc']
    exact hx'R
  have hT := htest x hxB x' hx'B hdR (ρ j • w₀) hunit hgj
  have hlin : mvfderiv 𝓘(ℝ, E3) C.coord x (ρ j • w₀) = ρ j * mvfderiv 𝓘(ℝ, E3) C.coord x w₀ := by
    rw [map_smul, smul_eq_mul]
  change |mvfderiv 𝓘(ℝ, E3) C.coord x (ρ j • w₀) -
    ((C.split.toFun x').fst - (C.split.toFun x).fst) / ((ρ j)⁻¹ * @dist X mX.toDist x x')| <
      σc at hT
  rw [hlin] at hT
  change |ρ j * mvfderiv 𝓘(ℝ, E3) C.coord x w₀ -
    ρ j / @dist X mX.toDist x x' * ((C.split.toFun x').fst - (C.split.toFun x).fst)| < σc
  have he : ((C.split.toFun x').fst - (C.split.toFun x).fst) / ((ρ j)⁻¹ * @dist X mX.toDist x x') =
      ρ j / @dist X mX.toDist x x' * ((C.split.toFun x').fst - (C.split.toFun x).fst) := by
    field_simp
  rw [he] at hT
  exact hT

theorem edge_value_error_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.edgeB.centres) {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) :
    |L.edgeB.coord j x - edgeRawCoord L j x| < μ * Δ := by
  have hrj := hρ j
  have hxR : (ρ j)⁻¹ * dist x j < 100 * Δ := by
    have := inv_mul_dist_lt_of_mem_ball hrj hx
    linarith
  have hcen := L.edgeB.chart_center j hj
  unfold EdgeFamilyOn.coord edgeRawCoord
  rw [dite_eq_left hj, dite_eq_left hj]
  let C := L.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  have iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  let _ := C.instY
  have hc' : C.center = j := hcen
  have hxB : x ∈ @ball X mR.toPseudoMetricSpace C.center (100 * Δ) := by
    change (ρ j)⁻¹ * @dist X mX.toDist x C.center < 100 * Δ
    rw [hc']
    exact hxR
  exact C.value x hxB

theorem exists_edge_raw_lift (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ L.edgeB.centres) {x : X} {Rx t : ℝ} (hx : dist x j < Rx * ρ j)
    (ht : 0 ≤ t) (hroom : Rx + t + 2 * b ≤ b⁻¹) :
    ∃ y, |(ρ j)⁻¹ * dist x y - t| ≤ 3 * b ∧
      |edgeRawCoord L j y - edgeRawCoord L j x - t| < 2 * b ∧
        (ρ j)⁻¹ * dist y j < Rx + t + 4 * b := by
  have hrj := hρ j
  obtain ⟨Y, mY, q, f, hf⟩ := exists_edgeRawCoord L hj
  obtain ⟨f', hf'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split f
  have hxR : @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist x j < Rx := by
    rw [MetricSpace.rescale_dist, inv_mul_lt_iff₀ hrj]
    linarith
  have hξ : ‖(EuclideanSpace.single 0 1 : ℝ¹)‖ = 1 := by simp
  obtain ⟨y, -, h1, h2, h3⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_unit_product_lift X Y (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) mY 1 j q b
    f' x Rx t hxR _ hξ ht hroom
  rw [MetricSpace.rescale_dist] at h1 h3
  refine ⟨y, h1, ?_, h3⟩
  rw [hf' y, hf' x, hf y, hf x] at h2
  have he : EuclideanSpace.single (0 : Fin 1) (edgeRawCoord L j y) -
      EuclideanSpace.single 0 (edgeRawCoord L j x) - t • EuclideanSpace.single 0 (1 : ℝ) =
      EuclideanSpace.single 0 (edgeRawCoord L j y - edgeRawCoord L j x - t) := by
    ext k
    fin_cases k
    simp
  rw [he, PiLp.norm_single, Real.norm_eq_abs] at h2
  exact h2

theorem edge_raw_distortion_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.edgeB.centres) {y z : X} (hy : (ρ j)⁻¹ * dist y j < b⁻¹)
    (hz : (ρ j)⁻¹ * dist z j < b⁻¹) :
    |edgeRawCoord L j y - edgeRawCoord L j z| ≤ (ρ j)⁻¹ * dist y z + b := by
  have hrj := hρ j
  obtain ⟨Y, mY, q, f, hf⟩ := exists_edgeRawCoord L hj
  have hyB : y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toPseudoMetricSpace j b⁻¹ := by
    change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist y j < b⁻¹
    rw [MetricSpace.rescale_dist]; exact hy
  have hzB : z ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toPseudoMetricSpace j b⁻¹ := by
    change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist z j < b⁻¹
    rw [MetricSpace.rescale_dist]; exact hz
  have hd := @KleinerLottApprox.distortion X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ f y
    hyB z hzB
  rw [MetricSpace.rescale_dist] at hd
  have hfst := WithLp.dist_fst_le (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹
    (inv_pos.mpr hrj)) _ _ _ _ f y) (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹
    (inv_pos.mpr hrj)) _ _ _ _ f z)
  rw [hf y, hf z, Real.dist_eq] at hfst
  linarith [(abs_le.mp hd).2]

theorem edge_own_test_saturation
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.edgeB.centres) {x y : X} (hx100 : x ∈ ball j (100 * Δ * ρ j))
    (hy1000 : y ∈ ball j (1000 * Δ * ρ j)) (hΔ : 3 ≤ Δ) (hbpos : 0 < b) (hb1 : b ≤ 1 / 1000)
    (hD1 : (200 * Δ - 3 * b) * ρ j ≤ dist x y) (hD2 : dist x y ≤ (200 * Δ + 3 * b) * ρ j)
    (hlift : |edgeRawCoord L j y - edgeRawCoord L j x - 200 * Δ| < 2 * b)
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
    1 - (σc + b) ≤ ρ j * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j) x w₀ ∧ 0 ≤ σc := by
  have hrj := hρ j
  have hDpos : 0 < dist x y := lt_of_lt_of_le (by nlinarith only [hΔ, hb1, hrj]) hD1
  have hT := edge_test_at_scale L hj hx100 hy1000 (by nlinarith only [hD1, hΔ, hb1, hbpos, hrj]) w₀ hw₀ hgy
  have hq : 1 / (200 * Δ + 3 * b) ≤ ρ j / dist x y := by
    rw [div_le_div_iff₀ (by linarith only [hΔ, hbpos]) hDpos]
    linarith
  exact ⟨long_test_scalar (by linarith) hbpos.le hb1 hq
    (by linarith [(abs_lt.mp hlift).1]) hT, (abs_nonneg _).trans hT.le⟩

theorem edge_reference_saturation
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.edgeB.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x y z : X} (hx : x ∈ ball i (10 * ρ i))
    (hxjd : dist x j < (14 * Δ + 4 * 10) * ρ j) (hΔ : 3 ≤ Δ) (hbinv : 1000 * Δ ≤ b⁻¹)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 1000) (hdxy : |(ρ j)⁻¹ * dist x y - 200 * Δ| ≤ 3 * b)
    (hyj : (ρ j)⁻¹ * dist y j < 14 * Δ + 4 * 10 + 200 * Δ + 4 * b)
    (hlift : |edgeRawCoord P j y - edgeRawCoord P j x -
      200 * Δ| < 2 * b)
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
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ < E₀) :
    1 - (γ + E₀ + b) ≤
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
  have hyjb : (ρ j)⁻¹ * dist y j < b⁻¹ := by linarith only [hyj, hbinv, hΔ, hb1]
  have hzjb : (ρ j)⁻¹ * dist z j < b⁻¹ := by
    have h1 := dist_triangle z x j
    rw [dist_comm z x] at h1
    have h2 : dist z j < ρ j * (500 + 14 * Δ) := by nlinarith only [h1, hxz, hxjd, hrj2, hri, hrj]
    have := (inv_mul_lt_iff₀ hrj).mpr h2
    linarith only [this, hbinv, hΔ]
  have hco := edge_raw_distortion_le P hj hyjb hzjb
  rw [dist_comm y z, hzy] at hco
  have h4 : (ρ j)⁻¹ * (400 * ρ i) = 400 * (ρ i / ρ j) := by field_simp
  have hdd : (ρ j)⁻¹ * (dist x y - 400 * ρ i) ≤ 200 * Δ + 3 * b - 400 * (ρ i / ρ j) := by
    rw [mul_sub, h4]
    linarith only [(abs_le.mp hdxy).2]
  have hgz' : 400 * (ρ i / ρ j) - 6 * b ≤
      edgeRawCoord P j z - edgeRawCoord P j x := by
    linarith only [(abs_lt.mp hlift).1, (abs_le.mp hco).2, hdd]
  have hs0 : 0 ≤ ρ j / ρ i := (div_pos hrj hri).le
  have h5 : (ρ j / ρ i) * (400 * (ρ i / ρ j)) = 400 := by field_simp
  have hgain : 400 - 6 * (ρ j / ρ i) * b ≤ (ρ j / ρ i) *
      (edgeRawCoord P j z - edgeRawCoord P j x) := by
    have := mul_le_mul_of_nonneg_left hgz' hs0
    rw [mul_sub, h5] at this
    linarith only [this]
  have hR := rank_one_reference_side A hA (hTR z (by linarith only [hzi, hri])) (hTR x (by linarith only [hxi, hri])) hgain hT
  have hsb : 6 * (ρ j / ρ i) * b ≤ 400 * b := by
    have : ρ j / ρ i ≤ 101 / 100 := hs2.le
    nlinarith only [this, hb0]
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; exact mul_pos (by norm_num) (hρ i))
    exact (norm_nonneg _).trans this.le
  have h6 : 1 - b - E₀ ≤ (400 - 6 * (ρ j / ρ i) * b - 2 * E₀) / 400 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hsb, hE0]
  linarith only [hR, h6]

theorem edgeRaw_component_saturation
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.edgeB.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x : X} (hx : x ∈ ball i (10 * ρ i))
    (hxj : x ∈ ball j ((14 * Δ + 4 * 10) * ρ j)) (hΔ : 3 ≤ Δ) (hb : b ≤ 1 / (1000 * Δ))
    {E₀ : ℝ} (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ∀ z, dist z i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ < E₀) :
    0 ≤ σc ∧ ∃ w₀ : TangentSpace 𝓘(ℝ, E3) x, g.inner x w₀ w₀ = 1 ∧
      1 - (γ + σc + E₀ + b) ≤ ρ j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w₀ ∧
      1 - (γ + σc + E₀ + b) ≤
        A (ρ i • mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w₀) 0 := by
  have hri := hρ i
  have hrj := hρ j
  have hrj2 : 99 / 100 * ρ i < ρ j := by have := hs.1; rwa [lt_div_iff₀ hri] at this
  have hγ0 := circle_adaptation_error_nonneg P hi
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; exact mul_pos (by norm_num) (hρ i))
    exact (norm_nonneg _).trans this.le
  have hbpos : 0 < b := by
    obtain ⟨Y, mY, q, f, -⟩ := exists_edgeRawCoord P hj
    exact @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ f
  have hΔ0 : 0 < Δ := by linarith
  have hbinv : 1000 * Δ ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hbpos]
    rwa [one_div] at hb
  have hb1 : b ≤ 1 / 1000 := hb.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hxjd : dist x j < (14 * Δ + 4 * 10) * ρ j := mem_ball.mp hxj
  obtain ⟨y, hdxy, hlift, hyj⟩ := exists_edge_raw_lift P hj (t := 200 * Δ) hxjd
    (by positivity) (by linarith)
  have hD1 : (200 * Δ - 3 * b) * ρ j ≤ dist x y := by
    have h' : 200 * Δ - 3 * b ≤ (ρ j)⁻¹ * dist x y := by linarith [(abs_le.mp hdxy).1]
    have := (le_inv_mul_iff₀ hrj).mp h'
    linarith
  have hD2 : dist x y ≤ (200 * Δ + 3 * b) * ρ j := by
    have h' : (ρ j)⁻¹ * dist x y ≤ 200 * Δ + 3 * b := by linarith [(abs_le.mp hdxy).2]
    have := (inv_mul_le_iff₀ hrj).mp h'
    linarith
  have hDpos : 0 < dist x y := lt_of_lt_of_le (by nlinarith only [hΔ, hb1, hrj]) hD1
  have hxy : x ≠ y := fun h => by rw [h, dist_self] at hDpos; exact lt_irrefl _ hDpos
  have h400 : 400 * ρ i ≤ dist x y := by nlinarith only [hD1, hrj2, hri, hrj, hΔ, hb1]
  obtain ⟨w₀, hw₀, hseg⟩ := exists_unit_speed_minimizing_segment_rescaled g hmetric hxy
  obtain ⟨z, hxz, hzy, hgz⟩ := hseg (400 * ρ i) (by positivity) h400
  obtain ⟨y', -, hy'y, hgy⟩ := hseg (dist x y) dist_nonneg le_rfl
  have hyy : y' = y := dist_le_zero.mp (by linarith)
  rw [hyy] at hgy
  have hx100 : x ∈ ball j (100 * Δ * ρ j) := by rw [mem_ball]; nlinarith only [mem_ball.mp hxj, hΔ, hrj]
  have hy1000 : y ∈ ball j (1000 * Δ * ρ j) := by
    rw [mem_ball]
    have h' : (ρ j)⁻¹ * dist y j < 1000 * Δ := by linarith
    have := (inv_mul_lt_iff₀ hrj).mp h'
    linarith
  obtain ⟨hown, hσc⟩ := edge_own_test_saturation P hj hx100 hy1000 hΔ hbpos hb1 hD1
    hD2 hlift w₀ hw₀ hgy
  have href := edge_reference_saturation P hi hj hs hx hxjd hΔ hbinv hbpos.le hb1 hdxy hyj
      hlift hxz
    hzy
    w₀ hw₀ hgz A hA hTR
  exact ⟨hσc, w₀, hw₀, by linarith, by linarith⟩

theorem edgeRaw_derivative_comparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.edgeB.centres)
    (hs : ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100)) {x : X} (hx : x ∈ ball i (10 * ρ i))
    (hxj : x ∈ ball j ((14 * Δ + 4 * 10) * ρ j)) (hΔ : 3 ≤ Δ) (hb : b ≤ 1 / (1000 * Δ))
    {E₀ : ℝ} (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ∀ z, dist z i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j z) -
        A (circleRawCoord P i z) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ < E₀)
    (w : TangentSpace 𝓘(ℝ, E3) x) :
    ‖(ρ j / ρ i) • EuclideanSpace.single 0 (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w) -
        A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
      2 * Real.sqrt (4 * (γ + σc + E₀ + b) + (γ + σc + E₀ + b) ^ 2) *
        Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hrj := hρ j
  let _ := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr hri)
  have hnorm : ∀ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ = Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) :=
    norm_tangent_radialScaled g hri x
  have hγ0 := circle_adaptation_error_nonneg P hi
  have hE0 : 0 ≤ E₀ := by
    have := hTR i (by rw [dist_self]; exact mul_pos (by norm_num) (hρ i))
    exact (norm_nonneg _).trans this.le
  have hbpos : 0 < b := by
    obtain ⟨Y, mY, q, f, -⟩ := exists_edgeRawCoord P hj
    exact @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _ f
  obtain ⟨hσc, -⟩ := edgeRaw_component_saturation P hi hj hs hx hxj hΔ hb A hA hTR
  set ε' := γ + σc + E₀ + b with hε'
  have hε0 : 0 ≤ ε' := by positivity
  have hxi : x ∈ ball i (200 * ρ i) := by
    rw [mem_ball]; linarith only [mem_ball.mp hx, hri]
  have hx100 : x ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]; nlinarith only [mem_ball.mp hxj, hΔ, hrj]
  set f : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ¹ := (ρ j / ρ i) •
    (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x).smulRight (EuclideanSpace.single (0 : Fin 1) (1 :
        ℝ))
    with hfdef
  set gg : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ² :=
    mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x with hgdef
  have hfv : ∀ v, f v = (ρ j / ρ i) • EuclideanSpace.single 0
      (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x v) := fun v => by
    rw [hfdef, smul_apply, EuclideanSpace.smulRight_single_apply]
  have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.edgeB.coord j) x :=
    ((EdgeFamilyOn.contMDiffOn_coord P.edgeB hj).contMDiffAt (isOpen_ball.mem_nhds hx100)
      ).mdifferentiableAt (by simp)
  have hlipd : ∀ v, |mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x v| ≤
      (1 + σc) / ρ j * Real.sqrt (g.inner x v v) := fun v =>
    Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ x) hdiff
      (fun y _ z _ => EdgeFamilyOn.coord_lipschitz_of_nonneg P.edgeB
        (by linarith only [hσc]) hj y z) v
  have hrows : ∀ a : Fin 1, ‖(EuclideanSpace.proj a : StrongDual ℝ ℝ¹).comp f‖ ≤ 1 + ε' := by
    intro a
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hε0]) fun v => ?_
    have hfa : ((EuclideanSpace.proj a : StrongDual ℝ ℝ¹).comp f) v =
        (ρ j / ρ i) * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x v := by
      fin_cases a
      change (f v) 0 = _
      rw [hfv]
      simp
    rw [hfa, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hrj hri), hnorm v]
    have hsq : (ρ j / ρ i) * ((1 + σc) / ρ j * Real.sqrt (g.inner x v v)) =
        (1 + σc) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hri).le]
      field_simp
    have hv0 := Real.sqrt_nonneg ((ρ i)⁻¹ ^ 2 * g.inner x v v)
    calc ρ j / ρ i * |mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x v|
        ≤ ρ j / ρ i * ((1 + σc) / ρ j * Real.sqrt (g.inner x v v)) :=
          mul_le_mul_of_nonneg_left (hlipd v) (div_pos hrj hri).le
      _ = (1 + σc) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := hsq
      _ ≤ (1 + ε') * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
          have : 1 + σc ≤ 1 + ε' := by linarith only [hγ0, hE0, hbpos, hε']
          exact mul_le_mul_of_nonneg_right this hv0
  have hgb : ‖gg‖ ≤ 1 + ε' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hε0]) fun v => ?_
    have h := circleAdapted_gram_upper_local P hγ0 hi hxi v
    rw [hnorm v]
    have hv0 := Real.sqrt_nonneg ((ρ i)⁻¹ ^ 2 * g.inner x v v)
    calc ‖gg v‖ ≤ (1 + γ) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := h
      _ ≤ (1 + ε') * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x v v) := by
          have : 1 + γ ≤ 1 + ε' := by linarith only [hσc, hE0, hbpos, hε']
          exact mul_le_mul_of_nonneg_right this hv0
  have htests : ∀ a : Fin 1, ∃ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖w‖ = 1 ∧ 1 - ε' ≤ f w a ∧ 1 - ε' ≤ A (gg w) a := by
    intro a
    obtain ⟨-, w₀, hw₀, h1, h2⟩ := edgeRaw_component_saturation P hi hj hs hx hxj hΔ hb A hA
        hTR
    refine ⟨ρ i • w₀, ?_, ?_, ?_⟩
    · rw [hnorm, SmoothRiemannianMetric.metric_inner_smul_self, hw₀]
      have : (ρ i)⁻¹ ^ 2 * (ρ i ^ 2 * 1) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    · fin_cases a
      change 1 - ε' ≤ (f (ρ i • w₀)) 0
      rw [hfv, map_smul, smul_eq_mul]
      have he : ((ρ j / ρ i) • EuclideanSpace.single (0 : Fin 1)
          (ρ i * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w₀) : ℝ¹) 0 =
          ρ j * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w₀ := by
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
      (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w) -
        A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w) := by
    rw [sub_apply, hfv]
    rfl
  rw [← hfw]
  exact hw.trans (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _))

theorem edgeRaw_value_comparison
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (hγ : 0 ≤ γ) {i j : X} (hi : i ∈ P.circle.centres) (hj : j ∈ P.edgeB.centres) {x : X}
    (hx : x ∈ ball i (10 * ρ i)) (hx100 : x ∈ ball j (100 * Δ * ρ j)) {E₀ : ℝ}
    (A : ℝ² →L[ℝ] ℝ¹) (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    (hTR : ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j x) -
        A (circleRawCoord P i x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ < E₀) :
    ‖(ρ j / ρ i) • EuclideanSpace.single 0 (P.edgeB.coord j x) -
        A (circleCoord P i hi x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ <
      ρ j / ρ i * (μ * Δ) + E₀ + γ := by
  have hxi : x ∈ ball i (200 * ρ i) := by
    rw [mem_ball]; linarith only [mem_ball.mp hx, hρ i]
  have hvj := edge_value_error_le P hj hx100
  have hvi : ‖circleCoord P i hi x - circleRawCoord P i x‖ < γ := by
    have h := (coord_sub_split_lt_and_lipschitz P hγ hi).1 x hxi
    rw [circleRawCoord_eq_of_mem_centres P hi]
    exact h
  have hs0 : 0 < ρ j / ρ i := div_pos (hρ j) (hρ i)
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  set uj := edgeRawCoord P j
  set ηj := P.edgeB.coord j
  have hdec : (ρ j / ρ i) • EuclideanSpace.single 0 (ηj x) -
      A (circleCoord P i hi x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (uj i) =
      (ρ j / ρ i) • EuclideanSpace.single 0 (ηj x - uj x) +
        ((ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i)) -
        A (circleCoord P i hi x - circleRawCoord P i x) := by
    have hsub : (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹) =
        EuclideanSpace.single 0 (ηj x) - EuclideanSpace.single 0 (uj x) :=
      PiLp.single_sub 2 (0 : Fin 1)
    rw [map_sub, hsub, smul_sub]
    abel
  rw [hdec]
  have h3 : ‖A (circleCoord P i hi x - circleRawCoord P i x)‖ < γ := by
    refine lt_of_le_of_lt ?_ hvi
    exact (A.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans_eq (one_mul _))
  have h1 : ‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹)‖ ≤ ρ j / ρ i * (μ * Δ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, PiLp.norm_single, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hvj.le hs0.le
  calc _ ≤ ‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹) +
        ((ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i))‖ +
        ‖A (circleCoord P i hi x - circleRawCoord P i x)‖ := norm_sub_le _ _
    _ ≤ (‖(ρ j / ρ i) • (EuclideanSpace.single 0 (ηj x - uj x) : ℝ¹)‖ +
        ‖(ρ j / ρ i) • EuclideanSpace.single 0 (uj x) - A (circleRawCoord P i x) -
          (ρ j / ρ i) • EuclideanSpace.single 0 (uj i)‖) +
        ‖A (circleCoord P i hi x - circleRawCoord P i x)‖ := by
        gcongr; exact norm_add_le _ _
    _ < ρ j / ρ i * (μ * Δ) + E₀ + γ := by linarith only [h1, hTR, h3]

theorem edge_constant_comparison {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Δ : ℝ, 3 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
          vs U₁ U₂ Ue₁ Ue₂),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → γ ≤ γ₀ → b ≤ η₁ → σc ≤ θ ^ 2 / 1000 →
      μ * Δ ≤ θ / 100 → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres), ∀ j ∈ P.edgeB.centres,
        (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
          (∀ x, dist x i < 1000 * ρ i →
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j x) -
              A (circleRawCoord P i x) -
              (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ <
              θ ^ 2 / 2000) ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 (P.edgeB.coord j x) -
                A (circleCoord P i hi x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ ≤
              θ / 2 ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x
                  w) -
                  A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
                θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hE₀ : (0 : ℝ) < θ ^ 2 / 2000 := by positivity
  obtain ⟨σ₁, hσ₁, hσ₁1, h1⟩ := pair_complete hE₀ hν hν1 (j := 1) le_rfl one_le_two
  refine ⟨σ₁, hσ₁, hσ₁1, θ ^ 2 / 1000, by positivity, fun Δ hΔ => ?_⟩
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨η, hη, hk1⟩ := h1 (10 + 2 * (14 * Δ)) (by positivity)
  refine ⟨min η (min (θ ^ 2 / 2000) (1 / (1000 * Δ))), lt_min hη (lt_min hE₀ (by positivity)), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂
      Ue₁ Ue₂ P hΛ hμ hτ
    hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσc hμΔ hσL i hi j hj hmeet
  have hγ0 := circle_adaptation_error_nonneg P hi
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith only [hθ, hθ1]
  have hbη : b ≤ η := hb.trans (min_le_left _ _)
  have hbθ : b ≤ θ ^ 2 / 2000 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbΔ : b ≤ 1 / (1000 * Δ) := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsec₁ := sectionalBoundedBelowAt_of_buffer P hσ₁ (by linarith only [hσ₁1]) hσL i
    (P.circle.centres_subset hi).1
  have hno := CircleFamilyOn.no_three P.circle hi hν3 hβ3
  obtain ⟨-, -, -, hedge, -, -⟩ := active_support_ncard_sum_le_and_local_geometry P hΛ (by linarith) hμ hτ hLΛ hLmax he hT
      i
  obtain ⟨hratio, hdist, hsub1, -, -⟩ := hedge j hj hmeet
  obtain ⟨-, -, -, hE1, -⟩ := active_support_comparison_row P hΛ (by linarith) hμ hτ hLΛ hLmax he hT hγ0 hi
  obtain ⟨hs, -⟩ := hE1 j hj hmeet
  let Ai := P.circleAdapted i hi
  obtain ⟨Y, mY, q, f, hf⟩ := exists_edgeRawCoord P hj
  obtain ⟨f', hf'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split f
  obtain ⟨A, hA, hal⟩ := @hk1 X mX _ _ _ _ g hmetric i j (ρ i) (ρ j) (hρ i) (hρ j) hratio.1
    hratio.2 (by rw [dist_comm]; linarith) hsec₁ hno Y Ai.Y mY Ai.instY q Ai.a b (β 2) hbη hβ2σ f'
    Ai.split
  have hTR : ∀ x, dist x i < 1000 * ρ i →
      ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j x) -
        A (circleRawCoord P i x) -
        (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRawCoord P j i)‖ <
        θ ^ 2 / 2000 := by
    intro x hx
    rw [circleRawCoord_eq_of_mem_centres P hi, ← hf x, ← hf i]
    have h := hal x hx
    rw [hf' x, hf' i] at h
    exact h
  refine ⟨A, hA, hTR, fun x hx => ⟨?_, fun w => ?_⟩⟩
  · have hxj : x ∈ ball j ((14 * Δ + 4 * 10) * ρ j) := hsub1 hx
    have hx100 : x ∈ ball j (100 * Δ * ρ j) := by
      rw [mem_ball]; nlinarith only [mem_ball.mp hxj, hρ j, hΔ]
    have hv := edgeRaw_value_comparison P hγ0 hi hj hx hx100 A hA
      (hTR x (by linarith only [mem_ball.mp hx, hρ i]))
    have hs2 : ρ j / ρ i < 101 / 100 := hs.2
    have hs0 : 0 ≤ ρ j / ρ i := (div_pos (hρ j) (hρ i)).le
    have hμ0 : 0 ≤ μ * Δ := by
      have := edge_value_error_le P hj hx100
      exact (abs_nonneg _).trans this.le
    have : ρ j / ρ i * (μ * Δ) ≤ 101 / 100 * (θ / 100) := by
      exact mul_le_mul hs2.le hμΔ hμ0 (by norm_num)
    linarith only [hv, this, hγ, hθ2, hθ]
  · have hxj : x ∈ ball j ((14 * Δ + 4 * 10) * ρ j) := hsub1 hx
    have hd := edgeRaw_derivative_comparison P hi hj hs hx hxj hΔ hbΔ A hA hTR w
    have hbpos : 0 < b := by
      exact @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _ f
    obtain ⟨hσc0, -⟩ := edgeRaw_component_saturation P hi hj hs hx hxj hΔ hbΔ A hA hTR
    set ε' := γ + σc + θ ^ 2 / 2000 + b with hε'
    have hε0 : 0 ≤ ε' := by positivity
    have hb := riesz_sqrt_two_budget hθ hθ1 (ε := ε') hε0 (by linarith)
    have hmono : 2 * Real.sqrt (4 * ε' + ε' ^ 2) ≤ 2 * Real.sqrt (2 * (4 * ε' + ε' ^ 2)) := by
      have : 4 * ε' + ε' ^ 2 ≤ 2 * (4 * ε' + ε' ^ 2) := by nlinarith only [hε0, sq_nonneg ε']
      have := Real.sqrt_le_sqrt this
      linarith only [this]
    exact hd.trans (mul_le_mul_of_nonneg_right (hmono.trans hb) (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Collapse
