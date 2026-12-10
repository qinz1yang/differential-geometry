module

public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleGram
public import DifferentialGeometry.Geometry.Collapse.Fibration.RawAlignment
public import DifferentialGeometry.Geometry.Geodesic.Rescaling
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts
public import DifferentialGeometry.Analysis.Normed.LinearMap.Bounds
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct

public section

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
  [CompactSpace X]

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

local instance instMetricSpaceNComparisonTools
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNComparisonTools
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCComparisonTools
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

omit [CompactSpace X] in
theorem norm_tangent_radialScaled (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) {R : ℝ}
    (hR : 0 < R) (x : X) (w : TangentSpace 𝓘(ℝ, E3) x) :
    letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
    ‖w‖ = Real.sqrt (R⁻¹ ^ 2 * g.inner x w w) := by
  let _ := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  have h := isMetricNorm_of_riemannianBundle (I := 𝓘(ℝ, E3)) (M := X)
    (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) x w
  rw [scaleMetric_inner, ← ofReal_norm] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (Real.sqrt_nonneg _)).mp h

theorem saturation_scalar {c q r γ E₀ β : ℝ} (hq : 1 / (400 + 3 * β) ≤ q)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 1000) (hE0 : 0 ≤ E₀) (hE : E₀ ≤ 1)
    (hr : |r| ≤ 2 * E₀ + 2 * β) (hc : |c - q * (400 + r)| ≤ γ) :
    1 - (γ + E₀ + β) ≤ c := by
  have hden : 0 < 400 + 3 * β := by linarith
  have hfrac : 1 - (5 * β + 2 * E₀) / (400 + 3 * β) =
      (1 / (400 + 3 * β)) * (400 - 2 * E₀ - 2 * β) := by
    field_simp
    ring
  have h400 : 1 - (5 * β + 2 * E₀) / (400 + 3 * β) ≤ q * (400 - 2 * E₀ - 2 * β) := by
    rw [hfrac]
    exact mul_le_mul_of_nonneg_right hq (by linarith)
  have hsmall : (5 * β + 2 * E₀) / (400 + 3 * β) ≤ E₀ + β := by
    rw [div_le_iff₀ hden]
    have h0 : 0 ≤ E₀ * (398 + 3 * β) + β * (395 + 3 * β) := by positivity
    linarith only [h0]
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hlow : q * (400 - 2 * E₀ - 2 * β) ≤ q * (400 + r) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hr).1]) hq0
  linarith [(abs_le.mp hc).1]

theorem reference_component_vector {ξ v Wy Wx : EuclideanSpace ℝ (Fin 2)} {q γ β : ℝ}
    (hξ : ‖ξ‖ = 1) (hl : ‖Wy - Wx - (400 : ℝ) • ξ‖ < 2 * β) (ht : ‖v - q • (Wy - Wx)‖ < γ) :
    ∃ r : ℝ, |r| ≤ 2 * β ∧ |inner ℝ v ξ - q * (400 + r)| ≤ γ := by
  set e' := Wy - Wx - (400 : ℝ) • ξ with he'
  refine ⟨inner ℝ e' ξ, ?_, ?_⟩
  · have := abs_real_inner_le_norm e' ξ
    rw [hξ, mul_one] at this
    linarith
  · have hdec : q • (Wy - Wx) = q • ((400 : ℝ) • ξ + e') := by rw [he', add_sub_cancel]
    rw [hdec] at ht
    have h1 := abs_real_inner_le_norm (v - q • ((400 : ℝ) • ξ + e')) ξ
    rw [hξ, mul_one] at h1
    have h2 : inner ℝ (v - q • ((400 : ℝ) • ξ + e')) ξ =
        inner ℝ v ξ - q * (400 + inner ℝ e' ξ) := by
      rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hξ]
      ring
    rw [h2] at h1
    exact h1.trans ht.le

theorem circle_reference_lift
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) {x : X} (hx : x ∈ ball i (10 * ρ i))
    (hβ : β 2 ≤ 1 / 1000) (ξ : ℝ²) (hξ : ‖ξ‖ = 1) :
    ∃ y, 397 * ρ i ≤ dist x y ∧ dist x y ≤ (400 + 3 * β 2) * ρ i ∧ dist y i < 415 * ρ i ∧
      ‖circleRaw P i y - circleRaw P i x - (400 : ℝ) • ξ‖ < 2 * β 2 := by
  have hri := hρ i
  let Ai := P.circleAdapted i hi
  let _ := Ai.instY
  have hβpos : 0 < β 2 := @KleinerLottApprox.error_pos X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri))
    _ _ _ _ Ai.split
  have hxR : @dist X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).toDist x i < 10 := by
    rw [MetricSpace.rescale_dist]
    exact inv_mul_dist_lt_of_mem_ball hri hx
  have hroom : 10 + 400 + 2 * β 2 ≤ (β 2)⁻¹ := by
    have : (1000 : ℝ) ≤ (β 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hβpos]; linarith
    linarith
  obtain ⟨y, -, hdxy, hlift, hyi⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_unit_product_lift X Ai.Y (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri))
    Ai.instY 2 i Ai.a (β 2) Ai.split x 10 400 hxR ξ hξ (by norm_num) hroom
  rw [MetricSpace.rescale_dist] at hdxy hyi
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · have h' : 397 ≤ (ρ i)⁻¹ * dist x y := by linarith [(abs_le.mp hdxy).1]
    have := (le_inv_mul_iff₀ hri).mp h'
    linarith
  · have h' : (ρ i)⁻¹ * dist x y ≤ 400 + 3 * β 2 := by linarith [(abs_le.mp hdxy).2]
    have := (inv_mul_le_iff₀ hri).mp h'
    linarith
  · have h' : (ρ i)⁻¹ * dist y i < 415 := by linarith
    have := (inv_mul_lt_iff₀ hri).mp h'
    linarith
  · rw [circleRaw_eq_fst_split P hi, circleRaw_eq_fst_split P hi]
    exact hlift

theorem circle_quality_nonneg
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) : 0 ≤ γ := by
  have hA := (P.circleAdapted i hi).adapted
  have hiB : i ∈ @ball X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace i 200 :=
    @mem_ball_self X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace i 200
      (by norm_num)
  exact (norm_nonneg _).trans (hA i hiB).le

theorem riesz_sqrt_two_budget {θ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 3 * θ ^ 2 / 1000) : 2 * Real.sqrt (2 * (4 * ε + ε ^ 2)) ≤ θ / 2 := by
  have hθsq : θ ^ 2 ≤ θ := by nlinarith only [hθ, hθ1]
  have hε1 : ε ≤ 1 := by linarith only [hε, hθsq, hθ1]
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have h1 : 2 * (4 * ε + ε ^ 2) ≤ (θ / 4) ^ 2 := by
    linarith only [hε, hεsq, sq_nonneg θ]
  have h2 : Real.sqrt (2 * (4 * ε + ε ^ 2)) ≤ θ / 4 := by
    calc Real.sqrt (2 * (4 * ε + ε ^ 2)) ≤ Real.sqrt ((θ / 4) ^ 2) := Real.sqrt_le_sqrt h1
      _ = θ / 4 := Real.sqrt_sq (by positivity)
  linarith only [h2]

theorem exists_scaled_minimizing_seg (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {x y : X}
    (hxy : x ≠ y) :
    ∃ w₀ : TangentSpace 𝓘(ℝ, E3) x, g.inner x w₀ w₀ = 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
      ∃ z : X, dist x z = t ∧ dist z y = dist x y - t ∧ ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := complete_of_compact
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
  have _ : CompleteSpace X := complete_of_compact
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) g := isMetricNorm_of_riemannianBundle g
  have hfin : riemannianEDist 𝓘(ℝ, E3) x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E3)), edist_dist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨v, hv, hlen⟩ := Exponential.minExp_of_ne_top g hEnorm x y
    hfin
  have hdlen : (riemannianEDist 𝓘(ℝ, E3) x y).toReal = dist x y := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E3)), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  rw [hdlen] at hlen
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  have hvpos : 0 < g.inner x v v := Real.sqrt_pos.mp (hlen ▸ hdpos)
  have hvv : g.inner x v v = dist x y ^ 2 := by
    rw [← hlen, Real.sq_sqrt hvpos.le]
  set w₀ : TangentSpace 𝓘(ℝ, E3) x := (dist x y)⁻¹ • v with hw₀def
  have hw₀ : g.inner x w₀ w₀ = 1 := by
    rw [hw₀def, SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    field_simp
  have hgeo : intrinsicGeodesic g hEnorm x w₀ (dist x y) = y := by
    rw [← intrinsicGeodesic_smul g hEnorm x w₀ (dist x y), hw₀def, smul_smul,
      mul_inv_cancel₀ hdpos.ne', one_smul]
    exact hv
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

theorem circle_test_of_scaled
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {j : X} (hj : j ∈ P.circle.centres) {x z : X} (hx : x ∈ ball j (200 * ρ j))
    (hz : z ∈ ball j (201 * 10000 * ρ j)) (hd : 201 * ρ j < dist x z)
    (w₀ : TangentSpace 𝓘(ℝ, E3) x) (hw₀ : g.inner x w₀ w₀ = 1)
    (hgeo : ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := complete_of_compact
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
    ‖ρ j • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w₀ -
      (ρ j / dist x z) • (circleRaw P j z - circleRaw P j x)‖ < γ := by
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
  rw [circleRaw_eq_fst_split P hj, circleRaw_eq_fst_split P hj]
  have hlin : mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x (ρ j • w₀) =
      ρ j • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w₀ := map_smul _ _ _
  have hinv : ((ρ j)⁻¹ * dist x z)⁻¹ = ρ j / dist x z := by
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  change ‖mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x (ρ j • w₀) -
    ((ρ j)⁻¹ * dist x z)⁻¹ • _‖ < γ at hT
  rw [hlin, hinv] at hT
  exact hT

theorem long_test_scalar {T q U σ' ℓ b : ℝ} (hℓ : 5 ≤ ℓ) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 1000)
    (hq : 1 / (ℓ + 3 * b) ≤ q) (hU : ℓ - 2 * b ≤ U) (hT : |T - q * U| < σ') :
    1 - (σ' + b) ≤ T := by
  have hden : 0 < ℓ + 3 * b := by linarith
  have hfrac : 1 - 5 * b / (ℓ + 3 * b) = 1 / (ℓ + 3 * b) * (ℓ - 2 * b) := by
    field_simp
    ring
  have hsmall : 5 * b / (ℓ + 3 * b) ≤ b := by
    rw [div_le_iff₀ hden]
    have h0 : 0 ≤ b * (ℓ - 5 + 3 * b) := mul_nonneg hb0 (by linarith)
    linarith only [h0]
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have h1 : 1 / (ℓ + 3 * b) * (ℓ - 2 * b) ≤ q * (ℓ - 2 * b) :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  have h2 : q * (ℓ - 2 * b) ≤ q * U := mul_le_mul_of_nonneg_left hU hq0
  linarith [(abs_lt.mp hT).1]

theorem rank_one_reference_side (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _)
    {v Wz Wx : ℝ²} {c : ℝ¹} {Uz Ux s E₀ γ G : ℝ}
    (hz : ‖s • EuclideanSpace.single 0 Uz - A Wz - c‖ < E₀)
    (hx : ‖s • EuclideanSpace.single 0 Ux - A Wx - c‖ < E₀) (hgain : G ≤ s * (Uz - Ux))
    (ht : ‖v - (1 / 400 : ℝ) • (Wz - Wx)‖ < γ) :
    (G - 2 * E₀) / 400 - γ ≤ A v 0 := by
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  have hd := DifferentialGeometry.Analysis.norm_sub_sub_lt_of_affine A hz hx
  have h0 := PiLp.norm_apply_le (s • (EuclideanSpace.single 0 Uz - EuclideanSpace.single 0 Ux) -
    A (Wz - Wx) : ℝ¹) 0
  have hc0 : (s • (EuclideanSpace.single 0 Uz - EuclideanSpace.single 0 Ux) - A (Wz - Wx) : ℝ¹) 0 =
      s * (Uz - Ux) - A (Wz - Wx) 0 := by
    simp [mul_sub]
  rw [hc0] at h0
  have hAv : ‖A (v - (1 / 400 : ℝ) • (Wz - Wx))‖ < γ := by
    refine lt_of_le_of_lt ?_ ht
    exact (A.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans_eq (one_mul _))
  have h1 := PiLp.norm_apply_le (A (v - (1 / 400 : ℝ) • (Wz - Wx))) 0
  have hc1 : A (v - (1 / 400 : ℝ) • (Wz - Wx)) 0 = A v 0 - (1 / 400) * A (Wz - Wx) 0 := by
    rw [map_sub, map_smul]
    simp
  rw [hc1] at h1
  rw [Real.norm_eq_abs] at h0 h1
  have h0' := (abs_le.mp h0).2
  have h1' := (abs_le.mp h1).1
  linarith only [h0', h1', hd, hAv, hgain]

theorem zero_gain (A : ℝ² →L[ℝ] ℝ¹)
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) {ξ : ℝ²}
    (hAξ : A ξ = EuclideanSpace.single 0 1) {ay ax E₀ β : ℝ} {Wy Wx : ℝ²}
    (hy : ‖EuclideanSpace.single 0 ay - A Wy‖ < E₀) (hx : ‖EuclideanSpace.single 0 ax - A Wx‖ < E₀)
    (hl : ‖Wy - Wx - (400 : ℝ) • ξ‖ < 2 * β) :
    |ay - ax - 400| ≤ 2 * E₀ + 2 * β := by
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  have hdec : (EuclideanSpace.single 0 (ay - ax - 400) : ℝ¹) =
      (EuclideanSpace.single 0 ay - A Wy) - (EuclideanSpace.single 0 ax - A Wx) +
        A (Wy - Wx - (400 : ℝ) • ξ) := by
    rw [map_sub, map_sub, map_smul, hAξ]
    ext m
    fin_cases m
    simp
    ring
  have h3 : ‖A (Wy - Wx - (400 : ℝ) • ξ)‖ ≤ ‖Wy - Wx - (400 : ℝ) • ξ‖ := by
    calc ‖A (Wy - Wx - (400 : ℝ) • ξ)‖
        ≤ ‖A‖ * ‖Wy - Wx - (400 : ℝ) • ξ‖ := A.le_opNorm _
      _ ≤ 1 * ‖Wy - Wx - (400 : ℝ) • ξ‖ :=
          mul_le_mul_of_nonneg_right hAn (norm_nonneg _)
      _ = ‖Wy - Wx - (400 : ℝ) • ξ‖ := one_mul _
  have hn : ‖(EuclideanSpace.single 0 (ay - ax - 400) : ℝ¹)‖ ≤ 2 * E₀ + 2 * β := by
    rw [hdec]
    calc _ ≤ ‖(EuclideanSpace.single 0 ay - A Wy) - (EuclideanSpace.single 0 ax - A Wx)‖ +
          ‖A (Wy - Wx - (400 : ℝ) • ξ)‖ := norm_add_le _ _
      _ ≤ (‖EuclideanSpace.single 0 ay - A Wy‖ + ‖EuclideanSpace.single 0 ax - A Wx‖) +
          ‖Wy - Wx - (400 : ℝ) • ξ‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * E₀ + 2 * β := by linarith
  rwa [PiLp.norm_single, Real.norm_eq_abs] at hn

end DifferentialGeometry.Geometry.Collapse
