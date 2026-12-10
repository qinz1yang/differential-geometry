module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithEdgeFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimRaw
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimRawAlignment
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

namespace SlimCentreOn

variable {β₁ : ℝ} {j : X}

theorem cutoff_eq_one (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (hΔ : 0 < Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) {x : X} (hx : x ∈ ball j (2 * (Δ * ρ j))) : c.cutoff x = 1 := by
  have hd : (ρ j)⁻¹ * dist x j < 2 * Δ :=
    inv_mul_dist_lt_of_mem_ball (hρ j) (by rwa [← mul_assoc] at hx)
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
  exact P.cutoff_eq_one_of_dist_lt hΔ hσs (by linarith) hd

end SlimCentreOn

theorem slim_list_mem_self
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) {i : X} (hi : i ∈ L.slim.centres) :
    i ∈ slimList L.slim i := by
  refine ⟨hi, i, ?_, mem_ball_self (by have := hρ i; positivity)⟩
  apply subset_tsupport
  have h1 : L.slim.cutoff i i = 1 := by
    rw [L.slim.cutoff_eq_centre_cutoff_of_mem hi]
    exact (L.slim.centre i hi).cutoff_eq_one hΔ hσs hσs1
      (mem_ball_self (by have := hρ i; positivity))
  rw [Function.mem_support, h1]
  exact one_ne_zero

theorem slim_list_bounds (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {i j : X}
    (hj : j ∈ slimList L.slim i) :
    j ∈ L.slim.centres ∧ 99 / 100 < ρ j / ρ i ∧ ρ j / ρ i < 101 / 100 ∧
      dist i j < 2 * (1000000 * Δ) * ρ i := by
  have hΛc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  obtain ⟨hjc, x, hx1, hx2⟩ := hj
  have h1 := L.slim.tsupport_cutoff_subset j
  have hxj : x ∈ closedBall j (95 / 100 * (1000000 * Δ) * ρ j) := by
    refine _root_.Metric.closedBall_subset_closedBall ?_ (h1 hx1)
    have := hρ j
    nlinarith
  have hb : 250 * (((Real.toNNReal Λ : NNReal) : ℝ) * (95 / 100 * (1000000 * Δ))) ≤ 1 := by
    rw [hΛc]; nlinarith
  obtain ⟨hs1, hs2, hd, -⟩ := DifferentialGeometry.Geometry.Metric.support_meeting_sharp_bounds L.lipschitz_scale (hρ i) (hρ j)
    (a := 95 / 100 * (1000000 * Δ)) (c := 95 / 100 * (1000000 * Δ)) (by positivity)
    (by positivity) hb hb ⟨x, hxj, hx2⟩
  refine ⟨hjc, hs1, hs2, hd.trans_le ?_⟩
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1000000 * Δ) (hρ i).le
  nlinarith

theorem reference_comparison (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁) {δ : ℝ} (hΔ : 1 ≤ Δ)
    (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δ / 100)) {i : X} (hi : i ∈ S.centres) :
    letI := (S.centre i hi).instZ
    100 * (1000000 * Δ) ≤ (β 1)⁻¹ ∧
      (∀ x ∈ ball i (100 * (1000000 * Δ) * ρ i), ∀ x' ∈ ball i (100 * (1000000 * Δ) * ρ i),
        |dist (splitMap (S.centre i hi) x) (splitMap (S.centre i hi) x') -
          (ρ i)⁻¹ * dist x x'| ≤ δ) ∧
      ∀ y, dist y (splitMap (S.centre i hi) i) < 20 * (1000000 * Δ) →
        ∃ x ∈ ball i (21 * (1000000 * Δ) * ρ i), dist y (splitMap (S.centre i hi) x) < δ := by
  let _ := (S.centre i hi).instZ
  have hri := hρ i
  obtain ⟨h1, h2, h3⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.distortion_and_coverage_on_ball X (S.centre i hi).Z
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i (S.centre i hi).z (β 1) δ (1000000 * Δ)
    (by linarith) (S.centre i hi).split hβ
  have hball : ∀ r : ℝ, ∀ x, x ∈ ball i (r * ρ i) ↔
      x ∈ @ball X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).toPseudoMetricSpace i r := by
    intro r x
    change dist x i < r * ρ i ↔ (ρ i)⁻¹ * dist x i < r
    rw [inv_mul_lt_iff₀ hri, mul_comm]
  refine ⟨h1, fun x hx x' hx' => h2 x ((hball _ x).mp hx) x' ((hball _ x').mp hx'),
    fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h3 y hy
  exact ⟨x, (hball _ x).mpr hx, hxy⟩

theorem exists_raw_alignment {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ)
        (U₁ U₂ Ue₁ Ue₂ : Set X)
        (Q : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        ∀ i ∈ Q.slim.centres, ∀ j ∈ slimList Q.slim i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
          ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
            |ρ j / ρ i * slimRaw Q.slim j x - a * slimRaw Q.slim i x -
              ρ j / ρ i * slimRaw Q.slim j i| < E := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  set H : ℝ := 30 * (1000000 * Δ) with hH
  set τ : ℝ := min (E / 100) (1 / (2 * (H + 1))) with hτ
  obtain ⟨hτ0, hτ1, ha0, ha, ha2, hτE, hHτ⟩ := kleinerLott_reference_parameters hΔ hE hH hτ
  have hkn : (1 : ℕ) ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨σ, hσ, hσ1, hprop⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_scaled_raw_coisometry_parameter_riemannian.{0}
    (E := E3) (H := E3) (I := 𝓘(ℝ, E3)) (j := 1) (k := 1) le_rfl le_rfl hkn hτ0 hτ1 hβ₂ hβ₂1
    ha0 ha ha2
  obtain ⟨η, hη, hprop⟩ := hprop (2 * (1000000 * Δ)) (by positivity)
  have hH1 : 0 < 1 / (2 * (H + 1)) := by positivity
  refine ⟨σ⁻¹, min η (min (σ / 3) (1 / (2 * (H + 1)))), inv_pos.mpr hσ,
    lt_min hη (lt_min (by positivity) hH1), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τf γ δ εr e T V vs U₁ U₂
    Ue₁ Ue₂ Q hβ2 hβ1 hLc hΛ hLΛ i hi j hj
  have hri := hρ i
  have hrj := hρ j
  obtain ⟨hjc, hs1, hs2, hd⟩ := slim_list_bounds Q hΔ0 hΛ hLΛ hj
  have hβη : β 1 ≤ η := hβ1.trans (min_le_left _ _)
  have hβσ : 3 * β 1 ≤ σ := by
    have := hβ1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hβH : β 1 ≤ 1 / (2 * (H + 1)) :=
    hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmR := DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale g hmetric hri
  set gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hri) 2) g with hgR
  have hsecR : ∀ y, (ρ i)⁻¹ * dist y i < σ⁻¹ → SectionalBoundedBelowAt gR y (-σ) := by
    intro y hy
    have hy' : y ∈ ball i (σ⁻¹ * ρ i) := by
      rw [mem_ball]
      rw [inv_mul_lt_iff₀ hri] at hy
      linarith only [hy]
    have hb := Q.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hLc i (Q.slim.centres_subset hi).1 y hy'
    rw [hgR, SectionalBoundedBelowAt.scaleMetric_iff]
    refine hb.mono ?_
    have hσ2 : σ ^ 2 ≤ σ := by nlinarith only [hσ, hσ1]
    have he : -((σ⁻¹ * ρ i) ^ 2)⁻¹ = -(σ ^ 2 * (ρ i)⁻¹ ^ 2) := by
      rw [mul_pow, mul_inv, inv_pow, inv_inv, ← inv_pow]
    rw [he]
    have hr2 : 0 ≤ (ρ i)⁻¹ ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hσ2 hr2]
  have hstrat := (Q.slim.centres_subset hi).2.1
  have hrank := (DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_iff.mp hstrat).2.2 2 (by norm_num) (by norm_num)
  rw [hβ2] at hrank
  have hdR : (ρ i)⁻¹ * dist i j ≤ 2 * (1000000 * Δ) := by
    rw [inv_mul_le_iff₀ hri]
    linarith only [hd]
  set c : ℝ := ρ j / ρ i with hcdef
  have hc : 0 < c := div_pos hrj hri
  have hcmin : (1 / 2 : ℝ) ≤ c := by linarith only [hs1]
  have hcmax : c ≤ 2 := by linarith only [hs2]
  let Si := Q.slim.centre i hi
  let Sj := Q.slim.centre j hjc
  let _ := Si.instZ
  let _ := Sj.instZ
  let ψ := @KleinerLottApprox.mapTargetIsometryAt X (WithLp 2 (ℝ × Si.Z)) (WithLp 2 (E1 × Si.Z))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ i (WithLp.toLp 2 ((0 : ℝ), Si.z)) (β 1) Si.split
    (realProdIso Si.Z) (WithLp.toLp 2 ((0 : E1), Si.z)) (realProdIso_zero Si.z)
  let φ₀ := @KleinerLottApprox.mapTargetIsometryAt X (WithLp 2 (ℝ × Sj.Z)) (WithLp 2 (E1 × Sj.Z))
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ j (WithLp.toLp 2 ((0 : ℝ), Sj.z)) (β 1) Sj.split
    (realProdIso Sj.Z) (WithLp.toLp 2 ((0 : E1), Sj.z)) (realProdIso_zero Sj.z)
  have hmetq : mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj) =
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).rescale c⁻¹ (inv_pos.mpr hc) :=
    (MetricSpace.rescale_inv_ratio mX hri hrj).symm
  obtain ⟨φ, hφ⟩ := KleinerLottApprox.exists_kleinerLott_of_metric_eq hmetq φ₀
  have hcomp : @CompleteSpace X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).toUniformSpace :=
    (mX.rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr hri)).mpr ‹CompleteSpace X›
  have hsig : @SigmaCompactSpace X
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).toUniformSpace.toTopologicalSpace :=
    ‹SigmaCompactSpace X›
  obtain ⟨Λ₁, hΛ₁, hal⟩ := @hprop X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ hsig hcomp gR hmR i
    (fun y hy => hsecR y hy) hrank Sj.Z Si.Z _ _ Sj.z Si.z j (β 1) (β 1) c hc hcmin hcmax hdR hβη
    hβσ φ ψ
  obtain ⟨a, ha1, hlin⟩ := coisometry_fin_one Λ₁ hΛ₁
  refine ⟨a, ha1, fun x hx => ?_⟩
  have hxR : (ρ i)⁻¹ * dist x i < H := by
    rw [inv_mul_lt_iff₀ hri]
    have : dist x i < 30 * (1000000 * Δ) * ρ i := hx
    rw [hH]
    linarith only [this]
  have hb0 : 0 < β 1 := @KleinerLottApprox.error_pos X (WithLp 2 (ℝ × Si.Z))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1) Si.split
  have hβinv : 2 * (H + 1) ≤ (β 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb0]
    simpa only [one_div] using hβH
  have hui : |slimRaw Q.slim i x| ≤ H + 1 := by
    rw [slim_raw_of_mem Q.slim hi]
    have hdist := @KleinerLottApprox.distortion X (WithLp 2 (ℝ × Si.Z))
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1) Si.split x
      (show (ρ i)⁻¹ * dist x i < (β 1)⁻¹ by linarith only [hxR, hβinv, hΔ, hH]) i
      (show (ρ i)⁻¹ * dist i i < (β 1)⁻¹ by rw [dist_self, mul_zero]; positivity)
    have hdii : (ρ i)⁻¹ * dist i i = 0 := by rw [dist_self, mul_zero]
    change |dist (splitMap Si x) (splitMap Si i) - (ρ i)⁻¹ * dist x i| ≤ β 1 at hdist
    rw [split_map_center] at hdist
    have hfst := WithLp.dist_fst_le (splitMap Si x) (WithLp.toLp 2 ((0 : ℝ), Si.z))
    rw [Real.dist_eq] at hfst
    change |(splitMap Si x).fst - 0| ≤ _ at hfst
    rw [sub_zero] at hfst
    have hb1 : β 1 ≤ 1 := by
      have : 1 / (2 * (H + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [hΔ, hH]
      linarith only [hβH, this]
    linarith only [hfst, hxR, hb1, (abs_le.mp hdist).2]
  have hxτ : (ρ i)⁻¹ * dist x i < τ⁻¹ := hxR.trans hHτ
  have hψx : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1)
      ψ x).fst = realFinOneIso (slimRaw Q.slim i x) := by
    rw [slim_raw_of_mem Q.slim hi]
    rfl
  have hφx : ∀ y, (@KleinerLottApprox.toFun X _
      ((mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).rescale c⁻¹ (inv_pos.mpr hc)) _ j _ (β 1) φ y).fst =
        realFinOneIso (slimRaw Q.slim j y) := by
    intro y
    rw [hφ, slim_raw_of_mem Q.slim hjc]
    rfl
  have hnorm : ‖(@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1)
      ψ x).fst‖ ≤ H + 1 := by
    rw [hψx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    exact hui
  have hmain := hal x hxτ hnorm
  rw [hψx, hφx, hφx, hlin] at hmain
  have hrw : c • realFinOneIso (slimRaw Q.slim j x) -
      realFinOneIso (a * slimRaw Q.slim i x) - c • realFinOneIso (slimRaw Q.slim j i) =
      realFinOneIso (c * slimRaw Q.slim j x - a * slimRaw Q.slim i x -
        c * slimRaw Q.slim j i) := by
    rw [map_sub, map_sub, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul]
  rw [hrw, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at hmain
  exact hmain.trans_lt hτE

theorem LocalChartFamilyWithEdgeFamilyOn.slim_value_sgpRaw {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ P.slim.centres) {x : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) :
    |(P.slim.centre j hj).coord x - slimRaw P.slim j x| < vs := by
  rw [slim_raw_of_mem P.slim hj]
  exact P.slim_value j hj x hx

end DifferentialGeometry.Geometry.Collapse
