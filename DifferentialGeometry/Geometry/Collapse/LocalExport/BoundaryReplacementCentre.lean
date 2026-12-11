module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem bcf02_slim_exclusion_scalar_BCF2K
    (Δ Λ σs rp rk dpk dqp dqk c : ℝ)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hσs1 : σs ≤ 1 / 100) (hrk : 0 < rk)
    (hscale : |rp - rk| ≤ Λ * dpk) (hpk : dpk < 2 * (Δ * rk))
    (hqp : dqp < 6 * Δ * rp) (htriangle : dqk ≤ dqp + dpk)
    (hcoord : |c| ≤ (1 + σs) * rk⁻¹ * dqk) (hdqk : 0 ≤ dqk) :
    dqk < 9 * Δ * rk ∧ |c| < 10 * Δ := by
  have hcoeff : 1 + 2 * (Δ * Λ) ≤ 7 / 6 := by
    have hsmall : 2 * (Δ * Λ) ≤ 1 / 5000 := by
      calc
        2 * (Δ * Λ) = (1 / 50) * (100 * Δ * Λ) := by ring
        _ ≤ (1 / 50) * (1 / 100) :=
          mul_le_mul_of_nonneg_left hΔΛ (by norm_num)
        _ = 1 / 5000 := by norm_num
    calc
      1 + 2 * (Δ * Λ) ≤ 1 + 1 / 5000 := add_le_add le_rfl hsmall
      _ ≤ 7 / 6 := by norm_num
  have hρp : rp ≤ 7 / 6 * rk := by
    calc
      rp = rk + (rp - rk) := by rw [add_comm, sub_add_cancel]
      _ ≤ rk + Λ * dpk := add_le_add le_rfl (abs_le.mp hscale).2
      _ ≤ rk + Λ * (2 * (Δ * rk)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpk.le hΛ)
      _ = (1 + 2 * (Δ * Λ)) * rk := by ring
      _ ≤ 7 / 6 * rk := mul_le_mul_of_nonneg_right hcoeff hrk.le
  have hscaled : 6 * Δ * rp ≤ 7 * Δ * rk := by
    calc
      6 * Δ * rp ≤ 6 * Δ * (7 / 6 * rk) :=
        mul_le_mul_of_nonneg_left hρp (mul_pos (by norm_num) hΔ).le
      _ = 7 * Δ * rk := by ring
  have hqk : dqk < 9 * Δ * rk := by
    calc
      dqk ≤ dqp + dpk := htriangle
      _ < 6 * Δ * rp + 2 * (Δ * rk) := add_lt_add hqp hpk
      _ ≤ 7 * Δ * rk + 2 * (Δ * rk) := add_le_add hscaled le_rfl
      _ = 9 * Δ * rk := by ring
  refine ⟨hqk, ?_⟩
  have hσ : 1 + σs ≤ 10 / 9 := by
    calc
      1 + σs ≤ 1 + 1 / 100 := add_le_add le_rfl hσs1
      _ ≤ 10 / 9 := by norm_num
  have hinv : 0 < rk⁻¹ := inv_pos.mpr hrk
  have hcancel : rk⁻¹ * (9 * Δ * rk) = 9 * Δ := by
    rw [mul_comm (9 * Δ) rk, ← mul_assoc, inv_mul_cancel₀ hrk.ne', one_mul]
  calc
    |c| ≤ (1 + σs) * rk⁻¹ * dqk := hcoord
    _ ≤ 10 / 9 * rk⁻¹ * dqk :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ hinv.le) hdqk
    _ < 10 / 9 * rk⁻¹ * (9 * Δ * rk) :=
      mul_lt_mul_of_pos_left hqk (mul_pos (by norm_num) hinv)
    _ = 10 * Δ := by rw [mul_assoc, hcancel]; ring

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricNOn
    (P : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁
      U₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNOn
    (P : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁
      U₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCOn
    (P : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁
      U₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem EdgeFamilyOn.coord_self
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ F.centres) : F.coord j j = 0 := by
  obtain ⟨Y, mY, q, f, h0, -⟩ := F.exists_split hj
  rw [F.coord_eq_coordOfMem_of_mem hj]
  exact h0

theorem EdgeFamilyOn.coord_lipschitz
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ F.centres) (y z : X) :
    |F.coord j y - F.coord j z| ≤ max (1 + σc) 0 / ρ j * dist y z := by
  have hrj := hρ j
  have he : ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * dist y z) =
      max (1 + σc) 0 / ρ j * dist y z := by
    rw [Real.coe_toNNReal']
    field_simp
  rw [F.coord_eq_coordOfMem_of_mem hj]
  unfold Collapse.EdgeFamilyOn.coordOfMem
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have h := C.lipschitz.dist_le_mul y z
  change |C.coord y - C.coord z| ≤
    ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * @dist X mX.toDist y z) at h
  change |C.coord y - C.coord z| ≤ max (1 + σc) 0 / ρ j * @dist X mX.toDist y z
  linarith

theorem SlimCentreOn.coord_self {β₁ : ℝ} {j : X}
    (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) : S.coord j = 0 := by
  have hr := hρ j
  unfold Collapse.SlimCentreOn.coord
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  exact P.coord_center

theorem SlimCentreOn.abs_coord_sub_le {β₁ : ℝ} {j : X}
    (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (hσs : 0 ≤ σs) (y z : X) :
    |S.coord y - S.coord z| ≤ (1 + σs) * (ρ j)⁻¹ * dist y z := by
  have hr := hρ j
  have hK : ((Real.toNNReal (1 + σs) : NNReal) : ℝ) = 1 + σs := Real.coe_toNNReal _ (by linarith)
  suffices h' : |S.coord y - S.coord z| ≤ (1 + σs) * ((ρ j)⁻¹ * dist y z) by
    calc |S.coord y - S.coord z| ≤ (1 + σs) * ((ρ j)⁻¹ * dist y z) := h'
      _ = (1 + σs) * (ρ j)⁻¹ * dist y z := by ring
  unfold Collapse.SlimCentreOn.coord
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  have h := P.lipschitz.dist_le_mul y z
  rw [hK, Real.dist_eq] at h
  exact h

theorem LocalChartFamilyWithZeroModelsOn.zero_exclusion
    (P : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁
      U₂) (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hT : 1000 * Δ ≤ T)
    {p q : X} (hpU : p ∈ U₁) (hp : p ∈ scaledSplittingStratum.{0, 0} ρ hρ β 0)
    (hqp : dist q p < 6 * Δ * ρ p) :
    ∃ z, ∃ hz : z ∈ P.zero.centres, dist p z < (P.zero.zero z hz).radius / 10 ∧
      dist q z < 38 / 100 * (P.zero.zero z hz).radius := by
  have hcov := P.zero.covers_stratum ⟨hpU, hp⟩
  simp only [mem_iUnion] at hcov
  obtain ⟨z, hz, hpz⟩ := hcov
  refine ⟨z, hz, hpz, ?_⟩
  have hrz := hρ z
  have hT0 : 0 < T := by nlinarith
  have hTR : T * ρ z ≤ (P.zero.zero z hz).radius := (P.zero.radius_mem z hz).1
  have hR : 0 < (P.zero.zero z hz).radius := lt_of_lt_of_le (mul_pos hT0 hrz) hTR
  have hpz' : dist p z < (P.zero.zero z hz).radius / 10 := hpz
  have hρp : ρ p ≤ ρ z + Λ * ((P.zero.zero z hz).radius / 10) := by
    have h1 := P.lipschitz_scale.dist_le_mul p z
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have h2 : Λ * dist p z ≤ Λ * ((P.zero.zero z hz).radius / 10) :=
      mul_le_mul_of_nonneg_left hpz'.le hΛ
    linarith [(abs_le.mp h1).2]
  have h6 : 6 * Δ * ρ p ≤ 6 * Δ * ρ z + 6 * Δ * Λ * ((P.zero.zero z hz).radius / 10) := by
    have := mul_le_mul_of_nonneg_left hρp (by positivity : (0 : ℝ) ≤ 6 * Δ)
    linarith
  have hz1 : 6 * Δ * ρ z ≤ 6 / 1000 * (P.zero.zero z hz).radius := by
    have h1 : 1000 * Δ * ρ z ≤ T * ρ z := mul_le_mul_of_nonneg_right hT hrz.le
    linarith
  have hz2 : 6 * Δ * Λ * ((P.zero.zero z hz).radius / 10) ≤
      6 / 100000 * (P.zero.zero z hz).radius := by
    have h1 : Δ * Λ ≤ 1 / 10000 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hR.le
    nlinarith
  have h3 := dist_triangle q p z
  linarith

theorem ChartFamilyOn.slim_exclusion
    (L : ChartFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc U₁ U₂)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) {p q : X} (hpU : p ∈ U₁)
    (hp : p ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hsl : ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))
    (hqp : dist q p < 6 * Δ * ρ p) :
    ∃ k, ∃ hk : k ∈ L.slim.centres, dist q k < 9 * Δ * ρ k ∧
      |(L.slim.centre k hk).coord q| < 10 * Δ := by
  obtain ⟨k, hk, hsub⟩ := L.slim.covers p ⟨hpU, hp⟩ hsl
  have hscale := L.lipschitz_scale.dist_le_mul p k
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hscale
  have hcoord := (L.slim.centre k hk).abs_coord_sub_le hσs q k
  rw [(L.slim.centre k hk).coord_self, sub_zero] at hcoord
  exact ⟨k, hk, bcf02_slim_exclusion_scalar_BCF2K Δ Λ σs
    (ρ p) (ρ k) (dist p k) (dist q p) (dist q k) ((L.slim.centre k hk).coord q)
    hΔ hΛ hΔΛ hσs1 (hρ k) hscale
    (hsub (mem_ball_self (mul_pos hΔ (hρ p)))) hqp (dist_triangle q p k) hcoord dist_nonneg⟩

theorem LocalChartFamilyWithRankBoundOn.edgeB_centre_stratum_one
    (F : LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ) (hb : b < 1 / 1000000) (hs : s < 1 / 1000000)
    (hβ2 : β 2 < 1 / 1000000) {j : X} (hj : j ∈ F.edgeB.centres)
    (h0 : j ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0) :
    j ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1 := by
  have hjU : j ∈ U₁ := F.edgeB_domain j hj (mem_ball_self (by have := hρ j; positivity))
  have h2 : scaledSplittingRank.{0, 0} ρ hρ β j ≠ 2 :=
    DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_ne_two_of_scaled_edge.{0, 0, 0} ρ hρ β (F.edgeB.strong j hj) hb hs hβ2
  have hle : scaledSplittingRank.{0, 0} ρ hρ β j ≤ 2 := F.rank_le_two j hjU
  have hne : scaledSplittingRank.{0, 0} ρ hρ β j ≠ 0 := fun h => h0 h
  change scaledSplittingRank.{0, 0} ρ hρ β j = 1
  omega

theorem LocalChartFamilyWithRankBoundOn.centre_decision
    (F : LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hb : b < 1 / 1000000)
    (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000) {i : X} (hi : i ∈ F.edgeB.centres) {q : X}
    (hqi : dist q i < 6 * Δ * ρ i)
    (hZ : ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z)
    (hS : ∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
      10 * Δ ≤ |(F.slim.centre k hk).coord q|) :
    i ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1 ∧
      ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
          Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i (WithLp.toLp 2 ((0 : ℝ), z))
              (β 1))) := by
  have hiU : i ∈ U₁ := F.edgeB_domain i hi (mem_ball_self (by have := hρ i; positivity))
  have h0 : i ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0 := by
    intro h0
    obtain ⟨z, hz, -, hqz⟩ :=
      F.toLocalChartFamilyWithZeroModelsOn.zero_exclusion hΔ hΛ hΔΛ hT hiU h0 hqi
    exact absurd (hZ z hz) (not_le.mpr hqz)
  have h1 := F.edgeB_centre_stratum_one hΔ hb hs hβ2 hi h0
  refine ⟨h1, fun hsl => ?_⟩
  obtain ⟨k, hk, hqk, hηk⟩ :=
    F.toChartFamilyOn.slim_exclusion hΔ hΛ hΔΛ hσs hσs1 hiU h1 hsl hqi
  exact absurd (hS k hk hqk) (not_le.mpr hηk)

end DifferentialGeometry.Geometry.Collapse
