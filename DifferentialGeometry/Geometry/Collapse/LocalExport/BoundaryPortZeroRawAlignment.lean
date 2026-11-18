module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvature
public import DifferentialGeometry.Geometry.Fibration.SlimRawAlignment
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricN_BZR_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_BZR_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_BZR_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem exists_coisometry_of_no_splitting {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) {τz ν a : ℝ}
    (hτ : 0 < τz) (hτ1 : τz < 1) (hν : 0 < ν) (hν1 : ν < 1) (ha0 : 0 < a)
    (ha : 20 * τz ≤ a) (ha2 : 2 * a ≤ τz⁻¹) :
    ∃ σ η : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < η ∧
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
          V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        σ⁻¹ ≤ Lmax → β 1 ≤ η →
        ∀ (p c : X), p ∈ U₁ → ∀ (hc : c ∈ P.zero.centres), (P.zero.zero c hc).radius / 10 ≤ dist c p →
          dist c p ≤ 10 * (P.zero.zero c hc).radius →
          ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (k + 1)
            ν →
          ∀ (B : Type) [MetricSpace B] (b₀ : B) {ε₂ : ℝ}, 3 * ε₂ ≤ σ →
          ∀ ψ : @KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin k) × B))
              (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (0, b₀)) ε₂,
          ∃ A₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] E1,
            A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x, (ρ p)⁻¹ * dist x p < τz⁻¹ →
              ‖(@KleinerLottApprox.toFun X _ (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ _ _ _
                ψ x).fst‖ ≤ a →
              ‖WithLp.toLp 2 (Function.const (Fin 1) ((ρ p)⁻¹ * (dist c x - dist c p))) -
                A₀ (@KleinerLottApprox.toFun X _ (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ _ _ _
                  ψ x).fst‖ ≤ 50 * τz := by
  have hkn : k ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; exact hk3
  obtain ⟨σ, hσ, hσ1, hprop⟩ := exists_scaled_raw_coisometry_parameter_riemannian.{0}
    (E := E3) (H := E3) (I := 𝓘(ℝ, E3)) (j := 1) (k := k) le_rfl hk hkn hτ hτ1 hν hν1
    ha0 (by push_cast; linarith) ha2
  obtain ⟨η, hη, hprop⟩ := hprop 0 le_rfl
  refine ⟨σ, η, hσ, hσ1, hη, ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz U₁ U₂ Ue₁ Ue₂ P hLc hβ1 p c hpU hc h1 h2 hno B _ b₀ ε₂ hε₂ ψ
  have hrp := hρ p
  have hmR := riemannianEDistOf_scaleMetric_inv_sq_eq_rescale g hmetric hrp
  set gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hrp) 2) g with hgR
  have hsecR : ∀ y, (ρ p)⁻¹ * dist y p < σ⁻¹ → SectionalBoundedBelowAt gR y (-σ) := by
    intro y hy
    have hy' : y ∈ ball p (σ⁻¹ * ρ p) := by
      rw [mem_ball]
      rw [inv_mul_lt_iff₀ hrp] at hy
      linarith
    have hbuf := P.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hLc p hpU y hy'
    rw [hgR, sectionalBoundedBelowAt_scaleMetric_iff]
    refine hbuf.mono ?_
    have hσ2 : σ ^ 2 ≤ σ := by nlinarith
    have he : -((σ⁻¹ * ρ p) ^ 2)⁻¹ = -(σ ^ 2 * (ρ p)⁻¹ ^ 2) := by
      rw [mul_pow, mul_inv, inv_pow, inv_inv, ← inv_pow]
    rw [he]
    have hr2 : 0 ≤ (ρ p)⁻¹ ^ 2 := by positivity
    nlinarith
  obtain ⟨Zf, mZ, z, F, hF⟩ := P.zero_shell_split c hc p h1 h2
  have hc1 : 0 < ρ p / ρ p := div_pos hrp hrp
  have hmetq : mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp) =
      (mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)).rescale (ρ p / ρ p)⁻¹ (inv_pos.mpr hc1) :=
    (MetricSpace.rescale_inv_ratio mX hrp hrp).symm
  obtain ⟨φ, hφ⟩ := KleinerLottApprox.exists_kleinerLott_of_metric_eq hmetq F
  have hcomp : @CompleteSpace X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)).toUniformSpace :=
    (mX.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr hrp)).mpr ‹CompleteSpace X›
  have hsig : @SigmaCompactSpace X
      (mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)).toUniformSpace.toTopologicalSpace :=
    ‹SigmaCompactSpace X›
  have hc12 : (1 / 2 : ℝ) ≤ ρ p / ρ p := by rw [div_self hrp.ne']; norm_num
  have hc2 : ρ p / ρ p ≤ 2 := by rw [div_self hrp.ne']; norm_num
  have hpp : @dist X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)).toDist p p ≤ 0 := by
    change (ρ p)⁻¹ * dist p p ≤ 0
    rw [dist_self, mul_zero]
  obtain ⟨A₀, hA₀, hal⟩ := @hprop X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)) _ _ hsig hcomp gR hmR
    p (fun y hy => hsecR y hy) hno Zf B mZ _ z b₀ p (β 1) ε₂ (ρ p / ρ p) hc1 hc12 hc2 hpp hβ1
    hε₂ φ ψ
  refine ⟨A₀, hA₀, fun x hx hxa => ?_⟩
  have hraw : ∀ y, (@KleinerLottApprox.toFun X _
      ((mX.rescale (ρ p)⁻¹ (inv_pos.mpr hrp)).rescale (ρ p / ρ p)⁻¹ (inv_pos.mpr hc1)) _ p _
        (β 1) φ y).fst =
      WithLp.toLp 2 (Function.const (Fin 1) ((ρ p)⁻¹ * (dist c y - dist c p))) := by
    intro y
    rw [hφ]
    exact hF y
  have hmain := hal x hx hxa
  rw [hraw x, hraw p, sub_self, mul_zero, div_self hrp.ne', one_smul, one_smul] at hmain
  have hz : WithLp.toLp 2 (Function.const (Fin 1) (0 : ℝ)) = (0 : E1) := rfl
  rw [hz, sub_zero] at hmain
  exact hmain.trans_eq (by push_cast; ring)

end DifferentialGeometry.Geometry.Collapse
