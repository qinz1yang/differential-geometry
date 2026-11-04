module

public import DifferentialGeometry.Geometry.Fibration.SlimRawAlignment
public import DifferentialGeometry.Geometry.Fibration.ZeroMeetingClauses

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNS_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNS_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCS_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem SlimCentre.dist_lt_of_abs_coord_le {β₁ : ℝ} {j : X}
    (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) {x : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hη : |c.coord x| ≤ 905 * 10 ^ 3 * Δ) : dist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j := by
  have hr := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball hr hx
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have h := P.enclosure x hd hη
  have h' : (ρ j)⁻¹ * @dist X mX.toDist x j < 91 / 100 * (10 ^ 6 * Δ) := h
  rw [inv_mul_lt_iff₀ hr] at h'
  change @dist X mX.toDist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j
  linarith

theorem sgpSlimList_ncard_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : X) :
    ((sgpSlimList L.slim i).ncard : ℝ) ≤ slimChartCountBound := by
  have hsub : sgpSlimList L.slim i ⊆
      L.slim.centres ∩ {j | i ∈ ball j (2000000 * (Δ * ρ j))} := by
    intro j hj
    obtain ⟨hjc, hs1, -, -⟩ := sgpSlimList_bounds L hΔ hΛ hLΛ hj
    obtain ⟨-, y, hy1, hy2⟩ := hj
    have hyj := (slim_row L hΔ hjc).1 hy1
    rw [mem_closedBall] at hyj
    have hyi : dist y i < 95 / 100 * (1000000 * Δ) * ρ i := hy2
    have hri := hρ i
    have hrj := hρ j
    have hij : ρ i < 100 / 99 * ρ j := by
      rw [lt_div_iff₀ hri] at hs1
      linarith
    have hdist : dist i j ≤ dist y i + dist y j := by
      have := dist_triangle i y j
      rw [dist_comm i y] at this
      exact this
    have hΔj : 0 < Δ * ρ j := mul_pos hΔ hrj
    have hstep : 95 / 100 * (1000000 * Δ) * ρ i ≤ 95 / 100 * (1000000 * Δ) * (100 / 99 * ρ j) :=
      mul_le_mul_of_nonneg_left hij.le (by positivity)
    refine ⟨hjc, ?_⟩
    change dist i j < 2000000 * (Δ * ρ j)
    nlinarith
  have hS := Set.ncard_le_ncard hsub (L.slim.finite_centres.inter_of_left _)
  exact (Nat.cast_le.mpr hS).trans (L.slim.multiplicity i)

theorem slim_comparison_list
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) {i : X}
    (hi : i ∈ P.slim.centres) :
    i ∈ sgpSlimList P.slim i ∧
    ((sgpSlimList P.slim i).ncard : ℝ) ≤ slimChartCountBound ∧
    (∀ j ∈ sgpSlimList P.slim i, 99 / 100 < ρ j / ρ i ∧ ρ j / ρ i < 101 / 100 ∧
      dist i j < 2 * (1000000 * Δ) * ρ i) ∧
    (∀ k₁ (hk₁ : k₁ ∈ P.zero.centres) k₂ (hk₂ : k₂ ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₁ hk₁).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₂ hk₂).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      k₁ = k₂) ∧
    (∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      T / 20 ≤ (P.zero.zero k hk).radius / ρ i ∧
      ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
        3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (P.zero.zero k hk).radius) ∧
    ∀ q ∈ ball i (10 ^ 6 * Δ * ρ i), |(P.slim.centre i hi).coord q| ≤ 8 * (100000 * Δ) →
      q ∈ ball i (91 / 100 * (10 ^ 6 * Δ) * ρ i) := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨huniq, hzero⟩ := zero_clauses P hΛ hΔ hLΛ he hT i
  refine ⟨sgpSlimList_mem_self P.toLocalChartFamily hΔ0 hσs hσs1 hi,
    sgpSlimList_ncard_le P.toLocalChartFamily hΔ0 hΛ hLΛ i,
    fun j hj => (sgpSlimList_bounds P.toLocalChartFamily hΔ0 hΛ hLΛ hj).2, huniq,
    fun k hk hmeet => ?_, fun q hq hη => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hzero k hk hmeet
    exact ⟨h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.1⟩⟩
  · rw [mem_ball]
    exact SlimCentre.dist_lt_of_abs_coord_le (P.slim.centre i hi) hq (by linarith)

end DifferentialGeometry.Geometry.Collapse
