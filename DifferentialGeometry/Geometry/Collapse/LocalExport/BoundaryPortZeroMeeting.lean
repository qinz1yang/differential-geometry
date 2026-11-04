module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeComparisonList
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimRawRow
public import DifferentialGeometry.Geometry.Fibration.ZeroMeetingClauses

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricN_BZM_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_BZM_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_BZM_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem zero_centres_unique_and_shell_of_meeting_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) :
    (∀ k₁ (hk₁ : k₁ ∈ P.zero.centres) k₂ (hk₂ : k₂ ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₁ hk₁).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₂ hk₂).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty → k₁ = k₂) ∧
    ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (∀ x ∈ ball p (ℓ * ρ p),
        3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (P.zero.zero k hk).radius ∧
          (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
          dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          T / 20 ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∃ O : Set X, IsOpen O ∧ ball p (ℓ * ρ p) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero k hk).radial O := by
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := P.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hsmall' : 2 * (ℓ / T) + 2 * (ℓ * ((Real.toNNReal Λ : NNReal) : ℝ)) ≤ 1 / 40 := by
    rwa [hc]
  obtain ⟨huniq, hshell⟩ := subsingleton_annular_supports_meeting_ball P.zero hρL he hT p hℓ hsmall'
  refine ⟨huniq, fun k hk hmeet => ?_⟩
  obtain ⟨hball, hO⟩ := hshell k hk hmeet
  refine ⟨fun x hx => ?_, hO⟩
  have hr := (P.zero.zero k hk).radius_pos
  obtain ⟨h1, h2⟩ := hball x hx
  refine ⟨h1, h2, by linarith only [h1, hr], by linarith only [h2, hr], ?_⟩
  exact P.zero_local_comparison k hk x (by linarith only [h2, hr])

theorem zero_centres_unique_and_shell_of_large_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    (∀ k₁ (hk₁ : k₁ ∈ P.zero.centres) k₂ (hk₂ : k₂ ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₁ hk₁).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₂ hk₂).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      k₁ = k₂) ∧
    ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      T / 20 ≤ (P.zero.zero k hk).radius / ρ i ∧
      (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
        3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (P.zero.zero k hk).radius ∧
          (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
          dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          T / 20 ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∃ O : Set X, IsOpen O ∧ ball i (95 / 100 * (1000000 * Δ) * ρ i) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero k hk).radial O := by
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  obtain ⟨huniq, hcl⟩ := zero_centres_unique_and_shell_of_meeting_ball P hΛ he hT0 i hℓ hsmall
  refine ⟨huniq, fun k hk hmeet => ?_⟩
  obtain ⟨hball, hO⟩ := hcl k hk hmeet
  have hi : i ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i) := mem_ball_self (mul_pos hℓ (hρ i))
  exact ⟨(hball i hi).2.2.2.2, hball, hO⟩

theorem zero_meeting_shell_inputs
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) {Λz : ℝ} (hΛz : 20 * Λz ≤ T)
    {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty) :
    ∀ x ∈ ball p (ℓ * ρ p), (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
      dist k x ≤ 10 * (P.zero.zero k hk).radius ∧ Λz ≤ (P.zero.zero k hk).radius / ρ x := by
  intro x hx
  obtain ⟨-, -, h3, h4, h5⟩ :=
    (zero_centres_unique_and_shell_of_meeting_ball P hΛ he hT p hℓ hsmall).2 k hk hmeet |>.1 x hx
  exact ⟨h3, h4, by linarith only [hΛz, h5]⟩

theorem zero_meeting_zero_inputs
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) {Λz : ℝ} (hΛz : 20 * Λz ≤ T) (i : X) {k : X}
    (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty) :
    ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
      dist k x ≤ 10 * (P.zero.zero k hk).radius ∧ Λz ≤ (P.zero.zero k hk).radius / ρ x := by
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  exact zero_meeting_shell_inputs P hΛ he hT0 i hℓ hsmall hΛz hk hmeet

theorem SlimCentreOn.dist_lt_of_abs_coord_le {β₁ : ℝ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) {x : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hη : |c.coord x| ≤ 905 * 10 ^ 3 * Δ) : dist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j := by
  have hr := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball hr hx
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
  have h := P.enclosure x hd hη
  have h' : (ρ j)⁻¹ * @dist X mX.toDist x j < 91 / 100 * (10 ^ 6 * Δ) := h
  rw [inv_mul_lt_iff₀ hr] at h'
  change @dist X mX.toDist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j
  simpa only [mul_comm] using h'

theorem slim_list_ncard_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : X) :
    ((slimList L.slim i).ncard : ℝ) ≤ slimChartCountBound := by
  have hsub : slimList L.slim i ⊆
      L.slim.centres ∩ {j | i ∈ ball j (2000000 * (Δ * ρ j))} := by
    intro j hj
    obtain ⟨hjc, hs1, -, -⟩ := slim_list_bounds L hΔ hΛ hLΛ hj
    obtain ⟨-, y, hy1, hy2⟩ := hj
    have hyj := L.slim.tsupport_cutoff_subset j hy1
    rw [mem_closedBall] at hyj
    have hyi : dist y i < 95 / 100 * (1000000 * Δ) * ρ i := hy2
    have hri := hρ i
    have hrj := hρ j
    have hij : ρ i < 100 / 99 * ρ j := by
      rw [lt_div_iff₀ hri] at hs1
      linarith only [hs1]
    have hdist : dist i j ≤ dist y i + dist y j := by
      have := dist_triangle i y j
      rw [dist_comm i y] at this
      exact this
    have hΔj : 0 < Δ * ρ j := mul_pos hΔ hrj
    have hstep : 95 / 100 * (1000000 * Δ) * ρ i ≤ 95 / 100 * (1000000 * Δ) * (100 / 99 * ρ j) :=
      mul_le_mul_of_nonneg_left hij.le (by positivity)
    refine ⟨hjc, ?_⟩
    change dist i j < 2000000 * (Δ * ρ j)
    nlinarith only [hdist, hyi, hyj, hstep, hΔj]
  have hS := Set.ncard_le_ncard hsub (L.slim.finite_centres.inter_of_left _)
  exact (Nat.cast_le.mpr hS).trans (L.slim.multiplicity i)

theorem zero_meeting_comparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) {i : X}
    (hi : i ∈ P.slim.centres) :
    i ∈ slimList P.slim i ∧
    ((slimList P.slim i).ncard : ℝ) ≤ slimChartCountBound ∧
    (∀ j ∈ slimList P.slim i, 99 / 100 < ρ j / ρ i ∧ ρ j / ρ i < 101 / 100 ∧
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
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨huniq, hzero⟩ := zero_centres_unique_and_shell_of_large_ball P hΛ hΔ hLΛ he hT i
  refine ⟨slim_list_mem_self P.toLocalChartFamilyWithEdgeFamilyOn hΔ0 hσs hσs1 hi,
    slim_list_ncard_le P.toLocalChartFamilyWithEdgeFamilyOn hΔ0 hΛ hLΛ i,
    fun j hj => (slim_list_bounds P.toLocalChartFamilyWithEdgeFamilyOn hΔ0 hΛ hLΛ hj).2, huniq,
    fun k hk hmeet => ?_, fun q hq hη => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hzero k hk hmeet
    exact ⟨h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.1⟩⟩
  · rw [mem_ball]
    exact SlimCentreOn.dist_lt_of_abs_coord_le (P.slim.centre i hi) hq (by linarith only [hη, hΔ0])

end DifferentialGeometry.Geometry.Collapse
