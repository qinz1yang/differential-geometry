module

public import DifferentialGeometry.Geometry.Fibration.RawAlignment
public import DifferentialGeometry.Geometry.Fibration.ZeroMeetingClausesApplications
public import DifferentialGeometry.Geometry.Fibration.ZeroRawAlignment
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeCenterSplittingExclusion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricNZ'' {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNZ'' {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCZ'' {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem single_zero_eq_toLp_const (t : ℝ) :
    EuclideanSpace.single (0 : Fin 1) t = WithLp.toLp 2 (Function.const (Fin 1) t) := by
  ext a
  fin_cases a
  simp

theorem abs_fst_le_of_kla {X Y : Type} [mX : MetricSpace X] [MetricSpace Y] {r : ℝ}
    (hr : 0 < r) {p : X} {q : Y} {ε H : ℝ}
    (f : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p
      (WithLp.toLp 2 ((0 : ℝ), q)) ε)
    (hH : 0 ≤ H) (hε : ε * (2 * (H + 1)) ≤ 1) {x : X} (hx : r⁻¹ * dist x p < H) :
    |(@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x).fst| ≤
      H + 1 := by
  have hε0 : 0 < ε := @KleinerLottApprox.error_pos X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f
  have hεinv : 2 * (H + 1) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hε0, ← one_div, le_div_iff₀ (by linarith)]
    linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hdist := @KleinerLottApprox.distortion X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x
    (show r⁻¹ * dist x p < ε⁻¹ by linarith) p
    (show r⁻¹ * dist p p < ε⁻¹ by rw [dist_self, mul_zero]; positivity)
  rw [@KleinerLottApprox.basepoint X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f] at hdist
  change |dist (@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x)
    (WithLp.toLp 2 ((0 : ℝ), q)) - r⁻¹ * dist x p| ≤ ε at hdist
  have hfst := WithLp.dist_fst_le
    (@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x)
    (WithLp.toLp 2 ((0 : ℝ), q))
  rw [Real.dist_eq] at hfst
  change |(@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x).fst - 0|
    ≤ _ at hfst
  rw [sub_zero] at hfst
  linarith [(abs_le.mp hdist).2]

theorem exists_circle_zero_distance_alignment {E₀ ν : ℝ} (hE : 0 < E₀) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
      (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 1 ≤ η₁ → σ⁻¹ ≤ Lmax →
      ∀ i ∈ P.circle.centres, ∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A₀ : ℝ² →L[ℝ] E1, A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x, dist x i < 1000 * ρ i →
            ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * (dist k x - dist k i)) -
              A₀ (circleRaw P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i
                x)‖ < E₀ := by
  obtain ⟨σ, hσ, hσ1, h1⟩ := pair hE hν hν1 (j := 1) le_rfl one_le_two
  obtain ⟨η, hη, hk1⟩ := h1 0 le_rfl
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X mX _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz P
    hΛ hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ1 hσL i hi k hk hmeet
  have hri := hρ i
  let P' := P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas
  have hsec := sectional P' hσ (by linarith) hσL i
  have hno := circle_no_three P.circle hi hν3 hβ3
  have hii : i ∈ ball i (10 * ρ i) := mem_ball_self (by positivity)
  obtain ⟨h1, h2, -⟩ := circle_zero_shell_inputs P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT
    (Λz := 0) (by linarith) i hk hmeet i hii
  obtain ⟨Zf, mZ, z, F, hF⟩ := P.zero_shell_split k hk i h1 h2
  let Ai := P'.circleAdapted i hi
  have hc12 : (1 / 2 : ℝ) ≤ ρ i / ρ i := by rw [div_self hri.ne']; norm_num
  have hc2 : ρ i / ρ i ≤ 2 := by rw [div_self hri.ne']; norm_num
  have hd : dist i i ≤ 0 * ρ i := by rw [dist_self, zero_mul]
  obtain ⟨A₀, hA₀, hal⟩ := @hk1 X mX _ _ _ g hmetric i i (ρ i) (ρ i) hri hri hc12 hc2 hd hsec
    hno Zf Ai.Y mZ Ai.instY z Ai.a (β 1) (β 2) hβ1 hβ2σ F Ai.split
  refine ⟨A₀, hA₀, fun x hx => ?_⟩
  have hmain := hal x hx
  rw [hF x, hF i, sub_self, mul_zero, div_self hri.ne', one_smul, one_smul] at hmain
  have hz : WithLp.toLp 2 (Function.const (Fin 1) (0 : ℝ)) = (0 : E1) := rfl
  rw [hz, sub_zero] at hmain
  rw [circleRaw_eq_fst_split P' hi, single_zero_eq_toLp_const]
  exact hmain

theorem zero_supplier {Δ ν E : ℝ} (hΔ : 1 ≤ Δ) (hν : 0 < ν) (hν1 : ν < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ)
        (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.edge.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (600 * Δ * ρ i),
            |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * edgeRaw P.toLocalChartFamily i x| < E := by
  set H : ℝ := 600 * Δ with hH
  set τz : ℝ := min (E / 100) (1 / (2 * (H + 1))) with hτz
  obtain ⟨hτ0, hτ1, ha0, ha, ha2, hτE, hHτ⟩ :=
    zero_alignment_parameters (by rw [hH]; linarith) hE hτz
  obtain ⟨σ, η, hσ, hσ1, hη, hsupp⟩ :=
    zero_raw_alignment (k := 1) le_rfl (by norm_num) hτ0 hτ1 hν (by linarith) ha0 ha ha2
  have hH1 : 0 < 1 / (2 * (H + 1)) := by positivity
  refine ⟨σ⁻¹, min η (min (σ / 3) (min (1 / (2 * (H + 1))) (1 / 10000000))), inv_pos.mpr hσ,
    lt_min hη (lt_min (by positivity) (lt_min hH1 (by norm_num))), ?_⟩
  intro X mX _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz P
    hb hs hβ1 hLc hΛ hLΛ he hT i hi k hk hmeet
  have hri := hρ i
  have hbσ : 3 * b ≤ σ := by
    have := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hbH0 : b ≤ 1 / (2 * (H + 1)) :=
    hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbH : b * (2 * (H + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hbH0
    linarith
  have hb6 : b < 1 / 1000000 := by
    have := hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hβη : β 1 ≤ η := hβ1.trans (min_le_left _ _)
  have hii : i ∈ ball i (20 * Δ * ρ i) := mem_ball_self (by have := hρ i; positivity)
  obtain ⟨h1, h2, -⟩ := edge_zero_shell_inputs P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT
    (Λz := 0) (by linarith) i hk hmeet i hii
  have hno : ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i 2 ν :=
    @not_hasEuclideanSplitting_two_of_isEdgePoint.{0, 0, 0} X
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i Δ b s ν (P.edge.strong i hi) hb6 hs hν1
  obtain ⟨Y, mY, q, f, hf⟩ := exists_edge_split P.toLocalChartFamily hi
  let ψ := @KleinerLottApprox.mapTargetIsometryAt X (WithLp 2 (ℝ × Y)) (WithLp 2 (E1 × Y))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ i (WithLp.toLp 2 ((0 : ℝ), q)) b f
    (realProdIso Y) (WithLp.toLp 2 ((0 : E1), q)) (realProdIso_zero q)
  obtain ⟨A₀, hA₀, hal⟩ := hsupp X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V ζ Λz P hLc hβη i k hk h1 h2 hno Y q hbσ ψ
  obtain ⟨a₀, ha₀, hlin⟩ := coisometry_fin_one A₀ hA₀
  refine ⟨a₀, ha₀, fun x hx => ?_⟩
  have hxR : (ρ i)⁻¹ * dist x i < H := by
    rw [inv_mul_lt_iff₀ hri]
    have : dist x i < 600 * Δ * ρ i := hx
    rw [hH]
    linarith
  have hui := abs_fst_le_of_kla hri f (by rw [hH]; linarith) hbH hxR
  rw [hf x] at hui
  have hψx : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b
      ψ x).fst = realFinOneIso (edgeRaw P.toLocalChartFamily i x) := by
    rw [← hf x]
    rfl
  have hnorm : ‖(@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ b
      ψ x).fst‖ ≤ H + 1 := by
    rw [hψx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    exact hui
  have hmain := hal x (hxR.trans hHτ) hnorm
  rw [hψx, hlin, toLp_const_eq_realFinOneIso, ← map_sub, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs] at hmain
  exact hmain.trans_lt hτE

end DifferentialGeometry.Geometry.Collapse
