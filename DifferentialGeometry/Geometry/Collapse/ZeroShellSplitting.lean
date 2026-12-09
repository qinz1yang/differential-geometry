module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroShellSplitting
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroMeetingClausesApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}

local instance LocalChartAtlasWithZeroShell.instMetricSpaceN
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartAtlasWithZeroShell.instChartedSpaceN
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartAtlasWithZeroShell.instMetricSpaceC
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_shell_split_of_meets
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty) :
    ∀ x ∈ ball p (ℓ * ρ p),
      ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
        ∃ (z : Zf) (F : @KleinerLottApprox X
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
          (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) inferInstance
          x (WithLp.toLp 2 (0, z)) (β 1)),
          ∀ y : X, (@KleinerLottApprox.toFun X
            (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
            (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) inferInstance
            x (WithLp.toLp 2 (0, z)) (β 1) F y).fst = WithLp.toLp 2
            (Function.const (Fin 1) ((ρ x)⁻¹ * (dist k y - dist k x))) := by
  intro x hx
  obtain ⟨-, -, h3, h4, -⟩ :=
    (zero_meeting_clauses P.toLocalChartAtlasWithResidual hΛ he hT p hℓ hsmall).2 k hk hmeet |>.1
      x hx
  exact P.zero_shell_split k hk x h3 h4

theorem zero_shell_split
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty) :
    ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
      ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
        ∃ (z : Zf) (F : @KleinerLottApprox X
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
          (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) inferInstance
          x (WithLp.toLp 2 (0, z)) (β 1)),
          ∀ y : X, (@KleinerLottApprox.toFun X
            (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
            (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) inferInstance
            x (WithLp.toLp 2 (0, z)) (β 1) F y).fst = WithLp.toLp 2
            (Function.const (Fin 1) ((ρ x)⁻¹ * (dist k y - dist k x))) := by
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  exact zero_shell_split_of_meets P hΛ he hT0 i hℓ hsmall hk hmeet

theorem zero_adapted_ratio
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (hΛz : 20 * Λz ≤ T) (p : X) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty) :
    ∀ x ∈ ball p (ℓ * ρ p), (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
      dist k x ≤ 10 * (P.zero.zero k hk).radius ∧ 0 < (P.zero.zero k hk).radius / ρ x ∧
      Λz ≤ (P.zero.zero k hk).radius / ρ x := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ :=
    zero_shell_inputs P.toLocalChartAtlasWithResidual hΛ he hT p hℓ hsmall hΛz hk hmeet x hx
  exact ⟨h1, h2, div_pos (P.zero.zero k hk).radius_pos (hρ x), h3⟩

theorem zero_adapted_coordinate
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (hΛz : 20 * Λz ≤ T) (p : X) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty) :
    ∀ x ∈ ball p (ℓ * ρ p),
      ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
        ∃ (z : Zf) (κ : @KleinerLottApprox X (WithLp 2 (ℝ × Zf))
          ((mX.rescale (P.zero.zero k hk).radius⁻¹
              (inv_pos.mpr (P.zero.zero k hk).radius_pos)).rescale
            ((P.zero.zero k hk).radius / ρ x) (div_pos (P.zero.zero k hk).radius_pos (hρ x)))
          inferInstance x (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)),
          ∀ y, (@KleinerLottApprox.toFun X (WithLp 2 (ℝ × Zf))
            ((mX.rescale (P.zero.zero k hk).radius⁻¹
              (inv_pos.mpr (P.zero.zero k hk).radius_pos)).rescale
            ((P.zero.zero k hk).radius / ρ x) (div_pos (P.zero.zero k hk).radius_pos (hρ x)))
            inferInstance x (WithLp.toLp 2 ((0 : ℝ), z)) (β 1) κ y).fst =
              (ρ x)⁻¹ * (dist k y - dist k x) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := zero_adapted_ratio P hΛ he hT hΛz p hℓ hsmall hk hmeet x hx
  obtain ⟨-, Zf, mZ, z, κ, hκ, -⟩ := P.zero_adapted k hk x h1 h2 _ h3 h4
  refine ⟨Zf, mZ, z, κ, fun y => ?_⟩
  rw [hκ y]
  have hr := (P.zero.zero k hk).radius_pos
  have hx' := hρ x
  change (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * @dist X mX.toDist k y -
    (P.zero.zero k hk).radius⁻¹ * @dist X mX.toDist k x) = (ρ x)⁻¹ * (dist k y - dist k x)
  field_simp

end DifferentialGeometry.Geometry.Collapse
