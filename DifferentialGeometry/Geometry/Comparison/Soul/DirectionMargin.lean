module

public import DifferentialGeometry.Geometry.Comparison.Soul.DistanceEscape
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Collapse
namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem sub_mul_le_mvfderiv_of_lipschitz_sub_dist (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p q : M} (hpq : p ≠ q) {F : M → ℝ}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F q) {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => F x - dist p x)) {Z : TangentSpace I q} {a B : ℝ}
    (hZB : √(g.inner q Z Z) ≤ B)
    (hdir : ∀ u ∈ inwardMinimizingDirections (I := I) g hEnorm p q, g.inner q Z u ≤ -a) :
    a - ε * B ≤ mvfderiv (I := I) F q Z := by
  have hq : 0 < Metric.infDist q ({p} : Set M) := by
    rw [Metric.infDist_singleton]
    exact dist_pos.mpr hpq.symm
  obtain ⟨ρ, u, hρ, hval, hup, hu, hend, hgrad⟩ :=
    DifferentialGeometry.Geometry.Topology.infDist_upper_support (I := I) g hEnorm
      isCompact_singleton (singleton_nonempty p) q hq
  rw [Metric.infDist_singleton] at hval
  have hdq : Metric.infDist q ({p} : Set M) = dist p q := by
    rw [Metric.infDist_singleton, dist_comm]
  have hmem : u ∈ inwardMinimizingDirections (I := I) g hEnorm p q := by
    refine ⟨hu, ?_⟩
    rw [hdq] at hend
    exact hend
  have hZu := hdir u hmem
  have hρd : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ q := hρ.mdifferentiableAt (by simp)
  have hupper : ∀ᶠ y in 𝓝 q, (F y - ρ y) - (F q - ρ q) ≤ (ε : ℝ) * dist y q := by
    filter_upwards [hup] with y hy
    rw [Metric.infDist_singleton] at hy
    have hl : (F y - dist p y) - (F q - dist p q) ≤ ε * dist y q := by
      have h := hlip.dist_le_mul y q
      rw [Real.dist_eq] at h
      exact (le_abs_self _).trans h
    rw [hval]
    rw [dist_comm y p] at hy
    rw [dist_comm q p]
    linarith
  have hmain := DifferentialGeometry.Geometry.mvfderiv_sub_le_of_upper_lipschitz (I := I)
    g hEnorm hF hρd ε.2 hupper (-Z)
  have hρZ : mvfderiv (I := I) ρ q Z = -g.inner q Z u := by
    rw [← inner_gradientFun (I := I) g ρ q Z, hgrad, map_neg, neg_apply, g.symm q u Z]
  have e1 : mvfderiv (I := I) F q (-Z) = -mvfderiv (I := I) F q Z := map_neg _ _
  have e2 : mvfderiv (I := I) ρ q (-Z) = -mvfderiv (I := I) ρ q Z := map_neg _ _
  have hgZZ : g.inner q (-Z) (-Z) = g.inner q Z Z := by
    simp only [map_neg, neg_apply, neg_neg]
  rw [hgZZ, e1, e2, hρZ] at hmain
  have hεB : (ε : ℝ) * √(g.inner q Z Z) ≤ ε * B := mul_le_mul_of_nonneg_left hZB ε.2
  have hmain' : -mvfderiv (I := I) F q Z + -g.inner q Z u ≤ ε * √(g.inner q Z Z) := by
    simp only [neg_neg, sub_eq_add_neg] at hmain
    exact hmain
  linarith

theorem inner_gradientFun_pos_of_lipschitz_sub_dist (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p q : M} (hpq : p ≠ q) {F : M → ℝ}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F q) {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => F x - dist p x)) {Z : TangentSpace I q} {a B : ℝ}
    (hZB : √(g.inner q Z Z) ≤ B)
    (hdir : ∀ u ∈ inwardMinimizingDirections (I := I) g hEnorm p q, g.inner q Z u ≤ -a)
    (hmargin : ε * B < a) :
    0 < g.inner q (gradientFun (I := I) g F q) Z := by
  rw [inner_gradientFun]
  have h := sub_mul_le_mvfderiv_of_lipschitz_sub_dist (I := I) g hEnorm hpq hF hlip hZB hdir
  linarith

end DifferentialGeometry.Geometry.Comparison.Soul
