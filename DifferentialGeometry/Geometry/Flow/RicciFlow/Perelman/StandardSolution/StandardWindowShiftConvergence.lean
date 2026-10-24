import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.LifetimeInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricFamilyRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.Time.CompactBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Neck.StandardCapMetric
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Analysis.Calculus.Convergence.EventuallyForall

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem tendsto_metricScalarAt_of_metricDerivNormSupOn
    {g : ℕ → SmoothRiemannianMetric I M} {g₀ R : SmoothRiemannianMetric I M}
    (hconv : ∀ K : Set M, IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      metricDerivNormSupOn K 2 (g n) g₀ R < e)
    {x : ℕ → M} {x₀ : M} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => metricScalarAt (g n) (x n)) atTop (𝓝 (metricScalarAt g₀ x₀)) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  have hcp : MetricCPConvergenceOn K 2 g g₀ R := fun e he =>
    eventually_atTop.mp (hconv K hK e he)
  exact (hcp.tendstoUniformlyOn_metricScalarAt hK).tendsto_comp
    (metricScalar_smooth g₀).continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hx.eventually_mem hKx⟩)

end Scalar

section Accuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem eventually_forall_metricDerivNorm_lt_of_tendsto
    {g h : ℕ → ℝ → SmoothRiemannianMetric I M} {R : SmoothRiemannianMetric I M}
    {A : ℕ → Set ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ τ ∈ A n, ∀ i ≤ N n, ∀ v : M,
      metricDerivNorm i (g n τ) (h n τ) R v < ε n) :
    ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ A n, ∀ i ≤ p, ∀ v : M,
      metricDerivNorm i (g n τ) (h n τ) R v < e := by
  intro p e he
  filter_upwards [eventually_forall_lt_of_tendsto_atTop_of_tendsto_zero
    (α := ℝ × M) (P := fun n a => a.1 ∈ A n)
    (f := fun n a i => metricDerivNorm i (g n a.1) (h n a.1) R a.2)
    hN hε (fun n a ha i hi => hclose n a.1 ha i hi a.2) p e he] with n hn τ hτ i hi v
  exact hn (τ, v) hτ i hi

end Accuracy

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology (standardCapWindow)

section SolutionScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]

theorem SolutionOn.tendsto_scalar_of_metricDerivNormSupOn {D : RealTimeInterval}
    {S₀ : SolutionOn (I := I) (M := M) D} {S : ℕ → SolutionOn (I := I) (M := M) D}
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, metricDerivNormSupOn K p ((S n).base.metric τ) (S₀.base.metric τ) R < e)
    {t : ℝ} (ht : t ∈ D.carrier) {x' : ℕ → M} {x : M} (hx' : Tendsto x' atTop (𝓝 x)) :
    Tendsto (fun n => (S n).scalar t (x' n)) atTop (𝓝 (S₀.scalar t x)) :=
  tendsto_metricScalarAt_of_metricDerivNormSupOn
    (fun K hK e he => (hconv K hK 2 e he).mono fun _ hn => hn t ht) hx'

end SolutionScalar

private local instance (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
    SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) V.isOpen)

theorem exists_subseq_tendsto_standardCapWindow {r D : ℝ} (hrD : r < D + 1)
    (z : ℕ → EuclideanSpace ℝ (Fin 3)) (hz : ∀ n, ‖z n‖ < r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z₀ : standardCapWindow D, ‖z₀.val‖ ≤ r ∧
      Tendsto (fun n => (⟨z (φ n), (hz (φ n)).trans hrD⟩ : standardCapWindow D)) atTop
        (𝓝 z₀) := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).tendsto_subseq
      (x := z) fun n => mem_closedBall_zero_iff.mpr (hz n).le
  have har : ‖a‖ ≤ r := mem_closedBall_zero_iff.mp ha
  exact ⟨φ, hφ, ⟨a, show ‖a‖ < D + 1 from har.trans_lt hrD⟩, har, tendsto_subtype_rng.mpr hlim⟩

private theorem shifted_window_time_bounds {a σ t t₀ : ℝ}
    (ha : 0 < a) (haσ : a ≤ σ) (hσt₀ : σ ≤ t₀) (hshift : |t - t₀| < a / 2) :
    σ + (t - t₀) ∈ Icc 0 t ∧ a / 2 ≤ σ + (t - t₀) ∧ a / 2 ≤ σ := by
  have hneg := neg_abs_le (t - t₀)
  exact ⟨⟨by linarith only [haσ, hshift, hneg, ha], by linarith only [hσt₀]⟩,
    by linarith only [haσ, hshift, hneg], by linarith only [haσ, ha]⟩

private theorem shifted_window_lipschitz_bound {L δ e : ℝ}
    (hL1 : 0 < L + 1) (hδ : |δ| < e / (4 * (L + 1))) : L * |δ| ≤ e / 4 := by
  have hmul : (L + 1) * |δ| ≤ (L + 1) * (e / (4 * (L + 1))) :=
    mul_le_mul_of_nonneg_left hδ.le hL1.le
  have heq : (L + 1) * (e / (4 * (L + 1))) = e / 4 := by field_simp
  nlinarith only [hmul, heq, abs_nonneg δ]

private theorem shifted_window_three_quarter_bound {d₀ d₁ d₂ d₃ d₄ e : ℝ}
    (h1 : d₁ ≤ e / 4) (h2 : d₂ ≤ e / 4) (h3 : d₃ ≤ e / 4)
    (ht1 : d₀ ≤ d₁ + d₄) (ht2 : d₄ ≤ d₂ + d₃) : d₀ ≤ 3 * (e / 4) := by
  linarith only [h1, h2, h3, ht1, ht2]

theorem StandardSolution.eventually_shifted_window_metricDerivNormSupOn_lt
    {Θ a T₀ D : ℝ} (hΘ : Θ < 1) (ha : 0 < a) {Q : ℕ → StandardSolution} {Q' : StandardSolution}
    (hQ : ∀ K : Set (standardCapWindow D), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc 0 Θ,
        metricDerivNormSupOn K p (((Q i).val.metric t).restrictOpen (standardCapWindow D))
          ((Q'.val.metric t).restrictOpen (standardCapWindow D))
          (StandardCap.metric.restrictOpen (standardCapWindow D)) < e)
    {T : ℕ → ℝ} (hTΘ : ∀ n, T n ≤ Θ) (hT : Tendsto T atTop (𝓝 T₀))
    {g : ℕ → ℝ → SmoothRiemannianMetric (𝓡 3) (standardCapWindow D)}
    (hclose : ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 (T n), ∀ i ≤ p,
      ∀ v : standardCapWindow D, metricDerivNorm i (g n τ)
        (((Q n).val.metric τ).restrictOpen (standardCapWindow D))
        (StandardCap.metric.restrictOpen (standardCapWindow D)) v < e)
    {J : Set ℝ} (hJ : J ⊆ Icc a T₀) :
    ∀ K : Set (standardCapWindow D), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, ∀ σ ∈ J, metricDerivNormSupOn K p (g n (σ + (T n - T₀)))
        ((Q'.val.metric σ).restrictOpen (standardCapWindow D))
        (StandardCap.metric.restrictOpen (standardCapWindow D)) < e := by
  intro K hK p e he
  have hT₀Θ : T₀ ≤ Θ := le_of_tendsto' hT hTΘ
  have hreg : Icc (a / 2) Θ ⊆ (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos).regular := by
    intro t ht
    rw [mem_lifetimeInterval_regular, Q'.lifetime_eq_one]
    exact ⟨(half_pos ha).trans_le ht.1, ENNReal.ofReal_lt_one.mpr (ht.2.trans_lt hΘ)⟩
  obtain ⟨L, hL, hlip⟩ := exists_metric_time_lipschitz_constant_on_compact_regular
    Q'.val.metric Q'.val.metricFamilySmoothOn hreg StandardCap.metric
    (hK.image continuous_subtype_val) p
  obtain ⟨j, hj⟩ := hQ K hK p (e / 4) (by positivity)
  have hδ : 0 < min (a / 2) (e / (4 * (L + 1))) := lt_min (half_pos ha) (by positivity)
  have hsmall : ∀ᶠ n in atTop, |T n - T₀| < min (a / 2) (e / (4 * (L + 1))) := by
    filter_upwards [Metric.tendsto_nhds.mp hT _ hδ] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [hclose p (e / 4) (by positivity), eventually_ge_atTop j, hsmall]
    with n hn hnj hns
  intro σ hσ
  have hσJ := hJ hσ
  have hs1 : |T n - T₀| < a / 2 := hns.trans_le (min_le_left _ _)
  have hs2 : |T n - T₀| < e / (4 * (L + 1)) := hns.trans_le (min_le_right _ _)
  obtain ⟨hτ0, hτlower, hσlower⟩ :=
    shifted_window_time_bounds ha hσJ.1 hσJ.2 hs1
  have hτΘ : σ + (T n - T₀) ∈ Icc 0 Θ := ⟨hτ0.1, hτ0.2.trans (hTΘ n)⟩
  have hτreg : σ + (T n - T₀) ∈ Icc (a / 2) Θ :=
    ⟨hτlower, hτΘ.2⟩
  have hσreg : σ ∈ Icc (a / 2) Θ :=
    ⟨hσlower, hσJ.2.trans hT₀Θ⟩
  have hLs : L * |σ + (T n - T₀) - σ| ≤ e / 4 := by
    rw [add_sub_cancel_left]
    exact shifted_window_lipschitz_bound (by linarith only [hL]) hs2
  refine (metricDerivNormSupOn_le_of_forall K p _ _ _ (3 * (e / 4)) (by positivity)
    fun i hi v hv => ?_).trans_lt (by linarith only [he])
  have h1 := (hn _ hτ0 i hi v).le
  have h2 := (derivNorm_le_sup hK hi _ _ _ hv).trans (hj n hnj _ hτΘ).le
  have h3 : metricDerivNorm i ((Q'.val.metric (σ + (T n - T₀))).restrictOpen (standardCapWindow D))
      ((Q'.val.metric σ).restrictOpen (standardCapWindow D))
      (StandardCap.metric.restrictOpen (standardCapWindow D)) v ≤ e / 4 := by
    rw [metricDerivNorm_restrictOpen]
    exact (hlip i hi _ hτreg σ hσreg v.val ⟨v, hv, rfl⟩).trans hLs
  have t1 := metricDerivNorm_triangle i (g n (σ + (T n - T₀)))
    (((Q n).val.metric (σ + (T n - T₀))).restrictOpen (standardCapWindow D))
    ((Q'.val.metric σ).restrictOpen (standardCapWindow D))
    (StandardCap.metric.restrictOpen (standardCapWindow D)) v
  have t2 := metricDerivNorm_triangle i
    (((Q n).val.metric (σ + (T n - T₀))).restrictOpen (standardCapWindow D))
    ((Q'.val.metric (σ + (T n - T₀))).restrictOpen (standardCapWindow D))
    ((Q'.val.metric σ).restrictOpen (standardCapWindow D))
    (StandardCap.metric.restrictOpen (standardCapWindow D)) v
  exact shifted_window_three_quarter_bound h1 h2 h3 t1 t2

end DifferentialGeometry.RicciFlow
