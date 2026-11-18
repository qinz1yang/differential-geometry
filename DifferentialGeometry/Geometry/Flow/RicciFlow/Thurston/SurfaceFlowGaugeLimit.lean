module

public import DifferentialGeometry.Analysis.Elliptic.PoissonStability
public import DifferentialGeometry.Analysis.Integration.Measure.MetricConvergence
public import DifferentialGeometry.Analysis.Integration.Measure.Pullback
public import DifferentialGeometry.Geometry.Curvature.Bochner.Surface
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.Bochner
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.SurfaceGaugeLimit
public import DifferentialGeometry.Geometry.Metric.Convergence.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.PullbackScale
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceShrinker
public import DifferentialGeometry.Geometry.Metric.Convergence.IntegrableVelocity
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
public import DifferentialGeometry.Geometry.Operator.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Thurston.SurfaceNormalizedMetricScalarRate
public import DifferentialGeometry.Analysis.Calculus.Real.Elementary
public import DifferentialGeometry.Analysis.InnerProductSpace.Elementary
public import DifferentialGeometry.Analysis.Integration.Riemannian.Energy
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricFamilyGaugeLimit
public import DifferentialGeometry.Geometry.Metric.FamilySmoothness
public import DifferentialGeometry.Geometry.Operator.Gradient
public import DifferentialGeometry.Geometry.Operator.Hessian
public import DifferentialGeometry.Geometry.Operator.Laplacian
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Filter.AtTopBot.Archimedean
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis
open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance a5LimMeasurable : MeasurableSpace M := borel M
private local instance a5LimBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_eq_two_of_tracelessHess_eq_zero (hdim : Module.finrank ℝ E = 2)
    (k : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hf : ∀ x, ΔG k f x = metricScalarAt k x - 2)
    (hM : ∀ x, tracelessHessAt k f x = 0) (hpos : ∃ x, metricScalarAt k x ≠ 0) :
    ∀ x, metricScalarAt k x = 2 := by
  have hsol : gradientRicciSoliton (I := I) k (-f) 2 := by
    intro x v w
    have h1 := congrArg (fun A => A (vec2 v w)) (hM x)
    simp only [tracelessHessAt_vec2] at h1
    have hneg : hessFun (I := I) k (⇑(-f)) x v w = -hessFun (I := I) k f x v w := by
      have h2 : (⇑(-f) : M → ℝ) = (-1 : ℝ) • (⇑f : M → ℝ) := by
        funext y; simp
      rw [h2, hessFun_smul]
      simp
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two k hdim x v w, hneg]
    rw [hf x] at h1
    change hessFun (I := I) k f x v w - (metricScalarAt k x - 2) / 2 * k.inner x v w = 0 at h1
    linarith
  exact (complete_surface_shrinker_compact_constant_scalar k (-f) two_pos hdim
    (RiemannianMetricComplete.of_compact k) hsol hpos).2

omit [CompactSpace M] [ConnectedSpace M] in
theorem tracelessHess_normSq_continuous (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    Continuous (fun x : M => normSq0S (I := I) g x 2 (tracelessHessAt g f x)) := by
  have hΔ : Continuous (fun x : M => ΔG (I := I) g f x) := (Δ_g_contMDiff g f).continuous
  exact ((continuous_normSq_hessTensor hdim g f).sub ((hΔ.pow 2).div_const 2)).congr
    fun x => (surfaceEntropy_traceFree_hessian_norm g hdim f x).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Real.sqrt a ^ n = Real.sqrt (a ^ n) := by
  rw [show a ^ n = (Real.sqrt a ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha],
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg a) n)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem normalizedFlowMetric_eq
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    {t : ℝ} (ht : t < flowExtinctionTime S) :
    normalizedFlowMetric S t = scaleMetric (1 / (2 * (flowExtinctionTime S - t)))
      (normalizedSurfaceMetric_pos ht) (S.family.metric t) := by
  unfold normalizedFlowMetric
  simp only [ht, ↓reduceDIte]
  rfl

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_potential_poisson
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (f : C^∞⟮I, M; ℝ⟯) (ψ : M ≃ₘ⟮I, I⟯ M) {t : ℝ} (ht : t < flowExtinctionTime S)
    (hfeq : (∫ x, f x ∂riemannianVolumeMeasure I M (S.family.metric t)) = 0 ∧
      ∀ x, ΔG (S.family.metric t) f x = S.scalar t x - 1 / (flowExtinctionTime S - t)) :
    (∫ x, f.comp ψ.toContMDiffMap x ∂riemannianVolumeMeasure I M
        (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)) = 0 ∧
      ∀ x, ΔG (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)
        (f.comp ψ.toContMDiffMap) x =
        metricScalarAt (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x - 2 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  set τ := flowExtinctionTime S - t with hτ
  have hτ0 : 0 < τ := sub_pos.2 ht
  rw [normalizedFlowMetric_eq S ht]
  constructor
  · rw [riemannianVolumeMeasure_pullback, volume_scaleMetric]
    have hmeas : Measurable (ψ.symm : M → M) := ψ.symm.continuous.measurable
    rw [integral_map hmeas.aemeasurable
      (f.comp ψ.toContMDiffMap).contMDiff.continuous.aestronglyMeasurable]
    have heq : (fun y => f.comp ψ.toContMDiffMap (ψ.symm y)) = fun y => f y := by
      funext y
      simp
    rw [heq, integral_smul_measure, hfeq.1, smul_zero]
  · intro x
    rw [laplacian_pullback_scale, metricScalarAt_pullback, Curvature.metricScalarAt_scaleMetric, hfeq.2]
    change (1 / (2 * τ))⁻¹ * (S.scalar t (ψ x) - 1 / τ) =
      (1 / (2 * τ))⁻¹ * S.scalar t (ψ x) - 2
    field_simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
theorem tracelessHessAt_pullback_scale (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (ψ : M ≃ₘ⟮I, I⟯ M) (u : C^∞⟮I, M; ℝ⟯) (x : M) (v : Fin 2 → TangentSpace I x) :
    tracelessHessAt (Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ) (u.comp ψ.toContMDiffMap)
        x v = tracelessHessAt g u (ψ x) (fun j => mfderiv I I ψ x (v j)) := by
  have hv : v = vec2 (v 0) (v 1) := by funext j; fin_cases j <;> rfl
  have hw : (fun j => mfderiv I I ψ x (v j)) =
      vec2 (mfderiv I I ψ x (v 0)) (mfderiv I I ψ x (v 1)) := by
    funext j; fin_cases j <;> rfl
  rw [hw, hv, tracelessHessAt_vec2, tracelessHessAt_vec2, laplacian_pullback_scale,
    ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hessFun_pullbackCross,
    Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, hessFun_scaleMetric]
  simp only [vec2, ↓reduceIte, show ¬((1 : Fin 2) = 0) from by decide]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_tracelessHess_normSq_le
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (f : C^∞⟮I, M; ℝ⟯)
    (Mf : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    {t : ℝ} (hM : ∀ x, Mf x = tracelessHessAt (S.family.metric t) f x)
    (ψ : M ≃ₘ⟮I, I⟯ M) (ht : t < flowExtinctionTime S) {C γ : ℝ}
    (hdec : ∀ x, (flowExtinctionTime S - t) ^ (2 + 0) *
        normSq0S (S.family.metric t) x (2 + 0) (iterCov (S.family.metric t) 2 Mf 0 x) ≤
        C * (flowExtinctionTime S - t) ^ γ) (x : M) :
    normSq0S (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x 2
        (tracelessHessAt (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)
          (f.comp ψ.toContMDiffMap) x) ≤
      4 * max C 0 * (flowExtinctionTime S - t) ^ γ := by
  set τ := flowExtinctionTime S - t with hτ
  have hτ0 : 0 < τ := sub_pos.2 ht
  have hten : tracelessHessAt (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)
      (f.comp ψ.toContMDiffMap) x = Metric.Convergence.pullbackTensor02FieldCross ψ Mf x := by
    apply tensor0SSpace_ext 2 x
    intro v
    rw [Metric.Convergence.pullbackTensor02FieldCross_apply, hM, normalizedFlowMetric_eq S ht,
      tracelessHessAt_pullback_scale]
  rw [hten]
  have hnorm := tensor02CovDerivNormWith_pullback_scale (S.family.metric t)
    (1 / (2 * τ)) (normalizedSurfaceMetric_pos ht) ψ Mf 0 x
  rw [← normalizedFlowMetric_eq S ht] at hnorm
  have hdef : tensor02CovDerivNormWith 0 (Metric.Convergence.pullbackTensor02FieldCross ψ Mf)
      (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)
      (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x =
      Real.sqrt (normSq0S (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x 2
        (Metric.Convergence.pullbackTensor02FieldCross ψ Mf x)) := rfl
  rw [hdef] at hnorm
  have hN0 := normSq0S_nonneg (I := I) (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ)
    x 2 (Metric.Convergence.pullbackTensor02FieldCross ψ Mf x)
  set Nsq := normSq0S (S.family.metric t) (ψ x) (2 + 0)
    (iterCov (S.family.metric t) 2 Mf 0 (ψ x)) with hNsq
  have hNsq0 : 0 ≤ Nsq := normSq0S_nonneg (I := I) _ _ _ _
  have hsq : (Real.sqrt (1 / (2 * τ)))⁻¹ = Real.sqrt (2 * τ) := by
    rw [← Real.sqrt_inv, one_div, inv_inv]
  rw [hsq] at hnorm
  have hval : normSq0S (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x 2
      (Metric.Convergence.pullbackTensor02FieldCross ψ Mf x) = (2 * τ) ^ 2 * Nsq := by
    have h2 : Real.sqrt (normSq0S (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ) x 2
        (Metric.Convergence.pullbackTensor02FieldCross ψ Mf x)) ^ 2 =
        (Real.sqrt (2 * τ) ^ (0 + 2) * Real.sqrt Nsq) ^ 2 := by rw [hnorm]
    rw [Real.sq_sqrt hN0, mul_pow, ← pow_mul, Real.sq_sqrt hNsq0] at h2
    rw [h2, show (0 + 2) * 2 = 4 by norm_num]
    have : Real.sqrt (2 * τ) ^ 4 = (2 * τ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    rw [this]
  rw [hval]
  have hd := hdec (ψ x)
  have hτγ : 0 ≤ τ ^ γ := Real.rpow_nonneg hτ0.le γ
  have h1 : τ ^ 2 * Nsq ≤ max C 0 * τ ^ γ :=
    hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτγ)
  nlinarith only [h1, hτγ]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
private theorem tendsto_iSup_metricDerivNorm_of_le [Nonempty M] (k : ℕ → SmoothRiemannianMetric I M)
    (kInf h : SmoothRiemannianMetric I M) (q : ℕ) (B : ℝ) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hup : ∀ j x, metricDerivNorm q (k j) kInf h x ≤ B * a j) :
    Tendsto (fun j => ⨆ x, metricDerivNorm q (k j) kInf h x) atTop (𝓝 0) := by
  have hsup : ∀ j, (⨆ x, metricDerivNorm q (k j) kInf h x) ≤ B * a j :=
    fun j => ciSup_le fun x => hup j x
  have hlo0 : ∀ j, 0 ≤ ⨆ x, metricDerivNorm q (k j) kInf h x := fun j =>
    (Real.sqrt_nonneg _).trans (le_ciSup ((isCompact_range
      (metricDerivNorm_cont (I := I) q (k j) kInf h)).bddAbove) (Classical.arbitrary M))
  have hlim := ha.const_mul B
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlo0 hsup

theorem gauge_limit_round_scalar (hdim : Module.finrank ℝ E = 2)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)) (hS : IsSolutionOn S)
    (hscal : ∀ x, 0 < S.scalar 0 x) (hTeq : T = flowExtinctionTime S)
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hfeq : ∀ t ∈ Ico 0 T, (∫ x, f t x ∂riemannianVolumeMeasure I M (S.family.metric t)) = 0 ∧
      ∀ x, ΔG (S.family.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
    (Mf : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.family.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) {C₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hdec0 : ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + 0) *
          normSq0S (S.family.metric t) x (2 + 0) (iterCov (S.family.metric t) 2 (Mf t) 0 x) ≤
        C₀ * (flowExtinctionTime S - t) ^ γ₀)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ t ∈ Ico 0 T, ∀ x, c ≤ S.scalar t x * (2 * (flowExtinctionTime S - t)))
    {lam : ℝ} (hlam : 0 < lam) (kInf : SmoothRiemannianMetric I M)
    (hlo : ∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * (S.family.metric 0).inner x v v ≤
      (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v)
    (hbd : ∀ q : ℕ, ∃ B : ℝ, (∀ x, metricCovDerivNorm q kInf (S.family.metric 0) x ≤ B) ∧
      ∀ t ∈ Ico t₀ T, ∀ x, metricCovDerivNorm q
        (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.family.metric 0) x ≤ B)
    (hrate : ∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ t ∈ Ico t₀ T, ∀ q ≤ N, ∀ x,
      metricDerivNorm q (Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
        (S.family.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β) :
    ∀ x, metricScalarAt kInf x = 2 := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · intro x; exact isEmptyElim x
  set h := S.family.metric 0 with hh
  set Tst := flowExtinctionTime S with hTst
  set tj : ℕ → ℝ := fun j => T - (T - t₀) / ((j : ℝ) + 2) with htj
  have hd : 0 < T - t₀ := sub_pos.2 ht₀.2
  have htjmem : ∀ j, tj j ∈ Ico t₀ T := by
    intro j
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have h1 : (T - t₀) / ((j : ℝ) + 2) ≤ (T - t₀) / 2 :=
      div_le_div_of_nonneg_left hd.le (by norm_num)
        (by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h2 : 0 < (T - t₀) / ((j : ℝ) + 2) := div_pos hd hj
    exact ⟨by simp only [htj]; linarith only [h1, hd],
      by simp only [htj]; linarith only [h2]⟩
  have htjlt : ∀ j, tj j < Tst := fun j => hTeq ▸ (htjmem j).2
  set k : ℕ → SmoothRiemannianMetric I M :=
    fun j => Diffeomorph.pullbackMetric (normalizedFlowMetric S (tj j)) (ψ (tj j)) with hk
  set fb : ℕ → C^∞⟮I, M; ℝ⟯ := fun j => (f (tj j)).comp (ψ (tj j)).toContMDiffMap with hfb
  have hτlim : ∀ γ : ℝ, 0 < γ → Tendsto (fun j => (Tst - tj j) ^ γ) atTop (𝓝 0) := by
    intro γ hγ
    have := tendsto_rpow_sub_seq (T := T) (t₀ := t₀) hγ
    rw [← hTeq]
    exact this
  obtain ⟨B0, hB0⟩ := hbd 0
  obtain ⟨B1, hB1⟩ := hbd 1
  obtain ⟨B2, hB2⟩ := hbd 2
  set B := max (max B0 B1) B2 with hB
  have hbddk : ∀ j x, ∀ q ≤ 2, metricCovDerivNorm q (k j) h x ≤ B := by
    intro j x q hq
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · exact ((hB0.2 (tj j) (htjmem j) x)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact ((hB1.2 (tj j) (htjmem j) x)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact ((hB2.2 (tj j) (htjmem j) x)).trans (le_max_right _ _)
  obtain ⟨Br, βr, hβr, hBr⟩ := hrate 2
  have hconv : ∀ q ≤ 2, Tendsto (fun j => ⨆ x, metricDerivNorm q (k j) kInf h x) atTop (𝓝 0) :=
    fun q hq => tendsto_iSup_metricDerivNorm_of_le k kInf h q Br (hτlim βr hβr)
      fun j x => hBr (tj j) (htjmem j) q hq x
  have hpois : ∀ j, (∫ x, fb j x ∂riemannianVolumeMeasure I M (k j)) = 0 ∧
      ∀ x, ΔG (k j) (fb j) x = metricScalarAt (k j) x - 2 := fun j =>
    gauge_potential_poisson S (f (tj j)) (ψ (tj j)) (htjlt j)
      (hfeq (tj j) ⟨ht₀.1.le.trans (htjmem j).1, (htjmem j).2⟩)
  obtain ⟨-, -, hclose, hR⟩ := DifferentialGeometry.Geometry.Metric.limit_metric_data (I := I) h k kInf hlam
    (fun j x v => hlo (tj j) (htjmem j) x v) hbddk hconv
  have hRc : ∀ r : SmoothRiemannianMetric I M, Continuous fun x => metricScalarAt r x :=
    fun r => (metricScalar_smooth r).continuous
  have hmeanInf : (∫ x, (metricScalarAt kInf x - 2) ∂riemannianVolumeMeasure I M kInf) = 0 := by
    have hlimI := DifferentialGeometry.Analysis.Integration.Measure.tendsto_integral_of_quadratic_close (I := I) k kInf hclose
      (fun j x => metricScalarAt (k j) x - 2) (fun x => metricScalarAt kInf x - 2)
      (fun j => (hRc (k j)).sub continuous_const) ((hRc kInf).sub continuous_const)
      (fun ε hε => by
        obtain ⟨j₀, hj₀⟩ := hR ε hε
        exact ⟨j₀, fun j hj x => by rw [sub_sub_sub_cancel_right]; exact hj₀ j hj x⟩)
    have hzero : ∀ j, (∫ x, (metricScalarAt (k j) x - 2) ∂riemannianVolumeMeasure I M (k j)) = 0 :=
      fun j => by
        have h1 : (fun x => metricScalarAt (k j) x - 2) = fun x => ΔG (k j) (fb j) x := by
          funext x; rw [(hpois j).2 x]
        rw [h1]
        exact integral_divergence_eq_zero_of_compact (I := I) (k j) (gradG (I := I) (k j) (fb j))
    simp only [hzero] at hlimI
    exact tendsto_nhds_unique hlimI tendsto_const_nhds
  obtain ⟨fInf, hfInf, -⟩ :=
    DifferentialGeometry.Analysis.Laplacian.existsUnique_meanZero_smooth_poisson
      kInf ⟨fun x => metricScalarAt kInf x - 2, (metricScalar_smooth kInf).sub contMDiff_const⟩
      hmeanInf
  have hMlim : Tendsto (fun j => ∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (fb j) x)
      ∂riemannianVolumeMeasure I M (k j)) atTop (𝓝 0) := by
    have hvol : ∀ j, (riemannianVolumeMeasure I M (k j)).real Set.univ =
        totalScalarCurvature h / 2 := by
      intro j
      rw [hk, riemannianVolumeMeasure_pullback, measureReal_def,
        Measure.map_apply (ψ (tj j)).symm.continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, ← measureReal_def, normalizedFlowMetric_eq S (htjlt j)]
      exact surfaceFlow_normalized_area hT S hS hdim hscal
        ⟨ht₀.1.le.trans (htjmem j).1, (htjmem j).2⟩
    have hfmc : ∀ r : SmoothRiemannianMetric I M,
        IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M r) :=
      fun r => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) r
    have hup : ∀ j, (∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (fb j) x)
        ∂riemannianVolumeMeasure I M (k j)) ≤
        4 * max C₀ 0 * (Tst - tj j) ^ γ₀ * (totalScalarCurvature h / 2) := by
      intro j
      calc (∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (fb j) x)
            ∂riemannianVolumeMeasure I M (k j))
          ≤ ∫ _x, (4 * max C₀ 0 * (Tst - tj j) ^ γ₀) ∂riemannianVolumeMeasure I M (k j) := by
            refine integral_mono ((tracelessHess_normSq_continuous hdim (k j)
              (fb j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun x => ?_
            exact gauge_tracelessHess_normSq_le S (f (tj j)) (Mf (tj j))
              (hM (tj j) ⟨ht₀.1.trans_le (htjmem j).1, (htjmem j).2⟩) (ψ (tj j)) (htjlt j)
              (hdec0 (tj j) (htjmem j)) x
        _ = _ := by rw [integral_const, smul_eq_mul, hvol j]; exact mul_comm _ _
    have hlo0 : ∀ j, 0 ≤ ∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (fb j) x)
        ∂riemannianVolumeMeasure I M (k j) :=
      fun j => integral_nonneg fun x => normSq0S_nonneg (I := I) _ _ _ _
    have hlim := ((hτlim γ₀ hγ₀).const_mul (4 * max C₀ 0)).mul_const (totalScalarCurvature h / 2)
    rw [mul_zero, zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlo0 hup
  have hfInf' : (∫ x, fInf x ∂riemannianVolumeMeasure I M kInf) = 0 ∧
      ∀ x, ΔG kInf fInf x = metricScalarAt kInf x - 2 := ⟨hfInf.1, fun x => hfInf.2 x⟩
  have hMinf := tracelessHess_eq_zero_of_limit hdim h k kInf hlam
    (fun j x v => hlo (tj j) (htjmem j) x v) hbddk hconv fb fInf hpois hfInf' hMlim
  obtain ⟨x₀⟩ := hM0
  have hRk : ∀ j, c ≤ metricScalarAt (k j) x₀ := by
    intro j
    rw [hk, metricScalarAt_pullback, normalizedFlowMetric_eq S (htjlt j),
      Curvature.metricScalarAt_scaleMetric]
    have h1 := hlow (tj j) ⟨ht₀.1.le.trans (htjmem j).1, (htjmem j).2⟩ (ψ (tj j) x₀)
    have hτ : 0 < Tst - tj j := sub_pos.2 (htjlt j)
    rw [one_div, inv_inv]
    change c ≤ 2 * (Tst - tj j) * S.scalar (tj j) (ψ (tj j) x₀)
    calc c ≤ S.scalar (tj j) (ψ (tj j) x₀) * (2 * (Tst - tj j)) := h1
      _ = 2 * (Tst - tj j) * S.scalar (tj j) (ψ (tj j) x₀) := mul_comm _ _
  obtain ⟨j₀, hj₀⟩ := hR (c / 2) (by positivity)
  have hpos : metricScalarAt kInf x₀ ≠ 0 := by
    have h1 := hj₀ j₀ le_rfl x₀
    have h2 := hRk j₀
    have h3 := (abs_le.1 h1).2
    intro h0
    rw [h0, sub_zero] at h3
    exact (not_le_of_gt (half_lt_self hc)) (h2.trans h3)
  exact scalar_eq_two_of_tracelessHess_eq_zero hdim kInf fInf hfInf'.2 hMinf ⟨x₀, hpos⟩

end DifferentialGeometry.Geometry
