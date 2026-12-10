module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorTracePullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
public import DifferentialGeometry.Geometry.Metric.HomModelNorm
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.HamiltonIveyComplete
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.ExteriorPower
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Interval.Set.OrdConnected
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

public section

noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.RicciFlow

section Endomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem exists_pos_cutoff_scale (T R B L C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a * R < 1 ∧ T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2)) < 1 := by
  have hmul : ContinuousAt (fun a : ℝ => a * R) 0 :=
    continuousAt_id.mul continuousAt_const
  have herror : ContinuousAt (fun a : ℝ => T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2))) 0 :=
    continuousAt_const.mul ((continuousAt_const.mul
      ((continuousAt_id.mul continuousAt_const).add (continuousAt_id.pow 2))).add
      (continuousAt_const.mul (continuousAt_const.mul (continuousAt_id.pow 2))))
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ a * R < 1 ∧ T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2)) < 1 := by
    have hmul' := hmul.eventually (Iio_mem_nhds (by simp : (0 : ℝ) * R < 1))
    have herror' := herror.eventually (Iio_mem_nhds (by
      simp : T * (B * ((0 : ℝ) * L + 0 ^ 2) + 2 * (C * 0 ^ 2)) < 1))
    filter_upwards [self_mem_nhdsWithin, hmul'.filter_mono nhdsWithin_le_nhds,
      herror'.filter_mono nhdsWithin_le_nhds] with a ha haR haerror
    exact ⟨ha, haR, haerror⟩
  exact hsmall.exists

private theorem hamilton_ivey_of_complete_endomorphism_evolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : ∀ x, Module.finrank ℝ (V x) = 3)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞] (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (hPDE : ∀ t ∈ Ioc 0 T, ∀ x,
      letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (S.metric t) (cov t) (fun y => A t y) x +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : ∀ t x, (A t x).toLinearMap.IsSymmetric)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, A p.1 p.2⟩ : TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (univ : Set M)))
    (htrace : ∀ t ∈ Icc 0 T, ∀ x,
      LinearMap.trace ℝ (V x) (A t x).toLinearMap = S.scalar t x)
    (O : M) (hneg : (⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v) < 0) :
    (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v)) *
      (Real.log (T * (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v))) - 3) ≤
      S.scalar T O := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdimE]; decide⟩
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨K, hK, hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact
    S hS isCompact_Icc hslab hcomplete O 1
  obtain ⟨C, hC, hprofile⟩ := Analysis.Calculus.Cutoff.Profile.exists_deriv_sq
  let B := Analysis.Calculus.Cutoff.Profile.derivBound
  obtain ⟨a, ha, haR, haerror⟩ := exists_pos_cutoff_scale T 1 B
    (2 * (Module.finrank ℝ E - 1 : ℝ) * B ^ 2 / 1 + K * 1) C
  let χ : ℝ → M → ℝ := fun s y => Analysis.Calculus.Cutoff.Profile.evalue
    (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.metric s) O y)
  let δ := B * (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * B ^ 2 / 1 + K * 1) + a ^ 2)
  let ε := C * a ^ 2
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    rw [hdimE]
    have hB : 0 ≤ B := Analysis.Calculus.Cutoff.Profile.derivBound_nonneg
    norm_num
    positivity
  have hε : 0 ≤ ε := mul_nonneg hC (sq_nonneg a)
  obtain ⟨L, hL, hsupport⟩ := exists_compact_distance_cutoff_support S.metric
    hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O ha
  have hχcont := continuousOn_distance_cutoff S.metric ordConnected_Icc
    (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O a
  let : IsContinuousRiemannianBundle F V := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := F) (E := V)
    exact ⟨g, hg.continuous, hinner⟩
  have hscalar (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      -3 ≤ t * LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
    rw [htrace t ⟨ht.1.le, ht.2⟩ x]
    have h := scalar_curvature_lower_bound_of_complete S hS ht.1.le
      (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hregular ⟨hs.1, hs.2.le.trans ht.2⟩)
      (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2⟩) x
    rw [hdimE] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hscalarR : ∀ t ∈ Ioc 0 T, ∀ x, -3 ≤ t * S.scalar t x := by
    intro t ht x
    rw [← htrace t ⟨ht.1.le, ht.2⟩ x]
    exact hscalar t ht x
  have hcut (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :=
    distance_cutoff_lower_support_with_gradient_ratio S hS (hregular ht) ht.1
      (hcomplete t ⟨ht.1.le, ht.2⟩) O (show (0 : ℝ) < 1 by norm_num) hK
      (fun y hy v => (le_abs_self _).trans (hRic t ⟨ht.1.le, ht.2⟩ y hy.le v))
      ha.le haR hprofile x
  have hself : χ T O = 1 := by
    simp only [χ, riemannianEDistOf_self, mul_zero]
    exact Analysis.Calculus.Cutoff.Profile.evalue_one_of_le (by norm_num)
  exact hamilton_ivey_inequality_of_complete_endomorphism_evolution
    (I := I) (M := M) (F := F) (V := V)
    (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) S.scalar hT
    (fun t ht => rfl) hscalarR O χ hL
    (hχcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (fun t ht x => Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _) hsupport hself
    hδ hε haerror
    (fun t ht x _ => by
      obtain ⟨φ, heq, hle, htime, hspace, hgrad, hP, hG⟩ := hcut t ht x
      exact ⟨φ, hle, heq, htime, hspace, hgrad, hP, hG⟩)
    cov hcov A hPDE (fun t ht x => hA t x) hAcont hdim htrace hneg

end Endomorphism

section FixedInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable [SigmaCompactSpace M]

omit [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [SigmaCompactSpace M] in
private theorem actual_curvature_operator_trace_of_metric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I))
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ x v w, g.inner x (ι x v) (ι x w) = ⟪v, w⟫_ℝ)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    LinearMap.trace ℝ (⋀[ℝ]^2 (V x))
      (exteriorPower.traceNormalizedCurvatureEndomorphism
        ((metricRm04At g x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
        ((mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).compContinuousLinearMap
            (ι x).toContinuousLinearMap)).toLinearMap = metricScalarAt g x := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  exact trace_traceNormalizedCurvatureEndomorphism_metric_pullback g
    (RiemannianMetric.ofInnerProductSpace V) ι hmetric x hdim

omit [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [SigmaCompactSpace M] in
private theorem actual_curvature_operator_minimum_of_metric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I))
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ x v w, g.inner x (ι x v) (ι x w) = ⟪v, w⟫_ℝ)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (⨅ v : {v : ⋀[ℝ]^2 (V x) // v ≠ 0},
      (exteriorPower.traceNormalizedCurvatureEndomorphism
        ((metricRm04At g x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
        ((mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).compContinuousLinearMap
            (ι x).toContinuousLinearMap)).rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have hRbar := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
    (E := V x)
    ((metricRm04At g x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).compContinuousLinearMap
        (ι x).toContinuousLinearMap)
  have hdbar : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
    rw [exteriorPower.finrank_eq, hdim]
    norm_num
  rw [hRbar.iInf_rayleighQuotient_eq_eigenvalues_last (n := 2) hdbar]
  exact traceNormalizedCurvatureEndomorphism_metric_pullback_eigenvalues_last
    g
    (RiemannianMetric.ofInnerProductSpace V) ι hmetric x hdim
    ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩

omit [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [SigmaCompactSpace M] in
private theorem actual_curvature_operator_minimum
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ x v w, (S.metric t).inner x (ι x v) (ι x w) = ⟪v, w⟫_ℝ)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (⨅ v : {v : ⋀[ℝ]^2 (V x) // v ≠ 0},
      (exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.rm04 t x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
        ((mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x)).compContinuousLinearMap
            (ι x).toContinuousLinearMap)).rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  exact actual_curvature_operator_minimum_of_metric (F := F) (S.metric t)
    ι hmetric x hdim

private theorem hamilton_ivey_of_complete_fixed_inner_product
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : Module.finrank ℝ F = 3)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.metric 0).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫_ℝ)
    (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  obtain ⟨ι, hinit, hmetric, A, hAeq, hAsym, hAsmooth, hAcont, hPDE⟩ :=
    exists_uhlenbeck_curvatureOperator_sections_evolution
      (F := F) (V := V) S hS ordConnected_Icc (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
      hregular hdim ι₀ hι₀ h₀
  classical
  have hcov (t : Icc (0 : ℝ) T) := hPDE t.val t.property
  choose covJ hcovsmooth hcovmetric hcovPDE using hcov
  let cov : ℝ → CovariantDerivative I (⋀[ℝ]^2 F) (fun y => ⋀[ℝ]^2 (V y)) :=
    fun t => if ht : t ∈ Icc 0 T then covJ ⟨t, ht⟩ else covJ ⟨0, le_rfl, hT.le⟩
  have hsmooth (t : ℝ) : ContMDiffCovariantDerivative (cov t) ∞ := by
    dsimp only [cov]
    split_ifs <;> exact hcovsmooth _
  have hmetriccov (t : ℝ) : (cov t).IsMetricCompatible := by
    dsimp only [cov]
    split_ifs <;> exact hcovmetric _
  have hPDEcov (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :=
    (hcovPDE ⟨t, ht.1.le, ht.2⟩ x).mono
      (show Icc 0 t ⊆ Icc 0 T from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  have htrace (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
      LinearMap.trace ℝ (⋀[ℝ]^2 (V x)) (A t x).toLinearMap = S.scalar t x := by
    as_aux_lemma =>
      refine (congrArg (fun B : ⋀[ℝ]^2 (V x) →L[ℝ] ⋀[ℝ]^2 (V x) =>
        LinearMap.trace ℝ (⋀[ℝ]^2 (V x)) B.toLinearMap) (hAeq t ht x)).trans ?_
      exact actual_curvature_operator_trace_of_metric (F := F) (S.metric t)
        (ι t) (hmetric t ht) x
        ((VectorBundle.finrank_eq ℝ F V x).trans hdim)
  have hmin : (⨅ v : {v : ⋀[ℝ]^2 (V O) // v ≠ 0}, (A T O).rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
        ⟨metricRm04At (S.metric T) O,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ := by
    as_aux_lemma =>
      refine (congrArg (fun B : ⋀[ℝ]^2 (V O) →L[ℝ] ⋀[ℝ]^2 (V O) =>
        ⨅ v : {v : ⋀[ℝ]^2 (V O) // v ≠ 0}, B.rayleighQuotient v)
        (hAeq T ⟨hT.le, le_rfl⟩ O)).trans ?_
      exact actual_curvature_operator_minimum (F := F) S T (ι T)
        (hmetric T ⟨hT.le, le_rfl⟩) O ((VectorBundle.finrank_eq ℝ F V O).trans hdim)
  let _ : ∀ t, ContMDiffCovariantDerivative (cov t) ∞ := hsmooth
  have hdimext (x : M) : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
    rw [exteriorPower.finrank_eq, VectorBundle.finrank_eq ℝ F V x, hdim]
    norm_num
  have hp (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (S.metric t) (cov t) (fun y => A t y) x +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t := by
    have htcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    change HasDerivWithinAt (fun s => A s x)
      (rawBundleEndomorphismConnLap (I := I) (S.metric t)
        (if h : t ∈ Icc 0 T then covJ ⟨t, h⟩ else covJ ⟨0, le_rfl, hT.le⟩)
        (fun y => A t y) x +
        (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap) _ _
    rw [dite_eq_left htcc]
    exact hPDEcov t ht x
  have hbound := hamilton_ivey_of_complete_endomorphism_evolution
    (I := I) (M := M) (F := ⋀[ℝ]^2 F) (V := fun x => ⋀[ℝ]^2 (V x))
    S hS hT hslab (fun _ ht => hregular ⟨ht.1.le, ht.2⟩) hcomplete hdimE hdimext
    cov hmetriccov A hp hAsym hAcont htrace O (by
      rw [hmin]
      exact mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 from zero_lt_two) hneg)
  simpa only [hmin] using hbound

end FixedInnerProduct

section FixedMetric
open DifferentialGeometry.Geometry.Metric (MetricFiberData)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

variable [SigmaCompactSpace M]

private theorem hamilton_ivey_of_complete_fixed_metric
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : Module.finrank ℝ F = 3)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.metric 0).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  exact hamilton_ivey_of_complete_fixed_inner_product S hS hT hslab hregular hcomplete
    hdimE hdim ι₀ hιnew h₀ O hneg

end FixedMetric

section Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private theorem hamilton_ivey_of_complete_regular_slab
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  exact hamilton_ivey_of_complete_fixed_metric (F := E) (V := TangentSpace I)
    S hS hT hslab hregular hcomplete hdim hdim (S.metric 0)
    (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) from
      (contMDiff_id : ContMDiff I I ∞ (fun x : M => x)).clm_bundle_id)
    (fun _ _ _ => rfl) O hneg

private theorem logarithmic_bound_of_time_shifts {T q r : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hbound : ∀ σ ∈ Ioo 0 T, q * (Real.log ((T - σ) * q) - 3) ≤ r) :
    q * (Real.log (T * q) - 3) ≤ r := by
  have harg : ContinuousAt (fun σ : ℝ => (T - σ) * q) 0 :=
    (continuousAt_const.sub continuousAt_id).mul continuousAt_const
  have hlog : ContinuousAt (fun σ : ℝ => Real.log ((T - σ) * q)) 0 :=
    harg.log (by simpa only [sub_zero] using (mul_pos hT hq).ne')
  have hcont : ContinuousAt (fun σ : ℝ => q * (Real.log ((T - σ) * q) - 3)) 0 :=
    continuousAt_const.mul (hlog.sub continuousAt_const)
  have hlim : Tendsto (fun σ : ℝ => q * (Real.log ((T - σ) * q) - 3))
      (𝓝[>] 0) (𝓝 (q * (Real.log (T * q) - 3))) := by
    simpa only [sub_zero] using
      (hcont.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hT] with σ hσ
  exact hbound σ hσ

private theorem hamilton_ivey_of_complete_regular_endpoint
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
    ⟨metricRm04At (S.metric T) O,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
  have hν : 0 < -ν :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 from zero_lt_two) hneg)
  change (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O
  apply logarithmic_bound_of_time_shifts hT hν
  intro σ hσ
  have hslab' : Icc 0 (T - σ) ⊆ (D.timeShift σ).carrier := by
    intro t ht
    change t + σ ∈ D.carrier
    apply hslab
    exact ⟨add_nonneg ht.1 hσ.1.le, (le_sub_iff_add_le).mp ht.2⟩
  have hregular' : Icc 0 (T - σ) ⊆ (D.timeShift σ).regular := by
    intro t ht
    change t + σ ∈ D.regular
    apply hregular
    exact ⟨add_pos_of_nonneg_of_pos ht.1 hσ.1, (le_sub_iff_add_le).mp ht.2⟩
  have hcomplete' : ∀ t ∈ Icc 0 (T - σ),
      RiemannianMetricComplete (I := I) ((S.timeShift σ).metric t) := by
    intro t ht
    change RiemannianMetricComplete (I := I) (S.metric (t + σ))
    apply hcomplete
    exact ⟨add_nonneg ht.1 hσ.1.le, (le_sub_iff_add_le).mp ht.2⟩
  have hneg' : leastCurvatureOperatorEigenvalueAt (I := I) ((S.timeShift σ).metric (T - σ)) O
      ⟨metricRm04At ((S.timeShift σ).metric (T - σ)) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule ((S.timeShift σ).metric (T - σ)) O⟩ < 0 := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, sub_add_cancel] using hneg
  have hbound := hamilton_ivey_of_complete_regular_slab (S.timeShift σ) (isSolutionOn_timeShift hS σ)
    (sub_pos.mpr hσ.2) hslab' hregular' hcomplete' hdim O hneg'
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar, sub_add_cancel, ν] using hbound

private theorem endpoint_logarithmic_estimate {T : ℝ} {q r : ℝ → ℝ}
    (hT : 0 < T) (hqcont : ContinuousOn q (Icc 0 T))
    (hrcont : ContinuousOn r (Icc 0 T)) (hqT : 0 < q T)
    (hbound : ∀ t ∈ Ioo 0 T, 0 < q t → q t * (Real.log (t * q t) - 3) ≤ r t) :
    q T * (Real.log (T * q T) - 3) ≤ r T := by
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hqTcont : ContinuousWithinAt q (Icc 0 T) T := hqcont T hTmem
  have hrTcont : ContinuousWithinAt r (Icc 0 T) T := hrcont T hTmem
  have hqIoo : ContinuousWithinAt q (Ioo 0 T) T :=
    hqTcont.mono Ioo_subset_Icc_self
  have harg : ContinuousWithinAt (fun t : ℝ => t * q t) (Ioo 0 T) T :=
    continuousWithinAt_id.mul hqIoo
  have hlog : ContinuousWithinAt (fun t : ℝ => Real.log (t * q t)) (Ioo 0 T) T :=
    harg.log (by simpa using (mul_pos hT hqT).ne')
  have hrIoo : ContinuousWithinAt r (Ioo 0 T) T :=
    hrTcont.mono Ioo_subset_Icc_self
  have hF : ContinuousWithinAt (fun t : ℝ => q t * (Real.log (t * q t) - 3))
      (Ioo 0 T) T := hqIoo.mul (hlog.sub_const 3)
  have hlim : Tendsto (fun t : ℝ => q t * (Real.log (t * q t) - 3))
      (𝓝[Ioo 0 T] T) (𝓝 (q T * (Real.log (T * q T) - 3))) := by
    exact hF.tendsto
  let : (𝓝[Ioo 0 T] T).NeBot := right_nhdsWithin_Ioo_neBot hT
  apply le_of_tendsto_of_tendsto hlim hrIoo.tendsto
  filter_upwards [self_mem_nhdsWithin, hqIoo.tendsto.eventually (Ioi_mem_nhds hqT)] with t ht hqt
  exact hbound t ht hqt

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem continuousOn_least_curvature_eigenvalue_on_slab
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioo 0 T ⊆ D.regular) (hdim : Module.finrank ℝ E = 3) (O : M) :
    ContinuousOn (fun t => leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) O
      ⟨metricRm04At (S.metric t) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) O⟩) (Icc 0 T) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hclosed : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT.le) :=
    isSolutionOn_timeRestrict hS hslab hregular
  exact continuousOn_leastCurvatureOperatorEigenvalueAt_time hT
    S hclosed
    (fun x => (VectorBundle.finrank_eq ℝ E (TangentSpace I) x).trans hdim) O

theorem hamilton_ivey_inequality_of_complete
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric T) O
      ⟨metricRm04At (S.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ν : ℝ → ℝ := fun t => 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) O
    ⟨metricRm04At (S.metric t) O,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) O⟩
  have hνcont : ContinuousOn ν (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_least_curvature_eigenvalue_on_slab
      S hS hT hslab hregular hdim O)
  have hrcont := hS.scalarCont.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨hslab ht, Set.mem_univ O⟩)
  change (-ν T) * (Real.log (T * (-ν T)) - 3) ≤ S.scalar T O
  apply endpoint_logarithmic_estimate (q := fun t => -ν t) (r := fun t => S.scalar t O)
    hT hνcont.neg hrcont
    (neg_pos.mpr (mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 from zero_lt_two) hneg))
  intro t ht hq
  have hnt : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) O
      ⟨metricRm04At (S.metric t) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) O⟩ < 0 := by
    apply lt_of_not_ge
    intro hnonneg
    exact (not_lt_of_ge (mul_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two) hnonneg))
      (neg_pos.mp hq)
  have hbound := hamilton_ivey_of_complete_regular_endpoint (I := I) (M := M) S hS ht.1
    (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2.le⟩)
    (fun s hs => hregular ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2.le⟩) hdim O hnt
  exact hbound

theorem hamilton_ivey_inequality_on_interval_of_complete
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.metric b) O
      ⟨metricRm04At (S.metric b) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric b) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric b) O
      ⟨metricRm04At (S.metric b) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric b) O⟩
    (-ν) * (Real.log ((b - a) * (-ν)) - 3) ≤ S.scalar b O := by
  have hslab' : Icc 0 (b - a) ⊆ (D.timeShift a).carrier := by
    intro t ht
    change t + a ∈ D.carrier
    apply hslab
    constructor <;> linarith [ht.1, ht.2]
  have hregular' : Ioo 0 (b - a) ⊆ (D.timeShift a).regular := by
    intro t ht
    change t + a ∈ D.regular
    apply hregular
    constructor <;> linarith [ht.1, ht.2]
  have hcomplete' : ∀ t ∈ Icc 0 (b - a),
      RiemannianMetricComplete (I := I) ((S.timeShift a).metric t) := by
    intro t ht
    change RiemannianMetricComplete (I := I) (S.metric (t + a))
    apply hcomplete
    constructor <;> linarith [ht.1, ht.2]
  have hneg' : leastCurvatureOperatorEigenvalueAt (I := I) ((S.timeShift a).metric (b - a)) O
      ⟨metricRm04At ((S.timeShift a).metric (b - a)) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule ((S.timeShift a).metric (b - a)) O⟩ < 0 := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, sub_add_cancel] using hneg
  have h := hamilton_ivey_inequality_of_complete (I := I) (M := M)
    (S.timeShift a) (isSolutionOn_timeShift hS a) (sub_pos.mpr hab)
    hslab' hregular' hcomplete' hdim O hneg'
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar, sub_add_cancel] using h

theorem curvatureOperator_nonnegative_of_complete_ancient
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {t : ℝ}
    (hcarrier : Iic t ⊆ D.carrier) (hregular : Iio t ⊆ D.regular)
    (hcomplete : ∀ s ∈ Iic t,
      RiemannianMetricComplete (I := I) (S.metric s))
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    (⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩
  have hnonneg : 0 ≤ leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x A := by
    by_contra h
    have hneg := lt_of_not_ge h
    let q := -(2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x A)
    have hq : 0 < q := neg_pos.mpr (mul_neg_of_pos_of_neg zero_lt_two hneg)
    let a := t - Real.exp (S.scalar t x / q + 4) / q
    have ha : 0 < t - a := by
      dsimp [a]
      rw [sub_sub_cancel]
      exact div_pos (Real.exp_pos _) hq
    have hat : a < t := sub_pos.mp ha
    have hslab : Icc a t ⊆ D.carrier := by
      intro r hr
      exact hcarrier hr.2
    have hreg : Ioo a t ⊆ D.regular := by
      intro r hr
      exact hregular hr.2
    have hcomplete' : ∀ s ∈ Icc a t,
        RiemannianMetricComplete (I := I) (S.metric s) := by
      intro s hs
      exact hcomplete s hs.2
    have hpinch := hamilton_ivey_inequality_on_interval_of_complete
      (I := I) (M := M) S hS hat hslab hreg hcomplete' hdim x
      (by change leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x A < 0
          exact hneg)
    change q * (Real.log ((t - a) * q) - 3) ≤ S.scalar t x at hpinch
    have harg : (t - a) * q = Real.exp (S.scalar t x / q + 4) := by
      dsimp [a]
      rw [sub_sub_cancel]
      exact div_mul_cancel₀ _ hq.ne'
    rw [harg, Real.log_exp] at hpinch
    have hcancel : q * (S.scalar t x / q) = S.scalar t x :=
      mul_div_cancel₀ _ hq.ne'
    linarith only [hpinch, hcancel, hq]
  exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    (I := I) (M := M) (S.metric t) hdim).mp hnonneg

end Intrinsic
end DifferentialGeometry.RicciFlow

end
