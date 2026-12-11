module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.FieldIdentification
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Measurability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Potential.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def conjugateHeatLaplacianDifferenceCoefficient
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (t : Real) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real))
        0 0 ((0 : Real) + 2) →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0 :=
  (lapDiff (I := I) (M := M) S.metric T t).comp
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (2 : Real) ≤ 0 + 2 by norm_num))

noncomputable def conjugateHeatPotentialCoefficient
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (t : Real) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real))
        0 0 ((0 : Real) + 1) →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0 :=
  (conjugateHeatPotentialOperator (I := I) (M := M) S T t).comp
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (1 : Real) ≤ 0 + 1 by norm_num))

private theorem coefficient_comp_control
    {F G K : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    [NormedAddCommGroup G] [NormedSpace Real G]
    [NormedAddCommGroup K] [NormedSpace Real K]
    {a b C : Real} {A : Real → G →L[Real] K}
    (hcont : ContinuousOn A (Set.Icc 0 b))
    (hbound : ∀ s ∈ Set.Icc (0 : Real) b, ‖A s‖ ≤ C)
    (inc : F →L[Real] G) (hinc : ‖inc‖ ≤ 1) (hab : a ≤ b) :
    AEStronglyMeasurable (fun s => (A s).comp inc) (timeMeasure a) ∧
      ∀ᵐ s ∂timeMeasure a, ‖(A s).comp inc‖ ≤ C := by
  let : SecondCountableTopologyEither Real (F →L[Real] K) :=
    ⟨Or.inl inferInstance⟩
  have hsub : Set.Icc (0 : Real) a ⊆ Set.Icc 0 b :=
    fun _ hs => ⟨hs.1, hs.2.trans hab⟩
  have hc := (hcont.mono hsub).clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => inc) (Set.Icc 0 a))
  unfold timeMeasure
  refine ⟨hc.aestronglyMeasurable measurableSet_Icc, ?_⟩
  apply (ae_restrict_iff' measurableSet_Icc).2
  exact Eventually.of_forall fun s hs =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((calc
        ‖A s‖ * ‖inc‖ ≤ ‖A s‖ * 1 :=
          mul_le_mul_of_nonneg_left hinc (norm_nonneg (A s))
        _ = ‖A s‖ := mul_one _).trans (hbound s (hsub hs)))

theorem exists_conjugate_heat_coefficient_control
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime) :
    ∃ (tau : Real) (C2 C1 : NNReal),
      0 < tau ∧ tau ≤ 1 ∧
      AEStronglyMeasurable
        (fun s : Real => conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T s)
        (timeMeasure tau) ∧
      (∀ᵐ s ∂timeMeasure tau,
        ‖conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T s‖ ≤ (C2 : Real)) ∧
      AEStronglyMeasurable
        (fun s : Real => conjugateHeatPotentialCoefficient (I := I) (M := M) S T s)
        (timeMeasure tau) ∧
      (∀ᵐ s ∂timeMeasure tau,
        ‖conjugateHeatPotentialCoefficient (I := I) (M := M) S T s‖ ≤ (C1 : Real)) ∧
      (C2 : Real) * (1 + tau) +
          (C1 : Real) * (2 * Real.sqrt tau) < 1 ∧
      ∀ᵐ s ∂timeMeasure tau,
        ∀ u : Tensor.SobolevScale.TensorHs (I := I) (M := M)
            (S.metric (T : Real)) 0 0 2,
          (u,
              Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) (S.metric (T : Real)) 0 0)
                (lapDiff (I := I) (M := M) S.metric T s u)) ∈
            closure
              (Set.range fun
                v : ScalarH2Core (I := I) (M := M)
                    (S.metric (T : Real)) =>
                  ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
                      (S.metric (T : Real)) 0 0 2),
                    lapDiffCore (I := I) (M := M)
                      (S.metric (T : Real))
                      (S.metric ((T : Real) - s)) v)) := by
  let _ : SeminormedAddCommGroup
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real))
          0 0 (0 + 2) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : SeminormedAddCommGroup
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real))
          0 0 (0 + 1) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) (S.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let C2 : NNReal := ⟨(1 / 4 : Real), by norm_num⟩
  have hC2pos : 0 < (C2 : Real) := by
    change 0 < (1 / 4 : Real)
    norm_num
  obtain ⟨tau2, htau2, htau2one, hcont2, _hmeas2, hbound2, _hboundAE2⟩ :=
    lapDiff_short_time_continuous_bound (I := I) (M := M) S.metric hS.smoothMetric T
      (epsilon := (C2 : Real)) hC2pos
  obtain ⟨tau1, htau1, htau1one, C1, hcont1, _hmeas1, hbound1, _hboundAE1⟩ :=
    exists_conjugateHeatPotentialOperator_bound_on_small_interval (I := I) (M := M) S hS T
  let f : Real → Real := fun t =>
    (C2 : Real) * (1 + t) + (C1 : Real) * (2 * Real.sqrt t)
  have hfcont : ContinuousAt f 0 := by
    fun_prop
  have hfzero : f 0 < 1 := by
    change (1 / 4 : Real) * (1 + 0) + (C1 : Real) * (2 * Real.sqrt 0) < 1
    rw [Real.sqrt_zero]
    norm_num
  have hfsmall : {t : Real | f t < 1} ∈ 𝓝 0 := by
    exact hfcont.eventually_lt_const hfzero
  have hsafe := inter_mem hfsmall
    (lapDiff_graph_mem_closure (I := I) (M := M) S.metric hS.smoothMetric T)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hsafe
  let tau : Real := min (min tau1 tau2) (delta / 2)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact lt_min (lt_min htau1 htau2) (half_pos hdelta)
  have htau_tau1 : tau ≤ tau1 :=
    (min_le_left (min tau1 tau2) (delta / 2)).trans (min_le_left tau1 tau2)
  have htau_tau2 : tau ≤ tau2 :=
    (min_le_left (min tau1 tau2) (delta / 2)).trans (min_le_right tau1 tau2)
  have htauone : tau ≤ 1 := htau_tau1.trans htau1one
  obtain ⟨hmeas2', hbound2'⟩ := coefficient_comp_control hcont2 hbound2
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (2 : Real) ≤ 0 + 2 by norm_num))
    (Tensor.SobolevScale.Embedding.tensorHsInclusion_opNorm_le_one (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (2 : Real) ≤ 0 + 2 by norm_num)) htau_tau2
  obtain ⟨hmeas1', hbound1'⟩ := coefficient_comp_control hcont1 hbound1
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (1 : Real) ≤ 0 + 1 by norm_num))
    (Tensor.SobolevScale.Embedding.tensorHsInclusion_opNorm_le_one (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0)
      (show (1 : Real) ≤ 0 + 1 by norm_num)) htau_tau1
  have htaudelta : tau < delta :=
    (min_le_right (min tau1 tau2) (delta / 2)).trans_lt (half_lt_self hdelta)
  have hf_tau : f tau < 1 := by
    have htauBall : tau ∈ Metric.ball (0 : Real) delta := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg htau.le]
      exact htaudelta
    exact (hball htauBall).1
  have hballOn : ∀ s ∈ Set.Icc (0 : Real) tau,
      s ∈ Metric.ball (0 : Real) delta := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htaudelta
  have hballAE : ∀ᵐ s ∂timeMeasure tau,
      s ∈ Metric.ball (0 : Real) delta := by
    unfold timeMeasure
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall hballOn)
  have hgraphAE := hballAE.mono (fun s hs => (hball hs).2)
  exact ⟨tau, C2, C1, htau, htauone, hmeas2', hbound2', hmeas1',
    hbound1', hf_tau, hgraphAE⟩

theorem exists_strong_conjugate_heat_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime)
    (u0 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 ((0 : Real) + 2)) :
    let q := S.metric (T : Real)
    let A2 : Real → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 (0 + 2) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
      fun t => conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T t
    let A1 : Real → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 (0 + 1) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
      fun t => conjugateHeatPotentialCoefficient (I := I) (M := M) S T t
    ∃ (tau : Real) (htau : 0 < tau) (_htau1 : tau ≤ 1)
      (C2 C1 : NNReal)
      (hA2 : AEStronglyMeasurable A2 (timeMeasure tau))
      (hC2 : ∀ᵐ t ∂timeMeasure tau, ‖A2 t‖ ≤ (C2 : Real))
      (hA1 : AEStronglyMeasurable A1 (timeMeasure tau))
      (hC1 : ∀ᵐ t ∂timeMeasure tau, ‖A1 t‖ ≤ (C1 : Real))
      (u : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := q) (r := 0) (s := 0) 0 tau)
      (force : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0) tau),
      u = maximalRegularityDuhamelMap (I := I) (M := M) 0 htau u0 force ∧
      force =
        timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              0 htau u0 force) +
          timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              0 htau u0 force) ∧
      timeH1.trace0 _ tau u =
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
          (show (0 : Real) ≤ 0 + 2 by norm_num) u0 ∧
      timeH1.timeDeriv _ tau u =
        timeScaleLaplacian (I := I) (M := M) 0
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              0 htau u0 force) +
          (timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                0 htau u0 force) +
            timeOp A1 hA1 C1 hC1
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
                0 htau u0 force)) ∧
      (∀ᵐ s ∂timeMeasure tau,
          ∀ w : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2,
            (w,
                Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) q 0 0)
                  (lapDiff (I := I) (M := M) S.metric T s w)) ∈
              closure
                (Set.range fun v : ScalarH2Core (I := I) (M := M) q =>
                  ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2),
                    lapDiffCore (I := I) (M := M) q
                      (S.metric ((T : Real) - s)) v))) ∧
      (fun s =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 2 by norm_num)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              0 htau u0 force s))
        =ᵐ[timeMeasure tau] u.toFun ∧
      (fun s =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 1 by norm_num)
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              0 htau u0 force s))
        =ᵐ[timeMeasure tau] u.toFun := by
  dsimp only
  obtain ⟨tau, C2, C1, htau, htau1, hA2, hC2, hA1, hC1, hsmall,
      hgraph⟩ :=
    exists_conjugate_heat_coefficient_control (I := I) (M := M) S hS T
  let A2 : Real → Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (0 + 2) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M)
          (S.metric (T : Real)) 0 0 0 :=
    fun t => conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T t
  let A1 : Real → Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (0 + 1) →L[Real]
        Tensor.SobolevScale.TensorHs (I := I) (M := M)
          (S.metric (T : Real)) 0 0 0 :=
    fun t => conjugateHeatPotentialCoefficient (I := I) (M := M) S T t
  have hA2' : AEStronglyMeasurable A2 (timeMeasure tau) := by
    simpa only [A2] using hA2
  have hC2' : ∀ᵐ t ∂timeMeasure tau, ‖A2 t‖ ≤ (C2 : Real) := by
    simpa only [A2] using hC2
  have hA1' : AEStronglyMeasurable A1 (timeMeasure tau) := by
    simpa only [A1] using hA1
  have hC1' : ∀ᵐ t ∂timeMeasure tau, ‖A1 t‖ ≤ (C1 : Real) := by
    simpa only [A1] using hC1
  obtain ⟨u, force, hu, hforce, htrace, hderiv⟩ :=
    exists_nonautonomous_strong_solution (I := I) (M := M)
      (g := S.metric (T : Real)) (r := 0) (s := 0) (a := 0)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        (S.metric (T : Real)) 0 0)
      htau htau1 u0 A2 hA2' C2 hC2' A1 hA1' C1 hC1' hsmall
  have hfield2 := solutionField_toFun_ae (I := I) (M := M)
    (g := S.metric (T : Real)) (r := 0) (s := 0) (a := 0)
    htau
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      (S.metric (T : Real)) 0 0)
    u0 force
  have hfield2' :
      (fun s =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := S.metric (T : Real)) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 2 by norm_num)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              0 htau u0 force s))
        =ᵐ[timeMeasure tau] u.toFun := by
    simpa only [hu] using hfield2
  have hfield1 := solutionFieldHa1_toFun_ae (I := I) (M := M)
    (g := S.metric (T : Real)) (r := 0) (s := 0) (a := 0)
    htau htau1
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      (S.metric (T : Real)) 0 0)
    u0 force
  have hfield1' :
      (fun s =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := S.metric (T : Real)) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 1 by norm_num)
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              0 htau u0 force s))
        =ᵐ[timeMeasure tau] u.toFun := by
    simpa only [hu] using hfield1
  exact ⟨tau, htau, htau1, C2, C1, hA2', hC2', hA1', hC1', u,
    force, hu, hforce, htrace, hderiv, hgraph, hfield2', hfield1'⟩

theorem conj_weak_ae
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime)
    (u0 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 ((0 : Real) + 2)) :
    let q := S.metric (T : Real)
    let J := Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
    ∃ (tau : Real) (htau : 0 < tau) (_htau1 : tau ≤ 1)
      (u : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := q) (r := 0) (s := 0) 0 tau)
      (force : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0) tau),
      timeH1.trace0 _ tau u =
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 2 by norm_num) u0 ∧
      ∀ᵐ t ∂timeMeasure tau,
        let U2 := maximalRegularityDuhamelSolutionField (I := I) (M := M)
          0 htau u0 force t
        let U1 := maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
          0 htau u0 force t
        let V2 := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (show (2 : Real) ≤ 0 + 2 by norm_num) U2
        let V1 := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (show (1 : Real) ≤ 0 + 1 by norm_num) U1
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 2 by norm_num) U2 = u.toFun t ∧
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (show (0 : Real) ≤ 0 + 1 by norm_num) U1 = u.toFun t ∧
        (∀ w : ScalarH2Core (I := I) (M := M) q,
          HasDerivWithinAt
              (fun s => inner Real (J (u.toFun s))
                (SmoothCcTensor.toL2
                  (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)))
              (inner Real (J (u.deriv t))
                (SmoothCcTensor.toL2
                  (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)))
              (Set.Icc 0 tau) t ∧
          (V2,
              inner Real
                (J (u.deriv t -
                  tensorScaleLaplacian (I := I) (M := M) 0 U2 -
                  conjugateHeatPotentialCoefficient (I := I) (M := M) S T t U1))
                (SmoothCcTensor.toL2
                  (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2))) ∈
            closure
              (Set.range fun v : ScalarH2Core (I := I) (M := M) q =>
                ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2),
                  ∫ x, (ΔG (I := I) (S.metric ((T : Real) - t))
                          ⟨reprScalar0 (I := I) (M := M) v.1 v.2,
                            reprScalar0_smooth (I := I) (M := M) v.1 v.2⟩ x -
                        ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) *
                      reprScalar0 (I := I) (M := M) w.1 w.2 x
                    ∂(riemannianVolumeMeasure (I := I) (M := M) q)))) ∧
        (∀ v : ScalarH1Core (I := I) (M := M) q,
          inner Real (J (conjugateHeatPotentialCoefficient (I := I) (M := M) S T t U1))
              (Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (show (0 : Real) ≤ 1 by norm_num) v.1) =
            inner Real
              (Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (show (0 : Real) ≤ 1 by norm_num) V1)
              (scalarPotCore (I := I) (M := M) q
                (conjCoeff (I := I) (M := M) S ((T : Real) - t)) v)) := by
  dsimp only
  obtain ⟨tau, htau, htau1, C2, C1, hA2, hC2, hA1, hC1, u,
      force, _hu, _hforce, htrace, hderiv, hgraph, hfield2, hfield1⟩ :=
    exists_strong_conjugate_heat_solution (I := I) (M := M) S hS T u0
  let U2 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (0 + 2)) tau :=
    maximalRegularityDuhamelSolutionField (I := I) (M := M)
      0 htau u0 force
  let U1 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 (0 + 1)) tau :=
    maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
      0 htau u0 force
  let base : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 0) tau :=
    timeScaleLaplacian (I := I) (M := M) 0 U2
  let rhs2 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 0) tau :=
    timeOp (fun t => conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T t)
      hA2 C2 hC2 U2
  let rhs1 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (S.metric (T : Real)) 0 0 0) tau :=
    timeOp (fun t => conjugateHeatPotentialCoefficient (I := I) (M := M) S T t)
      hA1 C1 hC1 U1
  have hderiv' : u.deriv = base + (rhs2 + rhs1) := by
    simpa only [timeH1.timeDeriv_apply, base, rhs2, rhs1, U2, U1] using hderiv
  have hdu : u.deriv =ᵐ[timeMeasure tau] fun t =>
      tensorScaleLaplacian (I := I) (M := M) 0 (U2 t) +
        (conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T t (U2 t) +
          conjugateHeatPotentialCoefficient (I := I) (M := M) S T t (U1 t)) := by
    rw [hderiv']
    filter_upwards [Lp.coeFn_add base (rhs2 + rhs1),
      Lp.coeFn_add rhs2 rhs1,
      timeScaleLaplacian_coeFn (I := I) (M := M) (τ := 0) U2,
      timeOp_apply_ae (fun t => conjugateHeatLaplacianDifferenceCoefficient (I := I) (M := M) S T t)
        hA2 C2 hC2 U2,
      timeOp_apply_ae (fun t => conjugateHeatPotentialCoefficient (I := I) (M := M) S T t)
        hA1 C1 hC1 U1] with t houter hinner hbase h2 h1
    change (base t : _) = _ at hbase
    change (rhs2 t : _) = _ at h2
    change (rhs1 t : _) = _ at h1
    rw [houter, Pi.add_apply, hbase, hinner, Pi.add_apply, h2, h1]
  refine ⟨tau, htau, htau1, u, force, htrace, ?_⟩
  filter_upwards [u.ae_hasDerivWithinAt_toFun, hdu, hgraph,
    hfield2, hfield1] with t htder htdu htgraph htfield2 htfield1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [U2] using htfield2
  · simpa only [U1] using htfield1
  · intro w
    let J := Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        (S.metric (T : Real)) 0 0)
    let test : Analysis.Integration.L2.Hilbert.TensorL2 0 0 (S.metric (T : Real)) :=
      SmoothCcTensor.toL2
        (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)
    let L : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 0 →L[Real] Real :=
      ((innerSL Real).flip test).comp
        J.toLinearIsometry.toContinuousLinearMap
    let V2 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 2 :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := S.metric (T : Real)) (r := 0) (s := 0)
        (show (2 : Real) ≤ 0 + 2 by norm_num) (U2 t)
    have hJ_apply (v : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 0) :
        J.toLinearIsometry.toContinuousLinearMap v = J v := rfl
    have hL_apply (v : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 0) :
        L v = inner Real (J v) test := by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, hJ_apply]
    refine ⟨?_, ?_⟩
    · have hsder : HasDerivWithinAt (fun s => L (u.toFun s))
          (L (u.deriv t)) (Set.Icc 0 tau) t :=
        L.hasFDerivAt.comp_hasDerivWithinAt t htder
      simpa only [hL_apply, J, test] using hsder
    · have hres :
          u.deriv t - tensorScaleLaplacian (I := I) (M := M) 0 (U2 t) -
              conjugateHeatPotentialCoefficient (I := I) (M := M) S T t (U1 t) =
            lapDiff (I := I) (M := M) S.metric T t V2 := by
        rw [htdu]
        change _ + (lapDiff (I := I) (M := M) S.metric T t V2 + _) -
            _ - _ = _
        abel
      rw [hres]
      simpa only [V2, U2] using
        (lapDiff_pairing_mem_closure (I := I) (M := M) S.metric T t V2 w
          (htgraph V2))
  · intro v
    let V1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
        (S.metric (T : Real)) 0 0 1 :=
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := S.metric (T : Real)) (r := 0) (s := 0)
        (show (1 : Real) ≤ 0 + 1 by norm_num) (U1 t)
    simpa only [conjugateHeatPotentialCoefficient, conjugateHeatPotentialOperator, ContinuousLinearMap.comp_apply, V1, U1] using
      (scalarPotH0_inner_eq_smoothCore (I := I) (M := M)
        (S.metric (T : Real))
        (conjCoeff (I := I) (M := M) S ((T : Real) - t)) V1 v)

end DifferentialGeometry.RicciFlow.Entropy

end
