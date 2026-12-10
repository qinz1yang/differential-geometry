module

public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Exponential
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count
public import DifferentialGeometry.Geometry.Exponential.MinimizingDomain.CompactBall
public import DifferentialGeometry.Geometry.Exponential.MinimizingDomain.Injectivity
public import DifferentialGeometry.Geometry.Exponential.MinimizingDomain.Measure
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Integration
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Group.Arithmetic
import all Mathlib.MeasureTheory.MeasurableSpace.Instances
import all Mathlib.MeasureTheory.Measure.AEMeasurable
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

section
noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop

open DifferentialGeometry.Geometry.Exponential.MinimizingDomain DifferentialGeometry.Geometry.Exponential.NormalCoordinates DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

local instance CompactBall.tangentSpaceNormedAddCommGroup
    (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TangentSpace I y) x

local instance CompactBall.tangentSpaceInnerProductSpace
    (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
  Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x

private local instance segmentPolarTangentSpaceNormedSpace
    (x : M) : NormedSpace ℝ (TangentSpace I x) := inferInstance

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_eq_lintegral_paramDensity_expMap
    [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (R : ℝ)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R))) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {q : M | riemannianEDist I p q < ENNReal.ofReal R} =
      ∫⁻ v in extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R,
        ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (I := I) g
          (fun v : E => Exponential.expMap (I := I) g p (show TangentSpace I p from v)) v)
        ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := by
  let B : Set M := {q : M | riemannianEDist I p q < ENNReal.ofReal R}
  let K : Set E := extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R
  let L : Set E := minimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R
  let F : E → M := fun v => Exponential.expMap (I := I) g p (show TangentSpace I p from v)
  let U : Set E := Exponential.expDomain (I := I) g p
  let D : E → ENNReal := fun v => ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (I := I) g F v)
  have hL : MeasurableSet L :=
    (measurableSet_minimizingDomain (I := I) g p).inter
      (Segment.Domain.measurableSet_gBall (I := I) g p R)
  have hK : MeasurableSet K :=
    (measurableSet_extendibleMinimizingDomain (I := I) g hEnorm p).inter
      (Segment.Domain.measurableSet_gBall (I := I) g p R)
  have hLU : L ⊆ U := fun _ hv => Basic.minimizingDomain_subset_expDomain (I := I) g p hv.1
  have hKL : K ⊆ L := fun _ hv =>
    ⟨Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hv.1, hv.2⟩
  have hdiff : (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (L \ K) = 0 := by
    let _ : Measure.IsAddHaarMeasure (Analysis.Integration.Measure.Chart.modelHaar (E := E)) :=
      isAddHaarMeasure_basis_addHaar
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
    apply measure_mono_null ?_
      (measure_minimizingDomain_sdiff_extendibleMinimizingDomain
        (I := I) g p (Analysis.Integration.Measure.Chart.modelHaar (E := E)))
    rintro v ⟨hvL, hvK⟩
    exact ⟨hvL.1, fun hvext => hvK ⟨hvext, hvL.2⟩⟩
  have hae : L =ᵐ[Analysis.Integration.Measure.Chart.modelHaar (E := E)] K := by
    rw [ae_eq_set]
    refine ⟨hdiff, ?_⟩
    rw [sdiff_eq_empty.mpr hKL, measure_empty]
  have hF : ContMDiffOn 𝓘(ℝ, E) I 1 F U :=
    (Exponential.Smoothness.contMDiffOn_expMap (I := I) g p).of_le (by norm_num)
  have hU : IsOpen U := Exponential.Smoothness.isOpen_expDomain (I := I) g p
  have hFL : F '' L = B := image_expMap_minimizingDomain_inter_gBall (I := I)
    g hEnorm p R hcpt
  have hB : MeasurableSet B := by
    change MeasurableSet {q : M | riemannianEDist I p q < ENNReal.ofReal R}
    have hdist : Continuous (fun q : M => riemannianEDist I p q) :=
      (Exponential.continuous_riemannianEDist_to (I := I) p).congr
        (fun _ => Manifold.riemannianEDist_comm)
    exact (isOpen_lt hdist continuous_const).measurableSet
  have hupper : riemannianVolumeMeasure (I := I) (M := M) g B ≤
      ∫⁻ v in K, D v ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := by
    calc
      riemannianVolumeMeasure (I := I) (M := M) g B =
          riemannianVolumeMeasure (I := I) (M := M) g (F '' L) := by rw [hFL]
      _ ≤ ∫⁻ v in L, D v ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) :=
        Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_le (I := I) g hU hL hLU hF (hFL.symm ▸ hB)
      _ = ∫⁻ v in K, D v ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := setLIntegral_congr hae
  have hFK : riemannianVolumeMeasure (I := I) (M := M) g (F '' K) =
      ∫⁻ v in K, D v ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) :=
    Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_eq (I := I) g hU hK (hKL.trans hLU) hF
      ((injOn_expMap_extendibleMinimizingDomain (I := I) g hEnorm p).mono inter_subset_left)
  apply le_antisymm hupper
  calc
    ∫⁻ v in K, D v ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) =
        riemannianVolumeMeasure (I := I) (M := M) g (F '' K) := hFK.symm
    _ ≤ riemannianVolumeMeasure (I := I) (M := M) g B :=
      measure_mono (hFL ▸ image_mono hKL)

theorem riemannianVolumeMeasure_ball_eq_lintegral_curveDensity_euclideanNormalFrame
    [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (R : ℝ)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R))) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {q : M | riemannianEDist I p q < ENNReal.ofReal R} =
      ∫⁻ w in (Exponential.NormalCoordinates.euclideanNormalFrame (I := I) g p) ⁻¹'
          (show Set E from extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R),
        ENNReal.ofReal (Variation.Jacobi.Gram.curveDensity (I := I) g
          (Exponential.radialCurve (I := I) g p (Exponential.NormalCoordinates.euclideanNormalFrame (I := I) g p w))
          (fun i => Exponential.Variation.radialJacobiField (I := I) g p
            (Exponential.NormalCoordinates.euclideanNormalFrame (I := I) g p w)
            (Exponential.NormalCoordinates.normalBasis (I := I) g p i)) 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  rw [riemannianVolumeMeasure_ball_eq_lintegral_paramDensity_expMap g hEnorm p R hcpt]
  apply lintegral_paramDensity_expMap_eq_lintegral_curveDensity_euclideanNormalFrame
  · exact (measurableSet_extendibleMinimizingDomain (I := I) g hEnorm p).inter
      (Segment.Domain.measurableSet_gBall (I := I) g p R)
  · intro v hv
    exact Basic.minimizingDomain_subset_expDomain (I := I) g p
      (Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hv.1)

local notation "F₀seg" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem riemannianVolumeMeasure_ball_eq_lintegral_polar_euclideanNormalFrame
    [Nontrivial E] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {t A : ℝ} (htA : t ≤ A)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal A))) :
    let L : F₀seg → E := fun w => euclideanNormalFrame (I := I) g p w
    let D : F₀seg → ℝ≥0∞ := fun w => ENNReal.ofReal
      (curveDensity (I := I) g (Exponential.radialCurve (I := I) g p (L w))
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p (L w) (normalBasis (I := I) g p i)) 1)
    let T : Set F₀seg := L ⁻¹'
      (extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p A)
    riemannianVolumeMeasure (I := I) (M := M) g
        {q : M | riemannianEDist I p q < ENNReal.ofReal t} =
      ∫⁻ u : Metric.sphere (0 : F₀seg) 1,
        ∫⁻ r : Ioi (0 : ℝ) in {r : Ioi (0 : ℝ) | r.1 < t},
          T.indicator D (r.1 • u.1)
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)
        ∂(volume : Measure F₀seg).toSphere := by
  let L : F₀seg → E := fun w => euclideanNormalFrame (I := I) g p w
  let D : F₀seg → ℝ≥0∞ := fun w => ENNReal.ofReal
    (curveDensity (I := I) g (Exponential.radialCurve (I := I) g p (L w))
      (fun i => Exponential.Variation.radialJacobiField (I := I) g p (L w) (normalBasis (I := I) g p i)) 1)
  let T : Set F₀seg := L ⁻¹'
    (extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p A)
  have hL : Continuous L := (euclideanNormalFrame (I := I) g p).continuous
  have hT : MeasurableSet T :=
    ((measurableSet_extendibleMinimizingDomain (I := I) g hEnorm p).inter
      (Segment.Domain.measurableSet_gBall (I := I) g p A)).preimage hL.measurable
  have hTD : MapsTo L T (Exponential.expDomain (I := I) g p) := by
    intro w hw
    exact Basic.minimizingDomain_subset_expDomain (I := I) g p
      (Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hw.1)
  have hD : AEMeasurable D ((volume : Measure F₀seg).restrict (T ∩ Metric.ball 0 t)) := by
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    exact (((Exponential.continuousOn_curveDensity_radialJacobiField_basis (I := I) g p
      (normalBasis (I := I) g p)).comp hL.continuousOn hTD).mono
        inter_subset_left).aemeasurable (hT.inter measurableSet_ball)
  have hball (r : ℝ) : L ⁻¹' (show Set E from Segment.Domain.gBall (I := I) g p r) =
      Metric.ball (0 : F₀seg) r := by
    ext w
    change Real.sqrt (g.inner p (euclideanNormalFrame (I := I) g p w)
      (euclideanNormalFrame (I := I) g p w)) < r ↔ dist w 0 < r
    rw [euclideanNormalFrame_sqrt, dist_zero_right]
  have hpre : L ⁻¹' (extendibleMinimizingDomain (I := I) g p ∩
      (show Set E from Segment.Domain.gBall (I := I) g p t)) = T ∩ Metric.ball (0 : F₀seg) t := by
    change (L ⁻¹' extendibleMinimizingDomain (I := I) g p) ∩
      (L ⁻¹' (show Set E from Segment.Domain.gBall (I := I) g p t)) =
        ((L ⁻¹' extendibleMinimizingDomain (I := I) g p) ∩
          (L ⁻¹' (show Set E from Segment.Domain.gBall (I := I) g p A))) ∩ Metric.ball (0 : F₀seg) t
    rw [hball t, hball A, inter_assoc,
      inter_eq_right.mpr (_root_.Metric.ball_subset_ball htA)]
  have hcptt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal t)) := by
    let : TopologicalSpace M := PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    exact hcpt.of_isClosed_subset Metric.isClosed_closedEBall
      (Metric.closedEBall_subset_closedEBall (ENNReal.ofReal_mono htA))
  have hdim : Module.finrank ℝ F₀seg = Module.finrank ℝ E := by simp
  let _ : Nontrivial F₀seg :=
    Module.nontrivial_of_finrank_pos (hdim.symm ▸ Module.finrank_pos (R := ℝ) (M := E))
  change riemannianVolumeMeasure (I := I) (M := M) g
    {q : M | riemannianEDist I p q < ENNReal.ofReal t} = _
  calc
    _ = ∫⁻ w in L ⁻¹' (extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from Segment.Domain.gBall (I := I) g p t)), D w ∂(volume : Measure F₀seg) :=
      riemannianVolumeMeasure_ball_eq_lintegral_curveDensity_euclideanNormalFrame
        (I := I) g hEnorm p t hcptt
    _ = ∫⁻ w in T ∩ Metric.ball (0 : F₀seg) t, D w ∂(volume : Measure F₀seg) := by rw [hpre]
    _ = _ := by
      simpa only [hdim] using
        setLIntegral_inter_ball_polar (volume : Measure F₀seg) T hT t D hD

end DifferentialGeometry.Geometry.Comparison.Volume.Bishop
end


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential.MinimizingDomain
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [local instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local instance CompactBall.BishopCompactBall.tangentSpaceNormedAddCommGroup
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TangentSpace I y) x

local instance CompactBall.BishopCompactBall.tangentSpaceInnerProductSpace
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
  Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x

private local instance tangentSpaceNormedSpace
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : NormedSpace ℝ (TangentSpace I x) := inferInstance

local notation "F₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
private lemma antitoneOn_radial_density_ratio_of_minimizing_endpoint
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : E) (q L : ℝ)
    (hq : 0 ≤ q) (hL : 0 < L)
    (hunit : g.inner p u u = 1)
    (hraw : L • u ∈ minimizingDomain (I := I) g p)
    (v : Fin (Module.finrank ℝ E - 1) → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (Exponential.radialCurve (I := I) g p u t)
            (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
            (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p u t)
          (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)
          (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p u) t)) :
    AntitoneOn
      (fun t => curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
          (fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)) t /
        HyperbolicModel.hyperbolicDensity q (Module.finrank ℝ E - 1) t)
      (Ioo (0 : ℝ) L) := by
  have hLdom : (show TangentSpace I p from L • u) ∈ Exponential.expDomain (I := I) g p :=
    Basic.minimizingDomain_subset_expDomain (I := I) g p hraw
  have hdom : ∀ t ∈ Icc (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ Exponential.expDomain (I := I) g p := by
    intro t ht
    have hfrac : t / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
    have hscale := Exponential.smul_mem_expDomain (I := I) (g := g) (p := p)
      (v := show TangentSpace I p from L • u) hLdom hfrac
    change (show TangentSpace I p from (t / L) • (L • u)) ∈
      Exponential.expDomain (I := I) g p at hscale
    simpa only [smul_smul, div_mul_cancel₀ t hL.ne', one_smul] using hscale
  have hinj (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) L) :
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun v : E => Exponential.expMap (I := I) g p (show TangentSpace I p from v)) (t • u)) := by
    have hfrac : t / L ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1.le hL.le, (div_lt_one hL).mpr ht.2⟩
    have h := Exponential.ConjugatePoint.injective_mfderiv_expMap_of_le_riemannianEDist (I := I) g hEnorm
      p (L • u) hLdom hraw.le hfrac
    have heq : ((t / L) • (L • u) : E) = t • u := by
      rw [smul_smul, div_mul_cancel₀ t hL.ne']
    exact (congrArg (fun x : E => Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => Exponential.expMap (I := I) g p (show TangentSpace I p from v)) x)) heq).mp h
  have hu : u ≠ 0 := by
    intro hzero
    have huT : (show TangentSpace I p from u) = 0 := by
      rw [hzero]
      rfl
    rw [huT, map_zero] at hunit
    norm_num at hunit
  have hsqrt : Real.sqrt (g.inner p u u) = 1 := by
    rw [hunit, Real.sqrt_one]
  simpa only [Fintype.card_fin, hsqrt, mul_one] using
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity
      (I := I) g p u hu v (by
        simpa only using!
          (Segment.Polar.linIndep_of_ortho (I := I) g p (fun i => show TangentSpace I p from v i) hON))
      hperp (Fintype.card_fin _)
      q L hq (fun t ht => hdom t ⟨ht.1.le, ht.2.le⟩) hinj hRic

omit [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private lemma euclideanNormalFrame_smul_mem_extendibleMinimizingDomain_inter_gBall_of_le
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (p : M) (A : ℝ)
    (u : Metric.sphere (0 : F₀) 1) {a b : Set.Ioi (0 : ℝ)}
    (hab : a ≤ b)
    (hb : (show E from euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1)) ∈
      extendibleMinimizingDomain (I := I) g p ∩ (show Set E from Segment.Domain.gBall (I := I) g p A)) :
    (show E from euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1)) ∈
      extendibleMinimizingDomain (I := I) g p ∩ (show Set E from Segment.Domain.gBall (I := I) g p A) := by
  let L : F₀ ≃L[ℝ] TangentSpace I p := euclideanNormalFrame (I := I) (E := E) g p
  let uT : E := show E from L u.1
  have hunorm : ‖u.1‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using u.2
  have hLa : (show E from L (a.1 • u.1)) = a.1 • uT := by
    exact L.map_smul a.1 u.1
  have hLb : (show E from L (b.1 • u.1)) = b.1 • uT := by
    exact L.map_smul b.1 u.1
  have hbInt : (show E from L (b.1 • u.1)) ∈ extendibleMinimizingDomain (I := I) g p := hb.1
  have hInt : (show E from L (a.1 • u.1)) ∈ extendibleMinimizingDomain (I := I) g p := by
    rw [hLa]
    exact Basic.smul_mem_extendibleMinimizingDomain_of_pos_of_le (I := I) g p a.2 hab (hLb ▸ hbInt)
  have hbA : b.1 < A := by
    have hbBall := hb.2
    change Real.sqrt (g.inner p
      (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))
      (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))) < A at hbBall
    simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg b.2.le,
      hunorm, mul_one] using hbBall
  refine ⟨?_, ?_⟩
  · exact hInt
  · change Real.sqrt (g.inner p
      (euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1))
      (euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1))) < A
    simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg a.2.le,
      hunorm, mul_one] using ((show a.1 ≤ b.1 from hab).trans_lt hbA)

theorem bishop_gromov_of_isCompact_closedEBall
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {q s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s ≤ R)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)))
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      riemannianEDist I p y < ENNReal.ofReal R →
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
            g.inner y v v ≤
          ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal R} *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal s} := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl h =>
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    have hdim : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hball {t : ℝ} (ht : 0 < t) :
        {y : M | riemannianEDist I p y < ENNReal.ofReal t} = {p} := by
      ext y
      constructor
      · intro hy
        obtain ⟨γ, hγ0, hγ1, hγsmooth, _⟩ := exists_lt_of_riemannianEDist_lt hy
        have hpy : p = y := by
          rw [← hγ0, ← hγ1]
          exact isPreconnected_Icc.constant hγsmooth.continuousOn (by simp) (by simp)
        exact hpy.symm
      · intro hy
        rw [mem_singleton_iff] at hy
        subst y
        change riemannianEDist I p p < ENNReal.ofReal t
        rw [riemannianEDist_self]
        exact ENNReal.ofReal_pos.mpr ht
    have hmodel (t : ℝ) : hyperbolicRadialVolume q 0 t = t := by
      simp [hyperbolicRadialVolume, HyperbolicModel.hyperbolicDensity]
    rw [hdim, Nat.zero_sub, hmodel, hmodel, hball hs, hball (hs.trans_le hsR)]
    rw [mul_comm (ENNReal.ofReal R)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_mono hsR)
  | inr h =>
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
    let d : ℕ := Module.finrank ℝ E - 1
    let A : ℝ := R
    let L : F₀ → E := fun w =>
      show E from euclideanNormalFrame (I := I) (E := E) g p w
    let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
      normalBasis (I := I) g p
    let Dn : F₀ → ℝ := fun w =>
      curveDensity (I := I) g
        (Exponential.radialCurve (I := I) g p
          (euclideanNormalFrame (I := I) (E := E) g p w))
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p
          (euclideanNormalFrame (I := I) (E := E) g p w)
          (normalBasis (I := I) g p i)) 1
    let T : Set F₀ := L ⁻¹' (extendibleMinimizingDomain (I := I) g p ∩
      (show Set E from Segment.Domain.gBall (I := I) g p A))
    let S : Metric.sphere (0 : F₀) 1 → Set (Set.Ioi (0 : ℝ)) := fun u =>
      {r | r.1 • u.1 ∈ T}
    let F : Metric.sphere (0 : F₀) 1 → Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun u =>
      (S u).indicator fun r => ENNReal.ofReal (Dn (r.1 • u.1))
    let G : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun r =>
      ENNReal.ofReal (HyperbolicModel.hyperbolicDensity (q * r.1) d 1)
    have hR : 0 < R := hs.trans_le hsR
    have hsA : s ≤ A := hsR
    have hK : MeasurableSet (extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from Segment.Domain.gBall (I := I) g p A)) :=
      ((measurableSet_extendibleMinimizingDomain (I := I) g hEnorm p).inter
        (Segment.Domain.measurableSet_gBall (I := I) g p A))
    have hL : Continuous L :=
      (euclideanNormalFrame (I := I) (E := E) g p).continuous
    have hT : MeasurableSet T := hK.preimage hL.measurable
    have hTdom : ∀ w ∈ T,
        euclideanNormalFrame (I := I) (E := E) g p w ∈ Exponential.expDomain (I := I) g p := by
      intro w hw
      change L w ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from Segment.Domain.gBall (I := I) g p A) at hw
      exact Basic.minimizingDomain_subset_expDomain (I := I) g p
        (Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hw.1)
    have hDn_cont : ContinuousOn Dn T := by
      exact (Exponential.continuousOn_curveDensity_radialJacobiField_basis (I := I) g p
        (normalBasis (I := I) g p)).comp
          (euclideanNormalFrame (I := I) g p).continuous.continuousOn hTdom
    have hDn_nonneg (w : F₀) : 0 ≤ Dn w := by
      simp only [Dn, curveDensity]
      exact Real.sqrt_nonneg _
    have hS_meas (u : Metric.sphere (0 : F₀) 1) : MeasurableSet (S u) :=
      hT.preimage (continuous_subtype_val.smul continuous_const).measurable
    have hF_meas (u : Metric.sphere (0 : F₀) 1) :
        AEMeasurable (F u) (Measure.volumeIoiPow d) := by
      apply (aemeasurable_indicator_iff (hS_meas u)).mpr
      apply ENNReal.measurable_ofReal.comp_aemeasurable
      have hDnS : ContinuousOn (fun r : Set.Ioi (0 : ℝ) => Dn (r.1 • u.1)) (S u) :=
        hDn_cont.comp (continuous_subtype_val.smul continuous_const).continuousOn
          (fun r hr => hr)
      exact hDnS.aemeasurable (hS_meas u)
    have hG_meas : Measurable G := by
      have hscale (r : Set.Ioi (0 : ℝ)) :
          HyperbolicModel.hyperbolicDensity (q * r.1) d 1 =
            HyperbolicModel.hyperbolicDensity q d r.1 / r.1 ^ d := by
        apply (eq_div_iff (pow_ne_zero d r.2.ne')).2
        simpa only [mul_one, mul_comm] using
          hyperbolicDens_scale q r.1 d 1 r.2.ne'
      rw [show G = fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (HyperbolicModel.hyperbolicDensity q d r.1 / r.1 ^ d) by
        funext r
        change ENNReal.ofReal (HyperbolicModel.hyperbolicDensity (q * r.1) d 1) =
          ENNReal.ofReal (HyperbolicModel.hyperbolicDensity q d r.1 / r.1 ^ d)
        rw [hscale r]]
      exact ENNReal.measurable_ofReal.comp
        (((hyperbolicDen_continuous q d).measurable.comp measurable_subtype_coe).div
          (measurable_subtype_coe.pow_const d))
    have hS_down (u : Metric.sphere (0 : F₀) 1)
        {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) (hb : b ∈ S u) : a ∈ S u := by
      change L (b.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from Segment.Domain.gBall (I := I) g p A) at hb
      change L (a.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from Segment.Domain.gBall (I := I) g p A)
      simpa only [L] using euclideanNormalFrame_smul_mem_extendibleMinimizingDomain_inter_gBall_of_le (I := I) g p A u hab hb
    have hu_inner (u : Metric.sphere (0 : F₀) 1) :
        g.inner p (L u.1) (L u.1) = 1 := by
      have hunorm : ‖u.1‖ = 1 := by
        simpa only [mem_sphere_zero_iff_norm] using u.2
      dsimp only [L]
      rw [euclideanNormalFrame_inner, real_inner_self_eq_norm_sq, hunorm, one_pow]
    have hsingle (r : Set.Ioi (0 : ℝ)) :
        Measure.volumeIoiPow d ({r} : Set (Set.Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow]
      apply withDensity_absolutelyContinuous
      rw [comap_subtype_coe_apply measurableSet_Ioi]
      exact ((show ({r} : Set (Set.Ioi (0 : ℝ))).Subsingleton from
        Set.subsingleton_singleton).image ((↑) : Set.Ioi (0 : ℝ) → ℝ)).measure_zero volume
    have hIio (r : Set.Ioi (0 : ℝ)) :
        Set.Iio r =ᵐ[Measure.volumeIoiPow d] Set.Iic r := Iio_ae_eq_Iic' (hsingle r)
    have hmodel {t : ℝ} (ht : 0 < t) :
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d) =
          ENNReal.ofReal (hyperbolicRadialVolume q d t) := by
      calc
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d) =
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d := setLIntegral_congr (hIio ⟨t, ht⟩).symm
        _ = ∫⁻ r : Set.Ioi (0 : ℝ),
            (Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ))).indicator G r ∂Measure.volumeIoiPow d :=
          (lintegral_indicator measurableSet_Iio G).symm
        _ = ENNReal.ofReal (hyperbolicRadialVolume q d t) := by
          simpa only [G] using
            lintegral_hyperbolicDensity_eq_hyperbolicRadialVolume q hq d ht
    have hpolar {t : ℝ} (ht : 0 < t) (htA : t ≤ A) :
        riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal t} =
          ∫⁻ u : Metric.sphere (0 : F₀) 1,
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), F u r
              ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere := by
      calc
        _ = ∫⁻ u : Metric.sphere (0 : F₀) 1,
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ)),
              T.indicator (fun w => ENNReal.ofReal (Dn w)) (r.1 • u.1)
              ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere :=
          riemannianVolumeMeasure_ball_eq_lintegral_polar_euclideanNormalFrame
            (I := I) g hEnorm p htA hcpt
        _ = _ := by
          apply lintegral_congr
          intro u
          rw [setLIntegral_congr (hIio ⟨t, ht⟩)]
          apply lintegral_congr
          intro r
          by_cases hr : r.1 • u.1 ∈ T <;>
            simp only [F, S, Set.indicator, Set.mem_ofPred_eq, hr, ↓reduceIte]
    have hcross (u : Metric.sphere (0 : F₀) 1)
        {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
        F u b * G a ≤ F u a * G b := by
      by_cases hbS : b ∈ S u
      · have haS : a ∈ S u := hS_down u hab hbS
        have hbS' := hbS
        change L (b.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
          (show Set E from Segment.Domain.gBall (I := I) g p A) at hbS'
        have hbA : b.1 < A := by
          have hbBall := hbS'.2
          change Real.sqrt (g.inner p
            (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))
            (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))) < A at hbBall
          have hunorm : ‖u.1‖ = 1 := by
            simpa only [mem_sphere_zero_iff_norm] using u.2
          simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg b.2.le,
            hunorm, mul_one] using hbBall
        let uT : E := L u.1
        have huT_one : g.inner p uT uT = 1 := by
          simpa only [uT] using hu_inner u
        have huT_pos : 0 < g.inner p uT uT := by
          simpa only [huT_one] using one_pos
        have hrawIntB : b.1 • uT ∈ extendibleMinimizingDomain (I := I) g p := by
          have hLb : L (b.1 • u.1) = b.1 • uT := by
            exact (euclideanNormalFrame (I := I) (E := E) g p).map_smul b.1 u.1
          rw [← hLb]
          exact hbS'.1
        obtain ⟨c, hc, hcraw⟩ := hrawIntB
        have hc0 : 0 < c := one_pos.trans hc
        have hcb : b.1 < c * b.1 := lt_mul_of_one_lt_left b.2 hc
        let ell : ℝ := min ((c * b.1 + b.1) / 2) A
        have hbell : b.1 < ell := by
          apply lt_min
          · apply (lt_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
            rw [mul_two]
            exact add_lt_add_left hcb b.1
          · exact hbA
        have hellpos : 0 < ell := b.2.trans hbell
        have hellA : ell ≤ A := min_le_right _ _
        have hellcb : ell < c * b.1 := by
          calc
            ell ≤ (c * b.1 + b.1) / 2 := min_le_left _ _
            _ < c * b.1 := by
              apply (div_lt_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
              rw [mul_two]
              exact add_lt_add_right hcb (c * b.1)
        have hrawIntL : ell • uT ∈ extendibleMinimizingDomain (I := I) g p := by
          refine ⟨c * b.1 / ell, (lt_div_iff₀ hellpos).mpr (by
            simpa only [one_mul] using hellcb), ?_⟩
          simpa only [smul_smul, div_mul_cancel₀ (c * b.1) hellpos.ne'] using hcraw
        have hrawL : ell • uT ∈ minimizingDomain (I := I) g p :=
          Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hrawIntL
        have hdomB : ∀ t ∈ Set.Icc (0 : ℝ) b.1,
            (show TangentSpace I p from t • uT) ∈ Exponential.expDomain (I := I) g p := by
          intro t ht
          have hfrac : t / ell ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hellpos.le, (div_le_one hellpos).mpr (ht.2.trans hbell.le)⟩
          have hscale := Exponential.smul_mem_expDomain (I := I) (g := g) (p := p)
            (v := show TangentSpace I p from ell • uT)
            (Basic.minimizingDomain_subset_expDomain (I := I) g p hrawL) hfrac
          change (show TangentSpace I p from (t / ell) • (ell • uT)) ∈
            Exponential.expDomain (I := I) g p at hscale
          simpa only [smul_smul, div_mul_cancel₀ t hellpos.ne', one_smul] using hscale
        have hRicRay : ∀ t ∈ Set.Ioo (0 : ℝ) ell,
            -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
                g.inner (Exponential.radialCurve (I := I) g p uT t)
                  (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p uT) t)
                  (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p uT) t) ≤
              ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p uT t)
                (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p uT) t)
                (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p uT) t) := by
          intro t ht
          have hrawIntT : t • uT ∈ extendibleMinimizingDomain (I := I) g p :=
            Basic.smul_mem_extendibleMinimizingDomain_of_pos_of_le (I := I) g p ht.1 ht.2.le hrawIntL
          have hrawT := Basic.extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hrawIntT
          have hnormT : Real.sqrt (g.inner p (t • uT) (t • uT)) = t := by
            calc
              Real.sqrt (g.inner p (t • uT) (t • uT)) =
                  t * Real.sqrt (g.inner p uT uT) := by
                with_unfolding_all exact
                  Exponential.sqrt_gInner_smul_self (I := I) g p ht.1.le uT
              _ = t := by rw [huT_one, Real.sqrt_one, mul_one]
          have hball : riemannianEDist I p (Exponential.radialCurve (I := I) g p uT t) <
              ENNReal.ofReal R := by
            change ENNReal.ofReal (Real.sqrt (g.inner p (t • uT) (t • uT))) =
              riemannianEDist I p (Exponential.radialCurve (I := I) g p uT t) at hrawT
            rw [← hrawT, hnormT]
            exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (lt_of_lt_of_le ht.2 hellA)
          exact hRic _ _ hball
        obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p uT huT_pos
        have hperp : ∀ i, g.inner p uT (v i) = 0 := by
          intro i
          rw [g.symm p uT (v i)]
          exact hperp' i
        let Dt : ℝ → ℝ := fun t =>
          curveDensity (I := I) g (Exponential.radialCurve (I := I) g p uT)
            (fun i => Exponential.Variation.radialJacobiField (I := I) g p uT (v i)) t
        have hanti : AntitoneOn (fun t => Dt t / HyperbolicModel.hyperbolicDensity q d t)
            (Set.Ioo (0 : ℝ) ell) := by
          simpa only [Dt, d, huT_one, Real.sqrt_one, mul_one] using
            antitoneOn_radial_density_ratio_of_minimizing_endpoint (I := I) g hEnorm p uT q ell hq hellpos huT_one hrawL
              v hON hperp hRicRay
        have haWin : a.1 ∈ Set.Ioo (0 : ℝ) ell :=
          ⟨a.2, (show a.1 ≤ b.1 from hab).trans_lt hbell⟩
        have hbWin : b.1 ∈ Set.Ioo (0 : ℝ) ell := ⟨b.2, hbell⟩
        have hratio := hanti haWin hbWin hab
        have hHa : 0 < HyperbolicModel.hyperbolicDensity q d a.1 := hyperbolicDensity_pos hq a.2
        have hHb : 0 < HyperbolicModel.hyperbolicDensity q d b.1 := hyperbolicDensity_pos hq b.2
        have htrans : Dt b.1 * HyperbolicModel.hyperbolicDensity q d a.1 ≤
            Dt a.1 * HyperbolicModel.hyperbolicDensity q d b.1 :=
          (div_le_div_iff₀ hHb hHa).1 hratio
        have hdomA : ∀ t ∈ Set.Icc (0 : ℝ) a.1,
            (show TangentSpace I p from t • uT) ∈ Exponential.expDomain (I := I) g p :=
          fun t ht => hdomB t ⟨ht.1, ht.2.trans hab⟩
        let C : ℝ := |(chartModelBasis E).det B|
        let N : ℝ := Analysis.Integration.Measure.Parametric.paramDensity (I := I) g
          (fun x : E => Exponential.expMap (I := I) g p (show TangentSpace I p from x)) 0
        have hCN : 0 ≤ C * N := by
          dsimp only [C, N]
          exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        have hscale (r : ℝ) (hr : 0 < r)
            (hdom : ∀ t ∈ Set.Icc (0 : ℝ) r,
              (show TangentSpace I p from t • uT) ∈ Exponential.expDomain (I := I) g p) :
            r ^ d * Dn (r • u.1) = (C * N) * Dt r := by
          have hLr : L (r • u.1) = r • uT := by
            exact (euclideanNormalFrame (I := I) (E := E) g p).map_smul r u.1
          have hDn : Dn (r • u.1) = C *
              curveDensity (I := I) g (Exponential.radialCurve (I := I) g p (r • uT))
                (fun i => Exponential.Variation.radialJacobiField (I := I) g p (r • uT)
                  (chartModelBasis E i)) 1 := by
            dsimp only [Dn]
            have hNr : euclideanNormalFrame (I := I) (E := E) g p (r • u.1) =
                (show TangentSpace I p from r • uT) := by
              with_unfolding_all exact
                (euclideanNormalFrame (I := I) (E := E) g p).map_smul r u.1
            rw [hNr]
            have hbasis := Exponential.curveDensity_radialJacobiField_basis
              (I := I) g p (r • uT)
              (hdom r ⟨hr.le, le_rfl⟩) (chartModelBasis E) B
            have hBval (i : Fin (Module.finrank ℝ E)) :
                normalBasis (I := I) g p i =
                  (show TangentSpace I p from B i) := by
              with_unfolding_all rfl
            simpa only [hBval, B, C] using hbasis
          have hrdom := hdom r ⟨hr.le, le_rfl⟩
          have hfac := Exponential.paramDensity_expMap_smul_mul_pow_of_orthonormal
            (I := I) g p uT v hON hperp r hrdom
          rw [Exponential.paramDensity_expMap_eq_curveDensity (I := I) g p (r • uT) hrdom,
            abs_of_pos hr] at hfac
          calc
            r ^ d * Dn (r • u.1) = C *
                (curveDensity (I := I) g (Exponential.radialCurve (I := I) g p (r • uT))
                  (fun i => Exponential.Variation.radialJacobiField (I := I) g p (r • uT)
                    (chartModelBasis E i)) 1 * r ^ d) := by rw [hDn]; ac_rfl
            _ = C * (N * Dt r) := by simpa only [N] using congrArg (fun z => C * z) hfac
            _ = (C * N) * Dt r := by ac_rfl
        have hSa := hscale a.1 a.2 hdomA
        have hSb := hscale b.1 b.2 hdomB
        have hGa : a.1 ^ d * HyperbolicModel.hyperbolicDensity (q * a.1) d 1 =
            HyperbolicModel.hyperbolicDensity q d a.1 := by
          simpa only [mul_one] using hyperbolicDens_scale q a.1 d 1 a.2.ne'
        have hGb : b.1 ^ d * HyperbolicModel.hyperbolicDensity (q * b.1) d 1 =
            HyperbolicModel.hyperbolicDensity q d b.1 := by
          simpa only [mul_one] using hyperbolicDens_scale q b.1 d 1 b.2.ne'
        have hpowa : 0 < a.1 ^ d := pow_pos a.2 d
        have hpowb : 0 < b.1 ^ d := pow_pos b.2 d
        have hreal : Dn (b.1 • u.1) * HyperbolicModel.hyperbolicDensity (q * a.1) d 1 ≤
            Dn (a.1 • u.1) * HyperbolicModel.hyperbolicDensity (q * b.1) d 1 := by
          apply (mul_le_mul_iff_right₀ (mul_pos hpowa hpowb)).mp
          calc
            (a.1 ^ d * b.1 ^ d) *
                (Dn (b.1 • u.1) * HyperbolicModel.hyperbolicDensity (q * a.1) d 1) =
                (b.1 ^ d * Dn (b.1 • u.1)) *
                  (a.1 ^ d * HyperbolicModel.hyperbolicDensity (q * a.1) d 1) := by ac_rfl
            _ = (C * N) * (Dt b.1 * HyperbolicModel.hyperbolicDensity q d a.1) := by
              rw [hSb, hGa]
              ac_rfl
            _ ≤ (C * N) * (Dt a.1 * HyperbolicModel.hyperbolicDensity q d b.1) :=
              mul_le_mul_of_nonneg_left htrans hCN
            _ = (a.1 ^ d * Dn (a.1 • u.1)) *
                (b.1 ^ d * HyperbolicModel.hyperbolicDensity (q * b.1) d 1) := by
              rw [hSa, hGb]
              ac_rfl
            _ = (a.1 ^ d * b.1 ^ d) *
                (Dn (a.1 • u.1) * HyperbolicModel.hyperbolicDensity (q * b.1) d 1) := by ac_rfl
        simp only [F, G, Set.indicator_of_mem hbS, Set.indicator_of_mem haS]
        rw [← ENNReal.ofReal_mul (hDn_nonneg (b.1 • u.1)),
          ← ENNReal.ofReal_mul (hDn_nonneg (a.1 • u.1))]
        exact ENNReal.ofReal_le_ofReal hreal
      · simp only [F, Set.indicator_of_notMem hbS, zero_mul, zero_le]
    have hdir (u : Metric.sphere (0 : F₀) 1) :
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), F u r
            ∂Measure.volumeIoiPow d) * ENNReal.ofReal (hyperbolicRadialVolume q d s) ≤
          (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
            ∂Measure.volumeIoiPow d) * ENNReal.ofReal (hyperbolicRadialVolume q d R) := by
      have h := MeasureTheory.setLIntegral_Iic_mul_setLIntegral_Iic_le
        (μ := Measure.volumeIoiPow d) (f := F u) (g := G)
        (hF_meas u).restrict hG_meas.aemeasurable.restrict
        (fun {_a _b} hab _ => hcross u hab)
        (show (⟨s, hs⟩ : Set.Ioi (0 : ℝ)) ≤ ⟨R, hR⟩ from hsR)
      rw [hmodel hs, hmodel hR] at h
      exact h
    rw [show Module.finrank ℝ E - 1 = d by rfl]
    rw [hpolar hR le_rfl, hpolar hs hsA]
    rw [mul_comm (ENNReal.ofReal (hyperbolicRadialVolume q d R))
      (∫⁻ u : Metric.sphere (0 : F₀) 1,
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere)]
    rw [← lintegral_mul_const' (ENNReal.ofReal (hyperbolicRadialVolume q d s))
      (fun u : Metric.sphere (0 : F₀) 1 =>
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d) ENNReal.ofReal_ne_top]
    rw [← lintegral_mul_const' (ENNReal.ofReal (hyperbolicRadialVolume q d R))
      (fun u : Metric.sphere (0 : F₀) 1 =>
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d) ENNReal.ofReal_ne_top]
    exact lintegral_mono hdir

section Absolute

omit [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem normal_basis_density_le
    [(y : M) → ENorm (TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ Exponential.expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      riemannianEDist I p (Exponential.expMap (I := I) g p (show TangentSpace I p from x)))
    (q : ℝ) (hq : 0 ≤ q)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (Exponential.radialCurve (I := I) g p x t)
            (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p x) t)
            (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p x) t) ≤
        ricciTensor (I := I) g (Exponential.radialCurve (I := I) g p x t)
          (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p x) t)
          (Connection.ParallelTransport.curveVelocity (I := I) (Exponential.radialCurve (I := I) g p x) t)) :
    curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (normalBasis (I := I) g p i)) 1 ≤
      HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1) 1 := by
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := normalBasis (I := I) g p
  let C : ℝ := |(chartModelBasis E).det B|
  have hnormal0 : curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
    have hG : curveGram (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
      ext i j
      exact normalBasis_inner g p i j
    simp only [curveDensity, hG, Matrix.det_one, Real.sqrt_one]
  have hC : C * Analysis.Integration.Measure.Parametric.paramDensity (I := I) g
      (fun v : E => Exponential.expMap (I := I) g p (show TangentSpace I p from v)) 0 = 1 := by
    rw [Exponential.paramDensity_expMap_zero]
    have hchange := Variation.Jacobi.curveDensity_recomb (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from chartModelBasis E i)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0
      ((chartModelBasis E).toMatrix B) (fun i => by
        change B i = ∑ j, ((chartModelBasis E).toMatrix B) j i • chartModelBasis E j
        simpa only [Module.Basis.toMatrix_apply] using
          ((chartModelBasis E).sum_repr (B i)).symm)
    rw [hnormal0] at hchange
    exact hchange.symm
  have hbound := paramDensity_expMap_le_mul_hyperbolicDensity_of_le_riemannianEDist
    g hEnorm p x hx hmin q hq hRic
  change curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
    (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (B i)) 1 ≤ _
  rw [Exponential.curveDensity_radialJacobiField_basis g p x hx (chartModelBasis E) B,
    ← Exponential.paramDensity_expMap_eq_curveDensity g p x hx]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq
    (by rw [← mul_assoc, hC, one_mul])

omit [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
    [NeZero (Module.finrank ℝ E)]
    [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)))
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      riemannianEDist I p y < ENNReal.ofReal R →
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
          ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I p y < ENNReal.ofReal R} ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ) *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : F ≃L[ℝ] E := euclideanNormalFrame (I := I) g p
  let K : Set E := extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R
  let Dn : F → ℝ := fun w => curveDensity (I := I) g
    (Exponential.radialCurve (I := I) g p (L w))
    (fun i => Exponential.Variation.radialJacobiField (I := I) g p (L w) (normalBasis (I := I) g p i)) 1
  let Dh : F → ENNReal := fun w =>
    ENNReal.ofReal (HyperbolicModel.hyperbolicDensity (q * ‖w‖) (Module.finrank ℝ E - 1) 1)
  have hsqrt (w : F) : Real.sqrt (g.inner p (L w) (L w)) = ‖w‖ := by
    with_unfolding_all exact euclideanNormalFrame_sqrt g p w
  have hK : MeasurableSet K :=
    (measurableSet_extendibleMinimizingDomain g hEnorm p).inter
      (Segment.Domain.measurableSet_gBall g p R)
  have hpreK : MeasurableSet (L ⁻¹' K) := hK.preimage L.continuous.measurable
  have hball : L ⁻¹' K ⊆ Metric.ball (0 : F) R := by
    intro w hw
    have hb := hw.2
    change Real.sqrt (g.inner p (L w) (L w)) < R at hb
    simpa only [hsqrt, Metric.mem_ball, dist_zero_right] using hb
  have hpoint (w : F) (hw : w ∈ L ⁻¹' K) : ENNReal.ofReal (Dn w) ≤ Dh w := by
    have hmin := Basic.extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hw.1
    have hd := normal_basis_density_le g hEnorm p (L w)
      (Basic.minimizingDomain_subset_expDomain g p hmin) hmin.le q hq
      (fun t ht => hRic _ _ (by
        have hraw : (1 : ℝ) • L w ∈ extendibleMinimizingDomain (I := I) g p := by
          simpa only [one_smul] using hw.1
        have hrawt := Basic.smul_mem_extendibleMinimizingDomain_of_pos_of_le
          g p ht.1 ht.2.le hraw
        have hmint := Basic.extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hrawt
        change ENNReal.ofReal (Real.sqrt (g.inner p (t • L w) (t • L w))) =
          riemannianEDist I p (Exponential.radialCurve (I := I) g p (L w) t) at hmint
        rw [← hmint]
        apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
        have hscale : Real.sqrt (g.inner p (t • L w) (t • L w)) =
            t * Real.sqrt (g.inner p (L w) (L w)) := by
          with_unfolding_all exact Exponential.sqrt_gInner_smul_self g p ht.1.le (L w)
        rw [hscale]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le).trans_lt hw.2))
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hsqrt] using hd
  let _ : NeZero (Module.finrank ℝ F) := ⟨by simpa only [F, finrank_euclideanSpace, Fintype.card_fin] using
    (NeZero.ne (Module.finrank ℝ E))⟩
  calc
    _ = ∫⁻ w in L ⁻¹' K, ENNReal.ofReal (Dn w) ∂(volume : Measure F) :=
      riemannianVolumeMeasure_ball_eq_lintegral_curveDensity_euclideanNormalFrame
        g hEnorm p R hcpt
    _ ≤ ∫⁻ w in L ⁻¹' K, Dh w ∂(volume : Measure F) :=
      setLIntegral_mono' hpreK hpoint
    _ ≤ ∫⁻ w in Metric.ball (0 : F) R, Dh w ∂(volume : Measure F) :=
      lintegral_mono_set hball
    _ = _ := by
      simpa only [F, Dh, finrank_euclideanSpace, Fintype.card_fin] using hyperbolicBall_lintegral
        (E := F) q hq hR

end Absolute

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem volume_mul_pow_le_of_local_ricci_lower_bound
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (p : M) {q r R : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hcpt : IsCompact (riemannianClosedBallOf g p R))
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor g y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (2 ^ Module.finrank ℝ E *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
          R ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  have hR : 0 < R := hr.trans_le hrR
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcompact : IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
    convert hcpt using 1
    ext x
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
    rfl
  have hbg := bishop_gromov_of_isCompact_closedEBall g hEnorm p hq hr hrR hcompact
    (fun y v hy => hRic y hy v)
  let n := Module.finrank ℝ E
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hlow : (r / 2) ^ n ≤ hyperbolicRadialVolume q (n - 1) r := by
    simpa only [hn] using Segment.hyperbolicRadialVolume_ge (n - 1) hq hr
  have hupp : hyperbolicRadialVolume q (n - 1) R ≤
      R ^ n * Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) := by
    simpa only [hn] using Segment.hyperbolicRadialVolume_le (n - 1) hq (hr.le.trans hrR)
  have hcross : riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
      ENNReal.ofReal ((r / 2) ^ n) ≤
      ENNReal.ofReal (R ^ n * Real.exp (q * ((n - 1 : ℕ) : ℝ) * R)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) :=
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlow)).trans
      (hbg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hupp) le_rfl))
  have hmul := mul_le_mul' hcross (le_refl (ENNReal.ofReal ((2 : ℝ) ^ n)))
  have hleft : ENNReal.ofReal ((r / 2) ^ n) * ENNReal.ofReal ((2 : ℝ) ^ n) =
      ENNReal.ofReal (r ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 1
    ring
  calc
    _ = (riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal ((r / 2) ^ n)) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [mul_assoc, hleft]
    _ ≤ _ := hmul
    _ = _ := by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end DifferentialGeometry.Geometry.Comparison.Volume.Bishop
