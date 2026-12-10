module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.RicciUpperReaction
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.ReactionPreservation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
public import DifferentialGeometry.Analysis.InnerProductSpace.PositiveSemidefinite
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open _root_.Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def ricciUpperBoundSec
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    TwoTensorSecFamily (I := I) (M := M) :=
  fun t => (-1 : Real) • pinchSec (I := I) S (1 / 2) t

theorem ricci_upper_bound_sec_at_point
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    (ricciUpperBoundSec S) t x =
      ((1 / 2) * S.scalar t x) •
        metricTensorField (I := I) (S.metric t) x - S.ricci t x := by
  unfold ricciUpperBoundSec
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  rw [pinchSec_at_trace (I := I) (M := M) S (1 / 2) t x]
  have hsc :
      S.scalar t x =
        metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x) := by
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  rw [hsc]
  apply ContinuousMultilinearMap.ext
  intro slots
  let A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x := S.ricci t x
  let B : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
    (1 / 2 * metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x)) •
      metricTensorField (I := I) (S.metric t) x
  calc
    ((-1 : Real) • (A - B)) slots = (-1 : Real) * ((A - B) slots) := by
      rw [show ((-1 : Real) • (A - B)) slots = (-1 : Real) * ((A - B) slots) from
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x (-1 : Real) (A - B) slots]
    _ = -1 * (A slots - B slots) := by
      rw [show (A - B) slots = A slots - B slots from
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x A B slots]
    _ = B slots - A slots := by ring

@[simp]
theorem ricci_upper_bound_sec_apply
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v w : TangentSpace I x) :
    ((ricciUpperBoundSec S) t x) (vec2 (I := I) v w) =
      (1 / 2) * S.scalar t x * (S.metric t).inner x v w -
        S.ricciAt t x (vec2 (I := I) v w) := by
  rw [ricci_upper_bound_sec_at_point (I := I) S t x]
  calc
    ((1 / 2 * S.scalar t x) • metricTensorField (I := I) (S.metric t) x - S.ricci t x)
        (vec2 (I := I) v w)
        = ((1 / 2 * S.scalar t x) • metricTensorField (I := I) (S.metric t) x)
            (vec2 (I := I) v w) - (S.ricci t x) (vec2 (I := I) v w) :=
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x
            ((1 / 2 * S.scalar t x) • metricTensorField (I := I) (S.metric t) x)
            (S.ricci t x) (vec2 (I := I) v w)
    _ = (1 / 2 * S.scalar t x) * (S.metric t).inner x v w -
          S.ricciAt t x (vec2 (I := I) v w) := by
          rw [show ((1 / 2 * S.scalar t x) • metricTensorField (I := I) (S.metric t) x)
                  (vec2 (I := I) v w) =
                (1 / 2 * S.scalar t x) *
                  metricTensorField (I := I) (S.metric t) x (vec2 (I := I) v w) from
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x (1 / 2 * S.scalar t x)
              (metricTensorField (I := I) (S.metric t) x) (vec2 (I := I) v w)]
          simp only [metricTensorField_apply]
          have h0 : vec2 (I := I) v w 0 = v := by
            unfold DifferentialGeometry.Geometry.Curvature.vec2
            simp
          have h1 : vec2 (I := I) v w 1 = w := by
            unfold DifferentialGeometry.Geometry.Curvature.vec2
            norm_num
          rw [h0, h1]
          simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]

theorem ricci_upper_bound_sec_symm
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (U : Set Real) :
    TwoTensorFamilySymmetricOn (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S)) U := by
  intro t _ht x v w
  have hRic := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x v w
  have hg := (S.metric t).symm x v w
  change (ricciUpperBoundSec S) t x (vec2 (I := I) v w) =
    (ricciUpperBoundSec S) t x (vec2 (I := I) w v)
  rw [ricci_upper_bound_sec_apply (I := I) S t x v w,
    ricci_upper_bound_sec_apply (I := I) S t x w v, hRic, hg]

noncomputable def ricciUpperBoundNablaModel
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    TensorNabla1SecFamily (I := I) (M := M) :=
  fun t => -pinchNablaModel (I := I) S (1 / 2) t

noncomputable def ricciUpperBoundNab2ModelSec
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    TensorNabla2SecFamily (I := I) (M := M) :=
  fun t => -pinchNab2ModelSec (I := I) S (1 / 2) t

private def ricciUpperBoundCoordTime
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v : TangentSpace I x) : Real :=
  -(ricciCoordQuadRHS (I := I) S t x v) +
    (1 / 2) *
      ((DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
            (S.scalar t) x +
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 2 (S.ricci t x)) *
          (S.metric t).inner x v v +
        S.scalar t x *
          ((-2 : Real) * S.ricciAt t x (vec2 (I := I) v v)))

private def ricciUpperBoundCoordReact
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v : TangentSpace I x) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) *
      (S.metric t).inner x v v -
    S.scalar t x * S.ricciAt t x (vec2 (I := I) v v) -
      ricciCoordReact (I := I) S t x v

noncomputable def ricciUpperBoundReact : TwoTensorReaction (I := I) (M := M) :=
  DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm (I := I) (M := M)
    (fun _t g _x A => ricciUpperBoundReactAt (I := I) g A)

private theorem ricciUpperBoundReact_eval
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v : TangentSpace I x) :
    (ricciUpperBoundReact t (S.metric t)
        (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t)) x v v =
      ricciUpperBoundReactAt (S.metric t) ((ricciUpperBoundSec S) t x)
        (vec2 (I := I) v v) := by
  let Araw : RawTwoTensorField (I := I) (M := M) :=
    twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t
  have hbilin : TwoTensorBilinearAt (I := I) (M := M) Araw x := by
    simpa [Araw] using
      twoTensorSecToFamily_bilin (I := I) (M := M) (ricciUpperBoundSec S) t x
  have hsym : TwoTensorSymmetricAt (I := I) (M := M) Araw x := by
    simpa [Araw] using
      (ricci_upper_bound_sec_symm (I := I) S Set.univ) t (by simp) x
  rw [show
      twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t = Araw by rfl]
  rw [ricciUpperBoundReact, DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
    (I := I) (M := M) (fun _t g x A => ricciUpperBoundReactAt (I := I) g A)
    t (S.metric t) Araw x hbilin]
  have hrealSec :
      Tensor02RealizesRawAt (I := I) (M := M)
        (rawSym2 (I := I) (M := M) Araw) x
        ((ricciUpperBoundSec S) t x) := by
    intro X Y
    rw [rawSym2_eq_of_symm (I := I) (M := M) hsym X Y]
    rfl
  have hrealBundled :
      Tensor02RealizesRawAt (I := I) (M := M)
        (rawSym2 (I := I) (M := M) Araw) x
        (tensor02OfRawAt (I := I) (M := M)
          (rawSym2 (I := I) (M := M) Araw) x
          (rawSym2_bilin (I := I) (M := M) hbilin)) :=
    tensor02OfRawAt_realizes (I := I) (M := M)
      (rawSym2 (I := I) (M := M) Araw) x
      (rawSym2_bilin (I := I) (M := M) hbilin)
  have hT :
      tensor02OfRawAt (I := I) (M := M)
          (rawSym2 (I := I) (M := M) Araw) x
          (rawSym2_bilin (I := I) (M := M) hbilin) =
        (ricciUpperBoundSec S) t x :=
    tensor02_realizes_ext (I := I) (M := M) hrealBundled hrealSec
  rw [hT]

private theorem ricciUpperBoundReactAt_of_solution
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (v : TangentSpace I x) :
    ricciUpperBoundReactAt (S.metric t) ((ricciUpperBoundSec S) t x)
        (vec2 (I := I) v v) =
      ricciUpperBoundCoordReact S t x v := by
  have hshift :=
    ricciUpperBoundReactAt_eq_neg_shiftNAt (I := I) (S.metric t)
      ((ricciUpperBoundSec S) t x) v
  rw [hshift]
  have hP : -((ricciUpperBoundSec S) t x) = pinchSec (I := I) S (1 / 2) t x := by
    unfold ricciUpperBoundSec
    simp
  rw [hP]
  rw [pinchSec_at_trace (I := I) (M := M) S (1 / 2) t x]
  obtain ⟨basis, horth⟩ :=
    exists_orthonormalBasisAt (I := I) (S.metric t) x hdim
  have hshiftNAt :=
    shiftNAt_pinch (I := I) (M := M) (t := 0) basis horth
      (by norm_num : (1 : Real) - 3 * (1 / 2) ≠ 0) (S.ricci t x)
  have hsc :
      S.scalar t x =
        metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x) := by
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  have hreact := ricciCoordReact_eq_reaction3 (I := I) S hdim (t := t) (x := x) v
  rw [show -shiftNAt (I := I) (M := M) (1 / 2) 0 (S.metric t) x
            (S.ricci t x -
              (1 / 2 * metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x)) •
                metricTensorField (I := I) (S.metric t) x) (vec2 (I := I) v v) =
        (-shiftNAt (I := I) (M := M) (1 / 2) 0 (S.metric t) x
            (S.ricci t x -
              (1 / 2 * metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x)) •
                metricTensorField (I := I) (S.metric t) x)) (vec2 (I := I) v v) from
      (neg_apply (shiftNAt (I := I) (M := M) (1 / 2) 0 (S.metric t) x
            (S.ricci t x -
              (1 / 2 * metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x)) •
                metricTensorField (I := I) (S.metric t) x)) (vec2 (I := I) v v)).symm]
  rw [hshiftNAt]
  change -(ricciReaction3At (I := I) (M := M) (S.metric t) (S.ricci t x)
        (vec2 (I := I) v v) -
      (2 * (1 / 2)) *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric t) x 2 (S.ricci t x) (S.ricci t x) *
            (S.metric t).inner x v v -
          metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x) *
            (S.ricci t x) (vec2 (I := I) v v))) =
    ricciUpperBoundCoordReact S t x v
  rw [← hreact]
  simp [ricciUpperBoundCoordReact, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]

private theorem ricciUpperBoundNab2ModelSec_neg
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    (ricciUpperBoundNab2ModelSec S t) x = -pinchNab2Model S (1 / 2) t x := by
  simp [ricciUpperBoundNab2ModelSec, pinchNab2ModelSec_apply]

private theorem ricciUpperBoundHeat_coord
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v : TangentSpace I x) :
    tensorHeatWithDrift2QuadMetricAt (I := I) (S.metric t)
        (fun _y : M => 0)
        (ricciUpperBoundNab2ModelSec S t x) (ricciUpperBoundNablaModel S t x) v =
      (1 / 2) *
          (DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
            (S.scalar t) x) * (S.metric t).inner x v v -
        ricciCoordRough S t x v := by
  classical
  rw [tensorHeatWithDrift2QuadMetricAt_zero_drift]
  rw [ricciUpperBoundNab2ModelSec_neg (I := I) S t x]
  rw [metricTraceFirstTwo0SAt_neg (I := I) (S.metric t)
    (pinchNab2Model S (1 / 2) t x) (vec2 (I := I) v v)]
  classical
  let basis :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
        DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) (S.metric t) x k l (extChartAt I x x)
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv := by
    simpa [basis, gInv] using
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) (S.metric t) x
  rw [pinchNab2Model_trace (I := I) S (1 / 2) t basis gInv hinv v]
  rw [ricciRoughTrace_coord (I := I) S t x v]
  rw [scalarHessTrace_eq_lap (I := I) S t x]
  unfold ricciCoordRough
  ring

private theorem ricciUpperBoundQuadDeriv_coord
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real =>
        twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) s x v v)
      (ricciUpperBoundCoordTime S (t : Real) x v)
      D.carrier (t : Real) := by
  have hP :=
    pinchQuadDeriv_coord (I := I) (M := M) S hS (delta := 1 / 2) t x v
  have hfun :
      (fun s : Real => -(twoTensorSecToFamily (I := I) (M := M)
          (pinchSec (I := I) S (1 / 2)) s x v v)) =
        fun s : Real =>
          twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) s x v v := by
    funext s
    change -(pinchSec (I := I) S (1 / 2) s x (vec2 (I := I) v v)) =
      (ricciUpperBoundSec S) s x (vec2 (I := I) v v)
    rw [ricci_upper_bound_sec_apply (I := I) S s x v v]
    rw [pinchSec_at_trace (I := I) (M := M) S (1 / 2) s x]
    have hsc :
        S.scalar s x =
          metricTracePair0SAt (I := I) (S.metric s) (S.ricci s x) := by
      simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    rw [hsc]
    simp only [one_div, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply]
    let A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
      metricRicciAt (S.metric s) x
    let c : Real :=
      (2 : ℝ)⁻¹ * metricTracePair0SAt (I := I) (S.metric s) A
    change -((A - c • metricTensorField (I := I) (S.metric s) x) (vec2 (I := I) v v)) =
      c * (S.metric s).inner x v v - A (vec2 (I := I) v v)
    change -(A (vec2 (I := I) v v) - c * (S.metric s).inner x v v) =
      c * (S.metric s).inner x v v - A (vec2 (I := I) v v)
    ring
  rw [← hfun]
  refine hP.neg.congr_deriv ?_
  simp only [ricciUpperBoundCoordTime]
  unfold ricciCoordQuadRHS
  ring

private theorem ricci_upper_bound_parabolic_of_react
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hreact :
      ∀ t, t ∈ Set.Ioc 0 T -> ∀ x, ∀ v : TangentSpace I x,
        (ricciUpperBoundReact t (S.metric t)
          (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t)) x v v =
          ricciUpperBoundCoordReact S t x v) :
    TensorParabolicSupersolutionWithDriftOn (I := I) (M := M)
      (fun t : Real => S.metric t)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
      (fun _t x => (0 : TangentSpace I x))
      ricciUpperBoundReact
      (fun t x => ricciUpperBoundNab2ModelSec S t x)
      (fun t x => ricciUpperBoundNablaModel S t x) T := by
  refine ⟨?_⟩
  refine ⟨fun t x v => ricciUpperBoundCoordTime S t x v, ?_, ?_⟩
  · intro t ht x v
    have htreg : t ∈ D.regular := hTreg ht
    have hderiv :=
      ricciUpperBoundQuadDeriv_coord (I := I) (M := M) S hS ⟨t, htreg⟩ x v
    simpa [ricciUpperBoundCoordTime] using hderiv.mono hTsub
  · intro t ht x v
    have hheat := ricciUpperBoundHeat_coord (I := I) S t x v
    have hN := hreact t ht x v
    apply le_of_eq
    calc
      tensorHeatWithDrift2QuadMetricAt (I := I) (S.metric t)
            (fun x => (0 : TangentSpace I x))
            (ricciUpperBoundNab2ModelSec S t x) (ricciUpperBoundNablaModel S t x) v +
          (ricciUpperBoundReact t (S.metric t)
            (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t)) x v v =
        ((1 / 2) *
            (DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
              (S.scalar t) x) * (S.metric t).inner x v v -
          ricciCoordRough S t x v) + ricciUpperBoundCoordReact S t x v := by
            rw [hheat, hN]
      _ = ricciUpperBoundCoordTime S t x v := by
            simp only [ricciUpperBoundCoordTime, ricciUpperBoundCoordReact, ricciCoordReact,
              ricciCoordQuadRHS, ricciCoordRough]
            simp
            ring

theorem ricci_upper_bound_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular) :
    TensorParabolicSupersolutionWithDriftOn (I := I) (M := M)
      (fun t : Real => S.metric t)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
      (fun _t x => (0 : TangentSpace I x))
      ricciUpperBoundReact
      (fun t x => ricciUpperBoundNab2ModelSec S t x)
      (fun t x => ricciUpperBoundNablaModel S t x) T :=
  ricci_upper_bound_parabolic_of_react (I := I) (M := M) S hS hTsub hTreg
    (fun t _ht x v => by
      rw [ricciUpperBoundReact_eval (I := I) S t x v]
      exact ricciUpperBoundReactAt_of_solution (I := I) S (hdim x) (t := t) (x := x) v)

private theorem ricciUpperBoundReactAt_block
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (a b c : Real) (A : Tensor02At (I := I) (M := M) x)
    (hA : ∀ i j : Fin 3,
      A (vec2 (I := I) (basis i) (basis j)) = shiftBlockS3 a b c i j) :
    ricciUpperBoundReactAt (I := I) g A (vec2 (I := I) (basis 0) (basis 0)) =
      2 * (a * b - c ^ 2) := by
  let trA := metricTracePair0SAt (I := I) g A
  let Ric : Tensor02At (I := I) (M := M) x := trA • metricTensorField (I := I) g x - A
  let RicComp : Fin 3 → Fin 3 → Real := fun i j =>
    (a + b) * DifferentialGeometry.Geometry.Curvature.delta3 i j - shiftBlockS3 a b c i j
  have htrA : trA = a + b := by
    dsimp [trA]
    rw [metricTrace_comp_orthonormal (I := I) (M := M) basis horth A]
    simp_rw [hA, ricciScal3]
    simp [Fin.sum_univ_three, shiftBlockS3]
  have hRicComp : ∀ i j : Fin 3,
      Ric (vec2 (I := I) (basis i) (basis j)) = RicComp i j := by
    intro i j
    dsimp [Ric, RicComp]
    rw [htrA]
    have hmetric :
        metricTensorField (I := I) g x (vec2 (I := I) (basis i) (basis j)) =
          DifferentialGeometry.Geometry.Curvature.delta3 i j := by
      simp [metricTensorField_apply, horth i j,
        vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    calc
      ((a + b) • metricTensorField (I := I) g x - A) (vec2 (I := I) (basis i) (basis j))
          = ((a + b) • metricTensorField (I := I) g x) (vec2 (I := I) (basis i) (basis j)) -
              A (vec2 (I := I) (basis i) (basis j)) :=
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x ((a + b) • metricTensorField (I := I) g x) A
              (vec2 (I := I) (basis i) (basis j))
      _ = (a + b) * DifferentialGeometry.Geometry.Curvature.delta3 i j -
              shiftBlockS3 a b c i j := by
            rw [show ((a + b) • metricTensorField (I := I) g x) (vec2 (I := I) (basis i)
              (basis j)) =
                  (a + b) * metricTensorField (I := I) g x (vec2 (I := I) (basis i) (basis j)) from
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x (a + b) (metricTensorField (I := I) g x)
                (vec2 (I := I) (basis i) (basis j))]
            rw [hmetric, hA]
  have hsc : metricTracePair0SAt (I := I) g Ric = 2 * (a + b) := by
    rw [metricTrace_comp_orthonormal (I := I) (M := M) basis horth Ric]
    simp_rw [hRicComp, ricciScal3]
    simp [RicComp, Fin.sum_univ_three, shiftBlockS3,
      DifferentialGeometry.Geometry.Curvature.delta3]
    ring
  have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 Ric Ric = ricciNorm3 RicComp := by
    rw [ricciNorm3_comp_orthonormal (I := I) (M := M) basis horth Ric]
    simp_rw [hRicComp]
  have hreact :
      ricciReaction3At (I := I) (M := M) g Ric (vec2 (I := I) (basis 0) (basis 0)) =
        ricciPresReact (standardRmOfRic3 RicComp) RicComp 0 0 := by
    rw [ricciReaction3At_comp_orthonormal (I := I) (M := M) basis horth Ric]
    have hRm : ∀ p q r s : Fin 3,
        rm04OfRic3At (I := I) (M := M) g Ric
            (vec4 (I := I) (basis p) (basis q) (basis r) (basis s)) =
          standardRmOfRic3 RicComp p q r s := by
      intro p q r s
      rw [rm04OfRic3At_comp_orthonormal (I := I) (M := M) basis horth Ric]
      simp_rw [hRicComp]
    simp [hRicComp, hRm]
  have hmetric00 :
      metricTensorField (I := I) g x (vec2 (I := I) (basis 0) (basis 0)) = 1 := by
    simp [metricTensorField_apply, horth 0 0,
      vec2, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.delta3]
  have hmain :
      ricciUpperBoundReactAt (I := I) g A (vec2 (I := I) (basis 0) (basis 0)) =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 Ric Ric * 1 -
          metricTracePair0SAt (I := I) g Ric * Ric (vec2 (I := I) (basis 0) (basis 0)) -
          ricciReaction3At (I := I) (M := M) g Ric (vec2 (I := I) (basis 0) (basis 0)) := by
    unfold ricciUpperBoundReactAt
    dsimp
    calc
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
            (trA • metricTensorField (I := I) g x - A) •
          metricTensorField (I := I) g x -
        metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
            (trA • metricTensorField (I := I) g x - A) -
        ricciReaction3At (I := I) (M := M) g (trA • metricTensorField (I := I) g x - A))
        (vec2 (I := I) (basis 0) (basis 0))
          = (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                (trA • metricTensorField (I := I) g x - A) •
              metricTensorField (I := I) g x -
            metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A))
              (vec2 (I := I) (basis 0) (basis 0)) -
            ricciReaction3At (I := I) (M := M) g (trA • metricTensorField (I := I) g x - A)
              (vec2 (I := I) (basis 0) (basis 0)) :=
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                (trA • metricTensorField (I := I) g x - A) •
              metricTensorField (I := I) g x -
            metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A))
            (ricciReaction3At (I := I) (M := M) g (trA • metricTensorField (I := I) g x - A))
            (vec2 (I := I) (basis 0) (basis 0))
      _ = (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
              (trA • metricTensorField (I := I) g x - A) •
            metricTensorField (I := I) g x) (vec2 (I := I) (basis 0) (basis 0)) -
            (metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A)) (vec2 (I := I) (basis 0) (basis 0)) -
            ricciReaction3At (I := I) (M := M) g (trA • metricTensorField (I := I) g x - A)
              (vec2 (I := I) (basis 0) (basis 0)) := by
          rw [show (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                (trA • metricTensorField (I := I) g x - A) •
              metricTensorField (I := I) g x -
            metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A)) (vec2 (I := I) (basis 0) (basis 0)) =
              (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                    (trA • metricTensorField (I := I) g x - A) •
                metricTensorField (I := I) g x) (vec2 (I := I) (basis 0) (basis 0)) -
                (metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                    (trA • metricTensorField (I := I) g x - A)) (vec2 (I := I) (basis 0)
                      (basis 0)) from
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x
              (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                  (trA • metricTensorField (I := I) g x - A) •
                metricTensorField (I := I) g x)
              (metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A)) (vec2 (I := I) (basis 0) (basis 0))]
      _ = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
              (trA • metricTensorField (I := I) g x - A) * 1 -
            metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) *
                (trA • metricTensorField (I := I) g x - A) (vec2 (I := I) (basis 0) (basis 0)) -
            ricciReaction3At (I := I) (M := M) g (trA • metricTensorField (I := I) g x - A)
              (vec2 (I := I) (basis 0) (basis 0)) := by
          rw [show (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                    (trA • metricTensorField (I := I) g x - A) •
                metricTensorField (I := I) g x) (vec2 (I := I) (basis 0) (basis 0)) =
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                  (trA • metricTensorField (I := I) g x - A) *
                metricTensorField (I := I) g x (vec2 (I := I) (basis 0) (basis 0)) from
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x
              (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (trA • metricTensorField (I := I) g x - A)
                (trA • metricTensorField (I := I) g x - A))
              (metricTensorField (I := I) g x) (vec2 (I := I) (basis 0) (basis 0))]
          rw [show (metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) •
                (trA • metricTensorField (I := I) g x - A)) (vec2 (I := I) (basis 0) (basis 0)) =
              metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A) *
                (trA • metricTensorField (I := I) g x - A) (vec2 (I := I) (basis 0) (basis 0)) from
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x
              (metricTracePair0SAt (I := I) g (trA • metricTensorField (I := I) g x - A))
              (trA • metricTensorField (I := I) g x - A) (vec2 (I := I) (basis 0) (basis 0))]
          rw [hmetric00]
  calc
    ricciUpperBoundReactAt (I := I) g A (vec2 (I := I) (basis 0) (basis 0))
        = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 Ric Ric * 1 -
            metricTracePair0SAt (I := I) g Ric * Ric (vec2 (I := I) (basis 0) (basis 0)) -
            ricciReaction3At (I := I) (M := M) g Ric (vec2 (I := I) (basis 0) (basis 0)) := hmain
    _ = ricciNorm3 RicComp * 1 -
          (2 * (a + b)) * RicComp 0 0 -
          ricciPresReact (standardRmOfRic3 RicComp) RicComp 0 0 := by
          rw [hnorm, hsc, hRicComp 0 0, hreact]
    _ = 2 * (a * b - c ^ 2) := by
          simp [RicComp, ricciNorm3, ricciPresReact, ricciSq3, ricciScal3,
            shiftBlockS3, standardRmOfRic3, DifferentialGeometry.Geometry.Curvature.delta3,
            Fin.sum_univ_three]
          ring

private theorem ricciUpperBoundReact_realizes_block
    {t : Real} {g : SmoothRiemannianMetric I M} {x : M}
    {Araw : RawTwoTensorField (I := I) (M := M)}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (hbilin : TwoTensorBilinearAt (I := I) (M := M) Araw x) :
    (ricciUpperBoundReact t g Araw) x (basis 0) (basis 0) =
      ricciUpperBoundReactAt (I := I) g
        (tensor02OfRawAt (I := I) (M := M)
          (rawSym2 (I := I) (M := M) Araw) x
          (rawSym2_bilin (I := I) (M := M) hbilin)) (vec2 (I := I) (basis 0) (basis 0)) := by
  rw [ricciUpperBoundReact, DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
    (I := I) (M := M) (fun _t g x A => ricciUpperBoundReactAt (I := I) g A)
    t g Araw x hbilin]

private theorem ricciUpperBoundReactAt_block_of_rawTwoTensor
    (g : SmoothRiemannianMetric I M) {x : M}
    {Araw : RawTwoTensorField (I := I) (M := M)}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    {a b c : Real}
    (hsym : TwoTensorSymmetricAt (I := I) (M := M) Araw x)
    (hbilin : TwoTensorBilinearAt (I := I) (M := M) Araw x)
    (hblock : ShiftBlockAt (I := I) (M := M) g Araw x basis a b c) :
    ricciUpperBoundReactAt (I := I) g
        (tensor02OfRawAt (I := I) (M := M)
          (rawSym2 (I := I) (M := M) Araw) x
          (rawSym2_bilin (I := I) (M := M) hbilin)) (vec2 (I := I) (basis 0) (basis 0)) =
      2 * (a * b - c ^ 2) := by
  let T : Tensor02At (I := I) (M := M) x :=
    tensor02OfRawAt (I := I) (M := M)
      (rawSym2 (I := I) (M := M) Araw) x
      (rawSym2_bilin (I := I) (M := M) hbilin)
  have hreal : Tensor02RealizesRawAt (I := I) (M := M) Araw x T := by
    intro v w
    change tensor02OfRawAt (I := I) (M := M)
        (rawSym2 (I := I) (M := M) Araw) x
        (rawSym2_bilin (I := I) (M := M) hbilin) (vec2 (I := I) v w) = Araw x v w
    rw [tensor02OfRawAt_realizes (I := I) (M := M)]
    exact rawSym2_eq_of_symm (I := I) (M := M) hsym v w
  change ricciUpperBoundReactAt (I := I) g T (vec2 (I := I) (basis 0) (basis 0)) =
    2 * (a * b - c ^ 2)
  exact ricciUpperBoundReactAt_block (I := I) g basis hblock.orthonormal a b c T
    (fun i j => by
      rw [hreal (basis i) (basis j)]
      exact hblock.components i j)

private theorem ricci_upper_bound_reaction_null_symm
    (G : Real → SmoothRiemannianMetric I M) (U : Set Real)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3) :
    TensorNullEigenvectorConditionSymm (I := I) (M := M) G ricciUpperBoundReact U := by
  intro t ht A x hsym hbilin hpsd v hv
  have hBout : TwoTensorBilinearAt (I := I) (M := M)
      (ricciUpperBoundReact t (G t) A) x := by
    simpa [ricciUpperBoundReact] using
      (DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_output_bilin (I := I) (M := M) G
        (fun _t g x A => ricciUpperBoundReactAt (I := I) g A) U t ht A x)
  by_cases hv0 : v = 0
  · subst v
    have hzero : (ricciUpperBoundReact t (G t) A) x 0 0 = 0 := by
      have h := hBout.smul_left 0 (0 : TangentSpace I x) (0 : TangentSpace I x)
      simpa using h
    rw [hzero]
  · obtain ⟨nb⟩ :=
      exists_nullOrthonormalBasis3At (I := I) (M := M) (G t)
        (x := x) (v := v) (hdim x) hv0
    rcases nb.scale with ⟨r, hr, hscale⟩
    let a : Real := A x (nb.basis 1) (nb.basis 1)
    let b : Real := A x (nb.basis 2) (nb.basis 2)
    let c : Real := A x (nb.basis 1) (nb.basis 2)
    have hblock : ShiftBlockAt (I := I) (M := M) (G t) A x nb.basis a b c :=
      shiftBlockOfNull (I := I) (M := M) nb.orthonormal hsym hbilin hpsd hv hscale hr
    have hdet : 0 ≤ a * b - c ^ 2 := by
      let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
        LinearMap.mk₂ ℝ (A x) hbilin.add_left hbilin.smul_left hbilin.add_right hbilin.smul_right
      have h := DifferentialGeometry.Analysis.InnerProductSpace.twoByTwo_det_nonneg_of_posSemidef
        (A := B) (fun v w => by simpa [B] using hsym v w)
        (fun v => by simpa [B] using hpsd v) (nb.basis 1) (nb.basis 2)
      simpa [B, a, b, c] using h
    have heval :
        (ricciUpperBoundReact t (G t) A) x v v = r ^ 2 * (2 * (a * b - c ^ 2)) := by
      rw [hscale]
      rw [hBout.smul_left r (nb.basis 0) (r • nb.basis 0)]
      rw [hBout.smul_right r (nb.basis 0) (nb.basis 0)]
      rw [ricciUpperBoundReact_realizes_block (I := I) (M := M) hbilin]
      rw [ricciUpperBoundReactAt_block_of_rawTwoTensor (I := I) (G t) hsym hbilin hblock]
      ring
    rw [heval]
    exact mul_nonneg (sq_nonneg r)
      (mul_nonneg (by norm_num : (0 : Real) ≤ 2) hdet)

private theorem ricciUpperBoundReact_symmInputOn
    (G : Real → SmoothRiemannianMetric I M) (U : Set Real) :
    TensorReactionSymmInputOn (I := I) (M := M) G ricciUpperBoundReact U :=
  DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_symmInputOn (I := I) (M := M) G
    (fun _t g _x A => ricciUpperBoundReactAt (I := I) g A) U

theorem ricci_upper_bound_reaction_null
    (G : Real → SmoothRiemannianMetric I M) (U : Set Real)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3) :
    TensorNullEigenvectorCondition (I := I) (M := M) G ricciUpperBoundReact U :=
  null_of_symm (I := I) (M := M) (ricciUpperBoundReact_symmInputOn (I := I) G U)
    (ricci_upper_bound_reaction_null_symm (I := I) G U hdim)

private theorem ricciUpperBoundReact_barrier_eq
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (epsilon d t0 t : Real) (v : TangentSpace I x) :
    (ricciUpperBoundReact t (S.metric t)
        (tensorBarrierFamily (fun s : Real => S.metric s)
          (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
          epsilon d t0 t)) x v v =
      (ricciUpperBoundReact t (S.metric t)
        (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t)) x v v := by
  let Araw : RawTwoTensorField (I := I) (M := M) :=
    twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t
  let Barr : RawTwoTensorField (I := I) (M := M) :=
    tensorBarrierFamily (fun s : Real => S.metric s)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
      epsilon d t0 t
  let c : Real := epsilon * (d + t - t0)
  have hBarr : Barr = fun x v w => Araw x v w + c * (S.metric t).inner x v w := by
    funext x v w
    simp [Barr, Araw, c, tensorBarrierFamily_apply]
  have hbilinA : TwoTensorBilinearAt (I := I) (M := M) Araw x := by
    simpa [Araw] using
      twoTensorSecToFamily_bilin (I := I) (M := M) (ricciUpperBoundSec S) t x
  have hbilinB : TwoTensorBilinearAt (I := I) (M := M) Barr x := by
    simpa [Barr] using
      barrierBilinearAt (I := I) (M := M)
        (G := fun s : Real => S.metric s)
        (S := twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
        (epsilon := epsilon) (delta := d) (t0 := t0) (t := t) (x := x)
        (twoTensorSecToFamily_bilin (I := I) (M := M) (ricciUpperBoundSec S) t x)
  have hsymB : TwoTensorSymmetricAt (I := I) (M := M) Barr x := by
    exact barrierSymmAt (I := I) (M := M)
      (G := fun s : Real => S.metric s)
      (S := twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
      (epsilon := epsilon) (delta := d) (t0 := t0) (t := t) (x := x)
      ((ricci_upper_bound_sec_symm (I := I) S Set.univ) t (by simp) x)
  have hrealB :
      Tensor02RealizesRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) Barr) x
        ((ricciUpperBoundSec S) t x + c • metricTensorField (I := I) (S.metric t) x) := by
    intro X Y
    rw [rawSym2_eq_of_symm (I := I) (M := M) hsymB X Y]
    rw [hBarr]
    have hadd :
        ((ricciUpperBoundSec S) t x + c • metricTensorField (I := I) (S.metric t) x)
            (vec2 (I := I) X Y) =
          (ricciUpperBoundSec S) t x (vec2 (I := I) X Y) +
            (c • metricTensorField (I := I) (S.metric t) x) (vec2 (I := I) X Y) :=
      add_apply ((ricciUpperBoundSec S) t x)
        (c • metricTensorField (I := I) (S.metric t) x) (vec2 (I := I) X Y)
    rw [hadd]
    rw [show (c • metricTensorField (I := I) (S.metric t) x) (vec2 (I := I) X Y) =
          c * metricTensorField (I := I) (S.metric t) x (vec2 (I := I) X Y) from
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x c (metricTensorField (I := I) (S.metric t) x)
          (vec2 (I := I) X Y)]
    simp only [metricTensorField_apply]
    have h0 : vec2 (I := I) X Y 0 = X := by
      unfold DifferentialGeometry.Geometry.Curvature.vec2
      simp
    have h1 : vec2 (I := I) X Y 1 = Y := by
      unfold DifferentialGeometry.Geometry.Curvature.vec2
      norm_num
    rw [h0, h1]
    dsimp [Araw]
    rw [twoTensorSecToFamily_apply]
  have hrealBundled :
      Tensor02RealizesRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) Barr) x
        (tensor02OfRawAt (I := I) (M := M)
          (rawSym2 (I := I) (M := M) Barr) x
          (rawSym2_bilin (I := I) (M := M) hbilinB)) :=
    tensor02OfRawAt_realizes (I := I) (M := M)
      (rawSym2 (I := I) (M := M) Barr) x
      (rawSym2_bilin (I := I) (M := M) hbilinB)
  have hB : tensor02OfRawAt (I := I) (M := M)
        (rawSym2 (I := I) (M := M) Barr) x
        (rawSym2_bilin (I := I) (M := M) hbilinB) =
      (ricciUpperBoundSec S) t x + c • metricTensorField (I := I) (S.metric t) x :=
    tensor02_realizes_ext (I := I) (M := M) hrealBundled hrealB
  rw [ricciUpperBoundReact, DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
    (I := I) (M := M) (fun _t g x A => ricciUpperBoundReactAt (I := I) g A)
    t (S.metric t) Barr x hbilinB]
  rw [hB]
  rw [ricciUpperBoundReactAt_add_smul_metric (I := I) (S.metric t) hdim
    ((ricciUpperBoundSec S) t x) c v]
  rw [← ricciUpperBoundReact_eval (I := I) S t x v]
  rfl

theorem ricciUpperBoundSec_tensorSpatialDerivs
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    TensorSpatialDerivs (I := I) (M := M)
      (fun t : Real => S.connection t) (ricciUpperBoundSec S)
      (ricciUpperBoundNablaModel S) (ricciUpperBoundNab2ModelSec S) := by
  constructor
  · intro t
    have h := (pinchSpatialModel (I := I) S (1 / 2)).first t
    have hneg := DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes.smul (I := I) (M := M) (-1 : Real) h
    simpa [ricciUpperBoundSec, ricciUpperBoundNablaModel, pinchNablaModel] using hneg
  · intro t
    have h := (pinchSpatialModel (I := I) S (1 / 2)).second t
    have hneg := DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes.smul (I := I) (M := M) (-1 : Real) h
    simpa [ricciUpperBoundNablaModel, ricciUpperBoundNab2ModelSec, pinchNab2ModelSec,
      pinchNab2Model, pinchNablaModel] using hneg

private theorem ricciUpperBoundSec_neg_pinch_eval
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) (v w : TangentSpace I x) :
    twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t x v w =
      -(twoTensorSecToFamily (I := I) (M := M) (pinchSec (I := I) S (1 / 2)) t x v w) := by
  rw [twoTensorSecToFamily_apply, ricci_upper_bound_sec_apply (I := I) S t x v w]
  simp only [twoTensorSecToFamily]
  rw [pinchSec_at_trace (I := I) (M := M) S (1 / 2) t x]
  have hsc :
      S.scalar t x =
        metricTracePair0SAt (I := I) (S.metric t) (S.ricci t x) := by
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  rw [hsc]
  simp only [one_div, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply]
  let A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
    metricRicciAt (S.metric t) x
  let c : Real :=
    (2 : ℝ)⁻¹ * metricTracePair0SAt (I := I) (S.metric t) A
  change (2 : ℝ)⁻¹ * metricTracePair0SAt (I := I) (S.metric t) A *
        (S.metric t).inner x v w - A (vec2 (I := I) v w) =
    -(A (vec2 (I := I) v w) - c * (S.metric t).inner x v w)
  ring

private theorem ricciUpperBoundSecFamilyContinuousOnSet
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc 0 T)
      (fun t x => (ricciUpperBoundSec S) t x) := by
  have hP := pinchSecFamilyContinuousOnSet (I := I) (M := M) S hS (1 / 2)
  have hneg := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.const_smul (I := I) (M := M)
    (s := 2) (K := D.carrier)
    (A := fun t x => (pinchSec (I := I) S (1 / 2)) t x) (-1 : Real) hP
  have hmono := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hneg hTsub
  simpa [ricciUpperBoundSec] using hmono

private theorem ricciUpperBoundSec_tangentBundle_cont
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval} {K : Set Real}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hK : K ⊆ Set.Icc 0 T) :
    Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
      TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 Real E)
        (E := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) q.2.proj
        ((ricciUpperBoundSec S) q.1.1 q.2.proj)) := by
  exact DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.tangentBundle (I := I) (M := M)
    (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
      (ricciUpperBoundSecFamilyContinuousOnSet (I := I) S hS hTsub) hK)

private theorem ricciUpperBoundBarrierRegularity
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompactSpace M] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular) :
    TensorBarrierRegularityOn (I := I) (M := M)
      (fun t : Real => S.metric t)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
      ricciUpperBoundReact T where
  tensor_eval_continuous := by
    intro x v w
    have hP := pinchEval_contOn (I := I) (M := M) S hS (delta := 1 / 2) hTsub x v w
    have hneg := hP.neg
    have hfun :
        -(fun t : Real => twoTensorSecToFamily (I := I) (M := M)
          (pinchSec (I := I) S (1 / 2)) t x v w) =
          fun t => twoTensorSecToFamily (I := I) (M := M)
            (ricciUpperBoundSec S) t x v w := by
      funext t
      rw [Pi.neg_apply, ricciUpperBoundSec_neg_pinch_eval (I := I) S]
    rw [hfun] at hneg
    exact hneg
  metric_eval_continuous := by
    intro x v w
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      ((hS.smoothMetric.coeff_cont x v w).mono hTsub)
  barrier_eval_continuous := by
    intro epsilon d t0 hsub x v w
    have hScont :
        ContinuousOn
          (fun t : Real =>
            twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t x v w)
          (Set.Icc t0 (t0 + d)) := by
      have hneg := ((pinchEval_contOn (I := I) (M := M) S hS
        (delta := 1 / 2) hTsub x v w).neg).mono hsub
      have hfun :
          -(fun t : Real => twoTensorSecToFamily (I := I) (M := M)
            (pinchSec (I := I) S (1 / 2)) t x v w) =
            fun t => twoTensorSecToFamily (I := I) (M := M)
              (ricciUpperBoundSec S) t x v w := by
        funext t
        rw [Pi.neg_apply, ricciUpperBoundSec_neg_pinch_eval (I := I) S]
      rw [hfun] at hneg
      exact hneg
    have hGcont :
        ContinuousOn
          (fun t : Real => (S.metric t).inner x v w)
          (Set.Icc t0 (t0 + d)) := by
      exact
        (by
          simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
            ((hS.smoothMetric.coeff_cont x v w).mono hTsub) :
          ContinuousOn
            (fun t : Real => (S.metric t).inner x v w)
            (Set.Icc 0 T)).mono hsub
    have hcoef :
        ContinuousOn (fun t : Real => epsilon * (d + t - t0))
          (Set.Icc t0 (t0 + d)) := by
      have hlin : Continuous (fun t : Real => d + t - t0) :=
        (continuous_const.add continuous_id).sub continuous_const
      exact (continuous_const.mul hlin).continuousOn
    have hadd := hScont.add (hcoef.mul hGcont)
    have hfun :
        (fun t : Real => twoTensorSecToFamily (I := I) (M := M)
            (ricciUpperBoundSec S) t x v w) +
          (fun t : Real => epsilon * (d + t - t0)) *
            (fun t : Real => (S.metric t).inner x v w) =
          fun t => tensorBarrierFamily (I := I) (M := M) S.metric
            (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S))
            epsilon d t0 t x v w := by
      funext t
      rw [Pi.add_apply, Pi.mul_apply, tensorBarrierFamily_apply]
    rw [hfun] at hadd
    exact hadd
  metricGainControl :=
    pinchMetricGain (I := I) (M := M) S hS hTsub hTreg
  smallBarrierLip := by
    intro delta0 t0 hdelta0 hsub0
    refine ⟨0, le_rfl, ?_⟩
    intro epsilon d hepsilon hd hdle t ht x v
    have heq := ricciUpperBoundReact_barrier_eq (I := I) S (hdim x)
      (epsilon := epsilon) (d := d) (t0 := t0) (t := t) v
    rw [heq]
    simp

private theorem ricciUpperBoundSecCore
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompactSpace M] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular) :
    TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M)
      (fun t : Real => S.metric t) (ricciUpperBoundSec S) ricciUpperBoundReact T := by
  exact DifferentialGeometry.Analysis.Parabolic.TensorWeakMaximumPrincipleSectionCompactness.ofSmoothMetric (I := I) (M := M)
    (G := (S.family D)) (S := ricciUpperBoundSec S)
    (N := ricciUpperBoundReact) (T := T)
    hTsub hS.smoothMetric
    (ricci_upper_bound_sec_symm (I := I) S (Set.Icc 0 T))
    (by simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using ricciUpperBoundBarrierRegularity (I := I) S hS hdim hTsub hTreg)
    (fun d t0 _hd hsub =>
      ricciUpperBoundSec_tangentBundle_cont (I := I) S hS hTsub hsub)
    (fun epsilon d t0 _hepsilon _hd hsub x v =>
      (ricciUpperBoundBarrierRegularity (I := I) S hS hdim hTsub hTreg).barrier_eval_continuous
        epsilon d t0 hsub x v v)

theorem ricci_upper_bound_preserved
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hT : 0 ≤ T)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hinit : TwoTensorFamilyNonnegativeAtTime (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S)) 0) :
    TwoTensorFamilyNonnegativeOn (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S)) (Set.Icc 0 T) := by
  exact tensor_weak_maximum_principle (I := I) (M := M)
    { time_nonneg := hT
      regularity := ricciUpperBoundSecCore (I := I) S hS.isSolution hdim hTsub hTreg
      parabolic := ricci_upper_bound_parabolic (I := I) S hS hdim hTsub hTreg
      null := ricci_upper_bound_reaction_null (fun t : Real => S.metric t) (Set.Icc 0 T) hdim
      initial := hinit
      connection_contMDiff_one := fun t => S.contMDiffCovariantDerivativeLocally_one t
      connection_contMDiff_infty := fun t => S.connection_contMDiffLocally t
      metricCompatible := fun t => DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t
      spatial := ricciUpperBoundSec_tensorSpatialDerivs (I := I) S }

theorem metric_curvature_operator_nonnegative_preserved
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hT : 0 ≤ T)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hinit : ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.metric 0) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone) :
    ∀ t, t ∈ Set.Icc 0 T -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.metric t) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone := by
  have hinitUpper :
      TwoTensorFamilyNonnegativeAtTime (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S)) 0 := by
    intro x v
    rw [twoTensorSecToFamily_apply, ricci_upper_bound_sec_apply (I := I) S 0 x v v]
    have hb := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_le_half_scalar_of_curvatureOperatorNonnegative (I := I) S (hdim x)
      (t := 0) (x := x) (hinit x) v
    linarith
  have hnonneg := ricci_upper_bound_preserved (I := I) hS (T := T) hdim hT hTsub hTreg hinitUpper
  intro t ht x
  exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.curvatureOperatorNonnegative_of_ricciAt_le_half_scalar (I := I) S (hdim x)
    (t := t) (x := x) (by
      intro v
      have hTv := hnonneg t ht x v
      rw [twoTensorSecToFamily_apply, ricci_upper_bound_sec_apply (I := I) S t x v v] at hTv
      linarith)
end DifferentialGeometry.RicciFlow
