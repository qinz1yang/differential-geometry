module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

def parabolicTime (τ R s : Real) : Real :=
  τ + s / R

def parabolicBackward (τ R t : Real) : Real :=
  R * (t - τ)

@[simp] theorem parabolicTime_zero (τ R : Real) :
    parabolicTime τ R 0 = τ := by
  simp [parabolicTime]

@[simp] theorem parabolicBackward_self (τ R : Real) :
    parabolicBackward τ R τ = 0 := by
  simp [parabolicBackward]

theorem parabolicTime_back {τ R t : Real} (hR : R ≠ 0) :
    parabolicTime τ R (parabolicBackward τ R t) = t := by
  unfold parabolicTime parabolicBackward
  field_simp [hR]
  ring

theorem parabolicBackward_time {τ R s : Real} (hR : R ≠ 0) :
    parabolicBackward τ R (parabolicTime τ R s) = s := by
  unfold parabolicTime parabolicBackward
  field_simp [hR]
  ring


def parabolicInterval
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (τ R : Real) (hτ : τ ∈ D.carrier) : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval where
  carrier := {s : Real | parabolicTime τ R s ∈ D.carrier}
  regular := {s : Real | parabolicTime τ R s ∈ D.regular}
  initial := 0
  initial_mem := by
    simpa [parabolicTime] using hτ
  regular_subset := by
    intro s hs
    exact D.regular_subset hs
  regular_isOpen := by
    have hcont : Continuous (fun r : Real => parabolicTime τ R r) := by
      unfold parabolicTime
      fun_prop
    exact hcont.isOpen_preimage _ D.regular_isOpen
  regular_mem_nhds := by
    intro s hs
    have hcont : ContinuousAt (fun r : Real => parabolicTime τ R r) s := by
      unfold parabolicTime
      fun_prop
    simpa [Set.preimage] using hcont.preimage_mem_nhds (D.regular_mem_nhds hs)

@[simp] theorem parabolicInterval_carrier
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (τ R : Real)
    (hτ : τ ∈ D.carrier) :
    (parabolicInterval D τ R hτ).carrier =
      {s : Real | parabolicTime τ R s ∈ D.carrier} := by
  rfl

@[simp] theorem parabolicInterval_regular
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (τ R : Real)
    (hτ : τ ∈ D.carrier) :
    (parabolicInterval D τ R hτ).regular =
      {s : Real | parabolicTime τ R s ∈ D.regular} := by
  rfl

theorem parabolicInterval_carrier_eq_mapAffine
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (τ R : Real)
    (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    (parabolicInterval D τ R hτ).carrier =
      (D.mapAffine (-(R * τ)) R⁻¹ (inv_pos.mpr hR)).carrier := by
  rw [parabolicInterval_carrier]
  ext s
  rw [DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.mapAffine_carrier]
  constructor
  · intro hs
    refine ⟨τ + s / R, hs, ?_⟩
    field_simp [ne_of_gt hR]
    ring
  · rintro ⟨u, hu, rfl⟩
    change τ + (-(R * τ) + u / R⁻¹) / R ∈ D.carrier
    have harg : -(R * τ) + u / R⁻¹ = R * (u - τ) := by
      field_simp [ne_of_gt hR]
      ring
    rw [harg]
    convert hu using 1
    field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_regular_eq_mapAffine
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (τ R : Real)
    (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    (parabolicInterval D τ R hτ).regular =
      (D.mapAffine (-(R * τ)) R⁻¹ (inv_pos.mpr hR)).regular := by
  rw [parabolicInterval_regular]
  ext s
  rw [DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.mapAffine_regular]
  constructor
  · intro hs
    refine ⟨τ + s / R, hs, ?_⟩
    field_simp [ne_of_gt hR]
    ring
  · rintro ⟨u, hu, rfl⟩
    change τ + (-(R * τ) + u / R⁻¹) / R ∈ D.regular
    have harg : -(R * τ) + u / R⁻¹ = R * (u - τ) := by
      field_simp [ne_of_gt hR]
      ring
    rw [harg]
    convert hu using 1
    field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_closedOpen_carrier
    {T τ R : Real} (hT : 0 < T) (hR : 0 < R)
    (hτ : τ ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T
      hT).carrier) :
    (parabolicInterval (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
        τ R hτ).carrier =
      Set.Ico (-(R * τ)) (R * (T - τ)) := by
  rw [parabolicInterval_carrier_eq_mapAffine (hR := hR)]
  have h := DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := 0) (d := T) hT (inv_pos.mpr hR)
  change ((DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).mapAffine
    (-(R * τ)) R⁻¹ (inv_pos.mpr hR)).carrier = _
  rw [h]
  simp only [DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

theorem parabolicInterval_closedOpen_regular
    {T τ R : Real} (hT : 0 < T) (hR : 0 < R)
    (hτ : τ ∈ (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T
      hT).carrier) :
    (parabolicInterval (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
        τ R hτ).regular =
      Set.Ioo (-(R * τ)) (R * (T - τ)) := by
  rw [parabolicInterval_regular_eq_mapAffine (hR := hR)]
  have h := DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.mapAffine_closedOpen
    (a := -(R * τ)) (b := R⁻¹) (c := 0) (d := T) hT (inv_pos.mpr hR)
  change ((DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).mapAffine
    (-(R * τ)) R⁻¹ (inv_pos.mpr hR)).regular = _
  rw [h]
  simp only [DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen]
  congr 1
  · field_simp [ne_of_gt hR]
    ring
  · field_simp [ne_of_gt hR]
    ring

def parabolicSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ R : Real) (hR : 0 < R) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) where
  metric s := scaleMetric (I := I) R hR (S.metric (parabolicTime τ R s))

def parabolicBackwardFamily
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ R : Real) (hR : 0 < R) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) where
  metric t := scaleMetric (I := I) R⁻¹ (inv_pos.mpr hR)
    (G.metric (parabolicBackward τ R t))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem parabolicSolution_metric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) :
    (parabolicSolution (I := I) S τ R hR).metric =
      fun s => scaleMetric (I := I) R hR (S.metric (parabolicTime τ R s)) := by
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem parabolicSolution_connection
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) :
    (parabolicSolution (I := I) S τ R hR).connection =
      fun s => S.connection (parabolicTime τ R s) := by
  funext s
  simp [parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric]

omit [SigmaCompactSpace M] in
@[simp] theorem parabolicSolution_ricci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) :
    (parabolicSolution (I := I) S τ R hR).ricci =
      fun s => S.ricci (parabolicTime τ R s) := by
  funext s
  simp [parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricRicci,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric]

omit [SigmaCompactSpace M] in
@[simp] theorem parabolicSolution_rm04
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (s : Real) (x : M) :
    (parabolicSolution (I := I) S τ R hR).rm04 s x =
      R • S.rm04 (parabolicTime τ R s) x := by
  simpa [parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04] using
    metricRm_scale (I := I) R hR (S.metric (parabolicTime τ R s)) x

omit [SigmaCompactSpace M] in
theorem parabolicRmNormSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (s : Real) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
        ((parabolicSolution (I := I) S τ R hR).metric s) x 4
        ((parabolicSolution (I := I) S τ R hR).rm04 s x) =
      (R⁻¹) ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
        (S.metric (parabolicTime τ R s)) x 4
        (S.rm04 (parabolicTime τ R s) x) := by
  rw [parabolicSolution_rm04, show
    (parabolicSolution (I := I) S τ R hR).metric s =
      scaleMetric (I := I) R hR (S.metric (parabolicTime τ R s)) by rfl,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_scale, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul]
  field_simp [ne_of_gt hR]

omit [SigmaCompactSpace M] in
private theorem parabolicNablaRic_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (s : Real) (x : M) :
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 ((parabolicSolution (I := I) S τ R hR).connection s)
        ((parabolicSolution (I := I) S τ R hR).ricci s) x =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.connection (parabolicTime τ R s))
        (S.ricci (parabolicTime τ R s)) x := by
  refine totalNabla0SFun_congr (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) 2 ?_ ?_ x
  · have h := congrFun (parabolicSolution_connection (I := I) S τ R hR) s
    simp at h ⊢
  · have h := congrFun (parabolicSolution_ricci (I := I) S τ R hR) s
    simp at h ⊢

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem metricTensorField_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    MetricCompatibility.Tensor.metricTensorField (I := I) (scaleMetric (I := I) c hc g) x =
      c • MetricCompatibility.Tensor.metricTensorField (I := I) g x := by
  ext v
  simp [MetricCompatibility.Tensor.metricTensorField_apply, scaleMetric_inner, smul_eq_mul]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [IsManifold I 1 M] in
private theorem metricTracePair0SAt_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    {x : M} (B : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x) :
    DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I)
      (scaleMetric (I := I) c hc g) B =
      c⁻¹ * DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g B := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E)
    Real
      (TangentSpace I x) := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis
        (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x k
        l
        (extChartAt I x x)
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x
  have hinvScale :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (scaleMetric (I := I) c hc g) x basis
        (fun i j => c⁻¹ * gInv i j) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.metricInvBasis_scale (I := I) c hc g basis gInv hinv
  rw [DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis (I := I)
      (scaleMetric (I := I) c hc g) basis (fun i j => c⁻¹ * gInv i j) hinvScale,
    DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv
      hinv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem parabolicSolution_scalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) :
    (parabolicSolution (I := I) S τ R hR).scalar =
      fun s x => R⁻¹ * S.scalar (parabolicTime τ R s) x := by
  funext s x
  simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, parabolicSolution,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt, DifferentialGeometry.Geometry.Curvature.metricRicciAt,
    DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric,
    metricTracePair0SAt_scaleMetric]

omit [SigmaCompactSpace M] in
@[simp] theorem parabolicSolution_ricciNorm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) :
    DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) =
      fun s x => R⁻¹ * R⁻¹ * DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s) x := by
  funext s x
  have hRic :
      (parabolicSolution (I := I) S τ R hR).ricci s x =
        S.ricci (parabolicTime τ R s) x := by
    have h := parabolicSolution_ricci (I := I) S τ R hR
    change ((parabolicSolution (I := I) S τ R hR).ricci s) x =
      (S.ricci (parabolicTime τ R s)) x
    exact congrArg (fun A => A x) (congrFun h s)
  rw [DifferentialGeometry.Geometry.Metric.Family.ricciNorm, hRic]
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, DifferentialGeometry.Geometry.Metric.Family.ricciNorm, mul_assoc] using
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_two_scale (I := I) R hR (S.metric (parabolicTime τ R s))
      (x := x) (A := S.ricci (parabolicTime τ R s) x))

omit [SigmaCompactSpace M] in
private theorem parabolicRicciNormGrad_eq
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier)
    {s : Real} (hs : s ∈ (parabolicInterval D τ R hτ).carrier) (x : M) :
    DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((parabolicSolution (I := I) S τ R hR).metric s)
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) s) x =
      (R⁻¹ * R⁻¹ * R⁻¹) •
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          (S.metric (parabolicTime τ R s))
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x := by
  have hdiff :
      MDifferentiableAt I 𝓘(Real, Real)
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x :=
    hS.ricciNormSpace (parabolicTime τ R s) hs x
  calc
    DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((parabolicSolution (I := I) S τ R hR).metric s)
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) s) x =
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          (scaleMetric (I := I) R hR (S.metric (parabolicTime τ R s)))
          ((R⁻¹ * R⁻¹) • DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x := by
          have hfun :
              DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) s =
                (R⁻¹ * R⁻¹) • DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s) := by
            funext y
            have h := congrFun
              (congrFun (parabolicSolution_ricciNorm (I := I) S τ R hR) s) y
            rw [h]
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [hfun]
          simp [parabolicSolution]
    _ =
        R⁻¹ • DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          (S.metric (parabolicTime τ R s))
          ((R⁻¹ * R⁻¹) • DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x := by
          rw [DifferentialGeometry.Geometry.Operator.gradientFun_scale]
    _ =
        R⁻¹ • ((R⁻¹ * R⁻¹) •
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            (S.metric (parabolicTime τ R s))
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x) := by
          rw [DifferentialGeometry.Geometry.Operator.gradientFun_const_smul (I := I)
            (S.metric (parabolicTime τ R s)) (a := R⁻¹ * R⁻¹) hdiff]
    _ =
        (R⁻¹ * R⁻¹ * R⁻¹) •
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            (S.metric (parabolicTime τ R s))
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R s)) x := by
          simp [smul_smul, mul_comm]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem lcConnectionSmooth
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ := by
  exact
    ⟨DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) g (u := Set.univ) isOpen_univ⟩

omit [SigmaCompactSpace M] in
theorem metricFamilySmooth_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M)
      (parabolicInterval D τ R hτ)
      (parabolicSolution (I := I) S τ R hR).metric := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x X Y
    have hOld := hS.smoothMetric.coeff x X Y
    have haff_global : ContDiff Real ∞ (fun s : Real => parabolicTime τ R s) := by
      unfold parabolicTime
      exact contDiff_const.add (contDiff_id.div_const R)
    have hmaps :
        Set.MapsTo (fun s : Real => parabolicTime τ R s)
          (parabolicInterval D τ R hτ).regular D.regular := by
      intro s hs
      exact hs
    have hcomp :
        ContDiffOn Real ∞
          (fun s : Real => (S.metric (parabolicTime τ R s)).inner x X Y)
          (parabolicInterval D τ R hτ).regular := by
      simpa [Function.comp_def] using
        hOld.comp haff_global.contDiffOn hmaps
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, scaleMetric_inner, smul_eq_mul]
      using ContDiffOn.const_smul R hcomp
  · intro x X Y
    have hOld := hS.smoothMetric.coeff_cont x X Y
    have htime : Continuous (fun s : Real => parabolicTime τ R s) := by
      unfold parabolicTime
      exact continuous_const.add (continuous_id.div_const R)
    have hmaps :
        Set.MapsTo (fun s : Real => parabolicTime τ R s)
          (parabolicInterval D τ R hτ).carrier D.carrier := by
      intro s hs
      exact hs
    have hcomp :
        ContinuousOn
          (fun s : Real => (S.metric (parabolicTime τ R s)).inner x X Y)
          (parabolicInterval D τ R hτ).carrier := by
      simpa [Function.comp_def] using
        hOld.comp htime.continuousOn hmaps
    change ContinuousOn
      (fun t : Real => R * (S.metric (parabolicTime τ R t)).inner x X Y)
      (parabolicInterval D τ R hτ).carrier
    rw [show (fun t : Real =>
        R * (S.metric (parabolicTime τ R t)).inner x X Y) =
        R • fun t : Real => (S.metric (parabolicTime τ R t)).inner x X Y by
      funext t
      rfl]
    exact hcomp.const_smul R
  · have hmaps :
        Set.MapsTo (fun s : Real => parabolicTime τ R s)
          (parabolicInterval D τ R hτ).carrier D.carrier := by
      intro s hs
      exact hs
    have htime : Continuous (fun s : Real => parabolicTime τ R s) := by
      unfold parabolicTime
      exact continuous_const.add (continuous_id.div_const R)
    have hcomp :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
        (M := M)
        hS.smoothMetric.metricTensor_cont htime hmaps
    have hscale :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.const_smul (I := I)
        (M := M)
        R hcomp
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, metricTensorField_scaleMetric]
      using hscale
  · intro Idx _ frame u hframe i j
    have hOld :
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            (S.metric p.1).inner p.2 (frame i p.2) (frame j p.2))
          (D.regular ×ˢ u) :=
      hS.smoothMetric.frameCompSmooth frame hframe i j
    have htime :
        ContMDiff (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M => parabolicTime τ R p.1) := by
      unfold parabolicTime
      exact contMDiff_const.add (contMDiff_fst.div_const R)
    have hmapSmooth :
        ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
          (fun p : Real × M => (parabolicTime τ R p.1, p.2)) :=
      htime.prodMk contMDiff_snd
    have hmaps :
        Set.MapsTo (fun p : Real × M => (parabolicTime τ R p.1, p.2))
          ((parabolicInterval D τ R hτ).regular ×ˢ u) (D.regular ×ˢ u) := by
      intro p hp
      exact ⟨hp.1, hp.2⟩
    have hcomp :
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            (S.metric (parabolicTime τ R p.1)).inner p.2
              (frame i p.2) (frame j p.2))
          ((parabolicInterval D τ R hτ).regular ×ˢ u) := by
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, Function.comp_def] using
        hOld.comp hmapSmooth.contMDiffOn hmaps
    have hscale :
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            R * (S.metric (parabolicTime τ R p.1)).inner p.2
              (frame i p.2) (frame j p.2))
          ((parabolicInterval D τ R hτ).regular ×ˢ u) :=
      (contMDiffOn_const (c := R)).mul hcomp
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, scaleMetric_inner,
      smul_eq_mul] using hscale

omit [SigmaCompactSpace M] in
omit [T2Space M] in
theorem connectionFamilySmooth_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn (I := I) (M := M)
      ((parabolicSolution (I := I) S τ R hR).family (DifferentialGeometry.RicciFlow.parabolicInterval D τ R hτ)) := by
  intro t
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt]
    using lcConnectionSmooth (I := I)
      ((parabolicSolution (I := I) S τ R hR).metric (t : Real))

omit [SigmaCompactSpace M] in
omit [T2Space M] in
theorem leviCivita_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    DifferentialGeometry.Geometry.Connection.IsLeviCivitaFamilyOn (I := I)
      ((parabolicSolution (I := I) S τ R hR).family (DifferentialGeometry.RicciFlow.parabolicInterval D τ R hτ)) := by
  intro t
  refine ⟨(parabolicSolution (I := I) S τ R hR).metricCompatible t, ?_⟩
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt]
    using DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
      (I := I) ((parabolicSolution (I := I) S τ R hR).metric (t : Real))

omit [SigmaCompactSpace M] in
theorem metricVariation_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    MetricVariationEquationOn (I := I)
      (parabolicSolution (I := I) S τ R hR) (DifferentialGeometry.RicciFlow.parabolicInterval D τ R hτ) := by
  intro t x X Y
  let tOld : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D :=
    ⟨parabolicTime τ R (t : Real), t.2⟩
  have hOld := hS.equation tOld x X Y
  have htime :
      HasDerivWithinAt (fun s : Real => parabolicTime τ R s) R⁻¹
        (parabolicInterval D τ R hτ).carrier (t : Real) := by
    simpa [parabolicTime, one_div] using
      (((hasDerivWithinAt_id (t : Real)
        (parabolicInterval D τ R hτ).carrier).div_const R).const_add τ)
  have hmaps :
      Set.MapsTo (fun s : Real => parabolicTime τ R s)
        (parabolicInterval D τ R hτ).carrier D.carrier := by
    intro s hs
    exact hs
  have hcomp := hOld.comp (x := (t : Real)) htime hmaps
  have hscaled := hcomp.const_mul R
  simpa [MetricVariationEquationOn,
    DifferentialGeometry.RicciFlow.MetricVariationEquationOn,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt, DifferentialGeometry.Geometry.Curvature.metricRicciAt,
    DifferentialGeometry.Geometry.Curvature.metricCov, scaleMetric_inner,
      DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric,
    tOld]
    using
      (hscaled.congr_deriv (by
        simp [tOld, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt,
          DifferentialGeometry.Geometry.Curvature.metricRicciAt,
          DifferentialGeometry.Geometry.Curvature.metricCov]
        field_simp [ne_of_gt hR]))

omit [SigmaCompactSpace M] in
theorem parabolicSolution_isSolutionOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (τ R : Real) (hR : 0 < R) (hτ : τ ∈ D.carrier) :
    IsSolutionOn (I := I) (parabolicSolution (I := I) S τ R hR) (DifferentialGeometry.RicciFlow.parabolicInterval D τ R hτ) where
  smoothMetric := metricFamilySmooth_parabolic (I := I) S hS τ R hR hτ
  smoothConnection := connectionFamilySmooth_parabolic (I := I) S τ R hR hτ
  equation := metricVariation_parabolic (I := I) S hS τ R hR hτ
  scalarCont := by
    have htime : Continuous (fun q : Real × M => parabolicTime τ R q.1) := by
      unfold parabolicTime
      exact continuous_const.add (continuous_fst.div_const R)
    have hmap : Continuous (fun q : Real × M => (parabolicTime τ R q.1, q.2)) :=
      htime.prodMk continuous_snd
    have hmapOn : ContinuousOn (fun q : Real × M => (parabolicTime τ R q.1, q.2))
        ((parabolicInterval D τ R hτ).carrier ×ˢ (Set.univ : Set M)) :=
      hmap.continuousOn
    have hmaps : Set.MapsTo (fun q : Real × M => (parabolicTime τ R q.1, q.2))
        ((parabolicInterval D τ R hτ).carrier ×ˢ (Set.univ : Set M))
        (D.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hq.1, trivial⟩
    have hcomp :
        ContinuousOn
          (fun q : Real × M => S.scalar (parabolicTime τ R q.1) q.2)
          ((parabolicInterval D τ R hτ).carrier ×ˢ (Set.univ : Set M)) := by
      have h := hS.scalarCont.comp hmapOn hmaps
      simpa [Function.comp_def] using h
    have hscale :
        ContinuousOn
          (fun q : Real × M => R⁻¹ * S.scalar (parabolicTime τ R q.1) q.2)
          ((parabolicInterval D τ R hτ).carrier ×ˢ (Set.univ : Set M)) :=
      continuousOn_const.mul hcomp
    have hscalar_fun :
        (fun q : Real × M =>
          (parabolicSolution (I := I) S τ R hR).scalar q.1 q.2) =
            fun q : Real × M => R⁻¹ * S.scalar (parabolicTime τ R q.1) q.2 := by
      funext q
      rw [parabolicSolution_scalar (I := I) S τ R hR]
    rw [hscalar_fun]
    exact hscale
  scalarTime := by
    intro K t ht hK x
    let shift : Real -> Real := fun s => parabolicTime τ R s
    have ht' : shift t ∈ shift '' K := ⟨t, ht, rfl⟩
    have hK' : shift '' K ⊆ D.carrier := by
      intro r hr
      rcases hr with ⟨s, hs, rfl⟩
      exact hK hs
    have hOld := hS.scalarTime (K := shift '' K) (t := shift t) ht' hK' x
    have hshift : DifferentiableWithinAt Real shift K t := by
      simpa [shift, parabolicTime] using
        ((differentiableWithinAt_fun_id (𝕜 := Real) (s := K) (x := t)).div_const R).const_add τ
    have hmaps : Set.MapsTo shift K (shift '' K) := by
      intro s hs
      exact ⟨s, hs, rfl⟩
    have hcomp := hOld.comp t hshift hmaps
    have hscaled := hcomp.const_mul R⁻¹
    have hscalar :
        (fun s : Real => (parabolicSolution (I := I) S τ R hR).scalar s x) =
          fun s : Real => R⁻¹ * S.scalar (parabolicTime τ R s) x := by
      funext s
      exact congrFun (congrFun (parabolicSolution_scalar (I := I) S τ R hR) s) x
    rw [hscalar]
    simpa [shift, Function.comp_def] using hscaled
  ricciCont := by
    have hmaps :
        Set.MapsTo (fun s : Real => parabolicTime τ R s)
          (parabolicInterval D τ R hτ).carrier D.carrier := by
      intro s hs
      exact hs
    have htime : Continuous (fun s : Real => parabolicTime τ R s) := by
      unfold parabolicTime
      exact continuous_const.add (continuous_id.div_const R)
    have hcont :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
        (M := M)
        hS.ricciCont htime hmaps
    simpa [parabolicSolution_ricci (I := I) S τ R hR] using hcont
  rm04Cont := by
    have hmaps :
        Set.MapsTo (fun s : Real => parabolicTime τ R s)
          (parabolicInterval D τ R hτ).carrier D.carrier := by
      intro s hs
      exact hs
    have htime : Continuous (fun s : Real => parabolicTime τ R s) := by
      unfold parabolicTime
      exact continuous_const.add (continuous_id.div_const R)
    have hcomp :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
        (M := M)
        hS.rm04Cont htime hmaps
    have hscale :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.const_smul (I := I)
        (M := M)
        R hcomp
    simpa [parabolicSolution_rm04 (I := I) S τ R hR] using hscale
  ricciNormSpace := by
    intro t ht x
    have hOld :
        MDifferentiableAt I 𝓘(Real, Real)
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t)) x :=
      hS.ricciNormSpace (parabolicTime τ R t) ht x
    have hscaled := hOld.const_smul (R⁻¹ * R⁻¹)
    have hfun :
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) t =
          (R⁻¹ * R⁻¹) • DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t) := by
      funext y
      have h := congrFun
        (congrFun (parabolicSolution_ricciNorm (I := I) S τ R hR) t) y
      rw [h]
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    simpa [hfun] using hscaled
  ricciNormGrad := by
    intro t ht x
    have hOld :
        MDiffAt (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            (S.metric (parabolicTime τ R t))
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t)) y) x :=
      hS.ricciNormGrad (parabolicTime τ R t) ht x
    have hscaled :
        MDiffAt (T% fun y : M =>
          (R⁻¹ * R⁻¹ * R⁻¹) •
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
              (S.metric (parabolicTime τ R t))
              (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t)) y) x := by
      simpa [Pi.smul_apply] using
        (mdifferentiableAt_const (I := I) (c := R⁻¹ * R⁻¹ * R⁻¹)).smul_section hOld
    have hpt : ∀ y : M,
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((parabolicSolution (I := I) S τ R hR).metric t)
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) t) y =
          (R⁻¹ * R⁻¹ * R⁻¹) •
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
              (S.metric (parabolicTime τ R t))
              (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t)) y := by
      intro y
      exact parabolicRicciNormGrad_eq (I := I) S hS τ R hR hτ ht y
    have htotal :
        (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((parabolicSolution (I := I) S τ R hR).metric t)
            (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (parabolicSolution (I := I) S τ R hR) t) y) =
          (T% fun y : M =>
            (R⁻¹ * R⁻¹ * R⁻¹) •
              DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
                (S.metric (parabolicTime τ R t))
              (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (parabolicTime τ R t)) y) := by
      funext y
      rw [hpt y]
    rw [htotal]
    exact hscaled

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
    [T2Space M] in
theorem parabolicBackward_parabolic_metric
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (t : Real) :
    ((parabolicBackwardFamily (I := I) (parabolicSolution (I := I) G τ R hR)
      τ R hR).metric t).inner = (G.metric t).inner := by
  funext x
  ext v w
  simp only [parabolicBackwardFamily, parabolicSolution, scaleMetric_inner]
  rw [parabolicTime_back (τ := τ) (R := R) (t := t) (ne_of_gt hR)]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hR), one_mul]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem parabolicBackward_parabolic_connection
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (t : Real) :
    (parabolicBackwardFamily (I := I) (parabolicSolution (I := I) G τ R hR)
      τ R hR).connection t = G.connection t := by
  simp [parabolicBackwardFamily, parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric, parabolicTime_back (τ := τ) (R := R)
      (t := t)
      (ne_of_gt hR)]

omit [SigmaCompactSpace M] in
theorem parabolicBackward_parabolic_ricci
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (t : Real) :
    (parabolicBackwardFamily (I := I) (parabolicSolution (I := I) G τ R hR)
      τ R hR).ricci t = G.ricci t := by
  simp [parabolicBackwardFamily, parabolicSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricRicci,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric,
    parabolicTime_back (τ := τ) (R := R) (t := t) (ne_of_gt hR)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
    [T2Space M] in
theorem parabolic_parabolicBackward_metric
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (s : Real) :
    ((parabolicSolution (I := I) (parabolicBackwardFamily (I := I) G τ R hR)
      τ R hR).metric s).inner = (G.metric s).inner := by
  funext x
  ext v w
  simp only [parabolicSolution, parabolicBackwardFamily, scaleMetric_inner]
  rw [parabolicBackward_time (τ := τ) (R := R) (s := s) (ne_of_gt hR)]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hR), one_mul]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem parabolic_parabolicBackward_connection
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (s : Real) :
    (parabolicSolution (I := I) (parabolicBackwardFamily (I := I) G τ R hR)
      τ R hR).connection s = G.connection s := by
  simp [parabolicSolution, parabolicBackwardFamily, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
    DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric, parabolicBackward_time (τ := τ) (R := R)
      (s := s)
      (ne_of_gt hR)]

omit [SigmaCompactSpace M] in
theorem parabolic_parabolicBackward_ricci
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R) (s : Real) :
    (parabolicSolution (I := I) (parabolicBackwardFamily (I := I) G τ R hR)
      τ R hR).ricci s = G.ricci s := by
  simp [parabolicSolution, parabolicBackwardFamily, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricRicci,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Connection.lcConn_scaleMetric,
    parabolicBackward_time (τ := τ) (R := R) (s := s) (ne_of_gt hR)]

def ParabolicScalarCurvatureScaling
    (scalar scalarR : Real -> M -> Real) (τ R : Real) : Prop :=
  forall s x, scalarR s x = R⁻¹ * scalar (parabolicTime τ R s) x

def ParabolicTraceFreeRicciNormSqScaling
    (q qR : Real -> M -> Real) (τ R : Real) : Prop :=
  forall s x, qR s x = (R⁻¹) ^ 2 * q (parabolicTime τ R s) x

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem parabolic_tracefree_ratio_invariant
    {scalar scalarR q qR : Real -> M -> Real}
    {τ R : Real} (hR : 0 < R)
    (hscalar : ParabolicScalarCurvatureScaling (M := M) scalar scalarR τ R)
    (hq : ParabolicTraceFreeRicciNormSqScaling (M := M) q qR τ R)
    (s : Real) (x : M) :
    qR s x / (scalarR s x) ^ 2 =
      q (parabolicTime τ R s) x / (scalar (parabolicTime τ R s) x) ^ 2 := by
  rw [hq s x, hscalar s x]
  field_simp [ne_of_gt hR]

section ParabolicLocalPullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners ℝ F G}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
variable [T2Space N] [SigmaCompactSpace N] [I.Boundaryless] [J.Boundaryless]

omit [SigmaCompactSpace N] in
theorem IsSolutionOn.parabolic_localPullback
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D) (τ R : ℝ) (hR : 0 < R) (hτ : τ ∈ D.carrier)
    (Φ : N → M) (hΦ : IsLocalDiffeomorph J I ∞ Φ) :
    IsSolutionOn (I := J)
      ((parabolicSolution (I := I) S τ R hR).localPullback Φ hΦ) (parabolicInterval D τ R hτ) :=
  (parabolicSolution_isSolutionOn (I := I) S hS τ R hR hτ).localPullback Φ hΦ

end ParabolicLocalPullback

end DifferentialGeometry.RicciFlow
