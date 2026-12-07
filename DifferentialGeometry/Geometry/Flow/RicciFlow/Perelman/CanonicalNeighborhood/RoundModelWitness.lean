module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness
public import DifferentialGeometry.Geometry.Metric.Ball
public import DifferentialGeometry.Geometry.Curvature.ConstantSectional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelClassification
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelCoveringBall
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarProfile

@[expose] public section

noncomputable section

section RoundSpaceFormWitness

set_option autoImplicit false

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped Manifold ContDiff ENNReal Topology
open scoped Bundle
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open _root_.Bundle _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem roundComponent_of_constantCurvature (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    [CompactSpace M] [ConnectedSpace M]
    (hcurv : ∀ (z : M) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (hscalar : ∀ z : M, metricScalarAt g z = 1)
    {eps : ℝ} (heps : 0 < eps) (x : M) :
    Nonempty (RoundComponent (SolutionOn.const g (RealTimeInterval.univ 0))
      eps x 0 Set.univ) := by
  have hsx : (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x = 1 := by
    change metricScalarAt g x = 1
    exact hscalar x
  have hQ : 0 < (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x := by
    rw [hsx]
    norm_num
  refine ⟨{
    Z := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    compact := inferInstance
    connected := inferInstance
    metric := g
    p := x
    scalar_one := hscalar
    constant_curvature := ?_
    map := PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) M
    source_eq := rfl
    target_eq := rfl
    center_eq := rfl
    Q_pos := hQ
    comparison := ?_
    metric_bounds := ?_ }⟩
  · intro z v w
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [hvec]
    exact hcurv z v w
  · convert Metric.Comparison.metricComparisonOnRefl (M := M) (g := fun _ => g) Set.univ
      ({0} : Set ℝ) (⌈eps⁻¹⌉₊) heps using 1
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    change (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x *
        g.inner y v w = g.inner y v w
    rw [hsx, one_mul]
  · intro z v
    have hmap : ((↑(PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) M).toPartialEquiv) :
        M → M) = id := by
      funext y
      rfl
    rw [hmap]
    simp only [SolutionOn.const_metric, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    rw [hsx, one_mul]
    have hnn : 0 ≤ g.inner z v v := metric_inner_self_nonneg g z v
    constructor <;> linarith

private theorem _root_.DifferentialGeometry.Geometry.Curvature.one_le_sqrt_three : (1 : ℝ) ≤ Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem exists_canonicalWitness_of_constantCurvature
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    [CompactSpace M] [ConnectedSpace M]
    (hcurv : ∀ (z : M) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (hscalar : ∀ z : M, metricScalarAt g z = 1)
    (x : M) {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness (SolutionOn.const g (RealTimeInterval.univ 0))
        eps C1 C2 x 0) := by
  obtain ⟨R, hRpos, hRball⟩ := DifferentialGeometry.Geometry.Metric.exists_ball_eq_univ_of_compact g x
  obtain ⟨RC⟩ := roundComponent_of_constantCurvature g hcurv hscalar heps x
  have hsx : (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x = 1 := by
    change metricScalarAt g x = 1
    exact hscalar x
  have hQ : 0 < (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x := by
    rw [hsx]
    exact zero_lt_one
  have hsall : ∀ y : M, (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 y = 1 := by
    intro y
    change metricScalarAt g y = 1
    exact hscalar y
  have hRnonneg : 0 ≤ R := hRpos.le
  refine ⟨max R 1, Real.sqrt 3, le_max_right _ _, _root_.DifferentialGeometry.Geometry.Curvature.one_le_sqrt_three, ?_⟩
  refine ⟨{
    Q_pos := hQ
    time_mem := Set.mem_univ 0
    eps_pos := heps
    eps_lt_one := heps_one
    domain := {
      carrier := Set.univ
      compact := isCompact_univ
      connected := isConnected_univ
      regular_closed := by simp
      boundary_chart := by
        intro y hy
        simp at hy }
    center_inside := by
      change x ∈ interior (Set.univ : Set M)
      simp
    radius := max R 1
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round
      (PreconnectedSpace.connectedComponent_eq_univ x).symm RC
    volume := by
      intro hv
      cases hv
    gradient := ?_
    time_derivative := ?_ }⟩
  · rw [hsx]
    simpa only [Real.sqrt_one, inv_one] using
      (le_max_right R 1)
  · rw [hsx]
    simp only [Real.sqrt_one, div_one, le_refl]
  · intro y hy
    exact Set.mem_univ y
  · intro y hy
    exact riemannianBallOf_mono (I := Topology.Manifold.ThreeSpaceModel) g x
      (by
        have h1 : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
        have h2 : max R 1 ≤ 2 * max R 1 := by
          simpa only [two_mul] using
            (le_add_of_nonneg_right h1 : max R 1 ≤ max R 1 + max R 1)
        exact (le_max_left R 1).trans h2)
      (hRball hy)
  · intro y hy
    rw [hsx, hsall y]
    constructor
    · simpa only [mul_one, one_mul] using inv_le_one_of_one_le₀ _root_.DifferentialGeometry.Geometry.Curvature.one_le_sqrt_three
    · simpa only [mul_one, one_mul] using _root_.DifferentialGeometry.Geometry.Curvature.one_le_sqrt_three
  · intro y hy
    have hnn : curvatureOperatorLowerBoundAt (I := Topology.Manifold.ThreeSpaceModel)
        ((SolutionOn.const g (RealTimeInterval.univ 0)).base.metric 0) y
        (metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := M)
          ((SolutionOn.const g (RealTimeInterval.univ 0)).base.metric 0) y) 0 := by
      change curvatureOperatorLowerBoundAt (I := Topology.Manifold.ThreeSpaceModel) g y
        (metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := M) g y) 0
      exact curvatureOperatorLowerBoundAt_of_constantCurvature g hcurv y
    have hbound := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (S := SolutionOn.const g (RealTimeInterval.univ 0)) (by simp [ThreeSpace]) 0 y hnn
    simpa only [hsall x, hsall y, one_mul] using hbound
  · intro v
    have h0 : scalarDifferential (I := Topology.Manifold.ThreeSpaceModel)
        (SolutionOn.const g (RealTimeInterval.univ 0)) 0 x v = 0 := by
      simp only [scalarDifferential]
      have h : (fun y : M =>
          (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 y) = fun _ => 1 := by
        funext y
        change metricScalarAt g y = 1
        exact hscalar y
      rw [h, mfderiv_const]
      rfl
    rw [h0]
    simp only [abs_zero]
    rw [hsall x]
    positivity
  · rw [hsall x]
    have h : (fun s : ℝ =>
        (SolutionOn.const g (RealTimeInterval.univ 0)).scalar s x) = fun _ => 1 := by
      funext s
      exact hsall x
    rw [h]
    simp

noncomputable def _root_.DifferentialGeometry.Geometry.Curvature.roundSphereQuotientUnitMetric
    (Dq : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3) :
    SmoothRiemannianMetric (𝓡 3) Dq.Q :=
  scaleMetric (I := 𝓡 3) (6 * Classical.choose Dq.gQuot_constPosSec)
    (by
      have h := (Classical.choose_spec Dq.gQuot_constPosSec).1
      positivity) Dq.gQuot

theorem exists_canonicalWitness_roundSphereQuotient
    (Dq : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3)
    (x : Dq.Q) {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness
        (SolutionOn.const (roundSphereQuotientUnitMetric Dq) (RealTimeInterval.univ 0))
        eps C1 C2 x 0) := by
  have hsurj : Function.Surjective Dq.proj := fun y =>
    ⟨_, (Dq.sectionAt y).proj_localSection ⟨y, (Dq.sectionAt y).mem_baseNeighborhood⟩⟩
  let : CompactSpace Dq.Q := hsurj.compactSpace Dq.proj_smooth.continuous
  let : ConnectedSpace Dq.Q := hsurj.connectedSpace Dq.proj_smooth.continuous
  have hcspec := Classical.choose_spec Dq.gQuot_constPosSec
  have hscalar : ∀ z : Dq.Q, metricScalarAt (roundSphereQuotientUnitMetric Dq) z = 1 := by
    intro z
    rw [roundSphereQuotientUnitMetric, metricScalarAt_scaleMetric,
      DifferentialGeometry.Geometry.RoundSphereQuotient.gQuot_metricScalarAt_eq_six_mul
        Dq hcspec.2 z]
    have hne : (6 * Classical.choose Dq.gQuot_constPosSec) ≠ 0 := by
      have h := hcspec.1
      positivity
    rw [inv_mul_cancel₀ hne]
  have hcurv : ∀ (z : Dq.Q) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel z),
      metricRm04At (roundSphereQuotientUnitMetric Dq) z (vec4 v w w v) =
        (1 / 6 : ℝ) * ((roundSphereQuotientUnitMetric Dq).inner z v v *
          (roundSphereQuotientUnitMetric Dq).inner z w w -
          ((roundSphereQuotientUnitMetric Dq).inner z v w) ^ 2) := by
    intro z v w
    rw [← metricRm04StandardAt_apply, roundSphereQuotientUnitMetric,
      DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, hcspec.2 z v w]
    simp only [scaleMetric_inner]
    ring
  exact exists_canonicalWitness_of_constantCurvature (roundSphereQuotientUnitMetric Dq)
    hcurv hscalar x heps heps_one

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end RoundSpaceFormWitness

section RoundModelWitness

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped Manifold ContDiff ENNReal Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem secLower_zero_of_shrinkingSphericalSpaceFormFlow
    (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    (hround : IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) P) :
    SecLower (P.S.base.metric 0) 0 Set.univ := by
  obtain ⟨T, hT, Dq, e, hmetric⟩ := hround
  intro y _ v w
  have ha : 0 < 4 * (T - 0) := by positivity
  have hm : P.S.base.metric 0 = scaleMetric (4 * (T - 0)) ha
      (Diffeomorph.pullbackMetricCross Dq.gQuot e) := hmetric 0 le_rfl
  have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 (I := Topology.Manifold.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> rfl
  rw [zero_mul, hvec, ← metricRm04StandardAt_apply, hm,
    DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, metricRm04Standard_pullbackCross, Dq.gQuot_sectional_one]
  apply mul_nonneg ha.le
  have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq Dq.gQuot (e y)
    (mfderiv Topology.Manifold.ThreeSpaceModel (𝓡 3) e y v) (mfderiv Topology.Manifold.ThreeSpaceModel (𝓡 3) e y w)
  nlinarith only [hcs]

theorem exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    (hround : IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) P)
    (hbase : PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) P 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ W : CanonicalWitness P.S eps
      (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) 2 P.basepoint 0, W.domain.carrier = Set.univ := by
  let Dia : ℝ := Real.pi / Real.sqrt (1 / 6)
  have hDia : 0 ≤ Dia := by dsimp [Dia]; positivity
  let C1 : ℝ := 2 * Dia + 1
  have hC1 : 1 ≤ C1 := by dsimp [C1]; linarith only [hDia]
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨RC⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow P hround le_rfl
    P.basepoint heps
  let _ : TopologicalSpace RC.Z := RC.topology
  let _ : ChartedSpace ThreeSpace RC.Z := RC.charted
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel ∞ RC.Z := RC.smooth
  let _ : T2Space RC.Z := RC.t2
  let _ : CompactSpace RC.Z := RC.compact
  let _ : ConnectedSpace RC.Z := RC.connected
  have hcont : Continuous (RC.map : RC.Z → P.M) := by
    apply continuousOn_univ.mp
    simpa only [RC.source_eq] using RC.map.contMDiffOn_toFun.continuousOn
  have hsurj : Function.Surjective (RC.map : RC.Z → P.M) := by
    intro y
    refine ⟨RC.map.symm y, RC.map.right_inv' ?_⟩
    rw [RC.target_eq]
    exact Set.mem_univ y
  let _ : CompactSpace P.M := hsurj.compactSpace hcont
  let _ : ConnectedSpace P.M := hsurj.connectedSpace hcont
  have hscalar : ∀ y : P.M, P.S.scalar 0 y = 1 := by
    intro y
    simpa using scalar_eq_of_normalized_shrinking_spherical_space_form_flow P hround hbase
      le_rfl y
  have hball : (Set.univ : Set P.M) ⊆
      riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) (P.S.base.metric 0) P.basepoint (2 * C1) := by
    intro y _
    obtain ⟨z, rfl⟩ := hsurj y
    have hd := metricDistance_le_of_roundComponent_edistDiameter
      roundComponent_edist_diameter_bound RC heps.le heps1 z
    rw [RC.center_eq, hscalar P.basepoint, Real.sqrt_one, div_one] at hd
    have hsqrt : Real.sqrt (1 + eps) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · linarith only [heps1]
    have hD : Metric.metricDistance (P.S.base.metric 0) P.basepoint (RC.map z) ≤ 2 * Dia :=
      hd.trans (mul_le_mul_of_nonneg_right hsqrt hDia)
    change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) (P.S.base.metric 0) P.basepoint (RC.map z) < _
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top
      (I := Topology.Manifold.ThreeSpaceModel) (P.S.base.metric 0) P.basepoint (RC.map z))).mpr
    change Metric.metricDistance (P.S.base.metric 0) P.basepoint (RC.map z) < 2 * C1
    dsimp [C1]
    linarith only [hD, hDia]
  have hsec : SecLower (P.S.base.metric 0) 0 Set.univ :=
    secLower_zero_of_shrinkingSphericalSpaceFormFlow P hround
  have hop := (secLower_iff_curvatureOperatorLowerBoundAt (P.S.base.metric 0)
    (by simp [ThreeSpace]) 0 Set.univ).mp hsec
  have hrm : ∀ y : P.M, Real.sqrt (FlowMetricBall.rmNormSq P.S 0 y) ≤ 2 := by
    intro y
    have h := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (S := P.S) (by simp [ThreeSpace]) 0 y (by
        simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
          metricRm04_apply] using hop y trivial)
    rw [hscalar y, mul_one] at h
    have hsqrt : Real.sqrt (3 : ℝ) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      norm_num
    exact h.trans hsqrt
  refine ⟨{
    Q_pos := by rw [hscalar P.basepoint]; norm_num
    time_mem := by change (0 : ℝ) ≤ 0; rfl
    eps_pos := heps
    eps_lt_one := heps1
    domain := {
      carrier := Set.univ
      compact := isCompact_univ
      connected := isConnected_univ
      regular_closed := by simp
      boundary_chart := by intro y hy; simp at hy }
    center_inside := by simp
    radius := C1
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := Set.subset_univ _
    inside_ball := hball
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round
      (PreconnectedSpace.connectedComponent_eq_univ P.basepoint).symm RC
    volume := by intro hv; cases hv
    gradient := ?_
    time_derivative := ?_ }, rfl⟩
  · simpa only [hscalar P.basepoint, Real.sqrt_one, inv_one] using hC1
  · rw [hscalar P.basepoint, Real.sqrt_one, div_one]
  · intro y _
    rw [hscalar P.basepoint, hscalar y]
    norm_num
  · intro y _
    simpa only [hscalar P.basepoint, mul_one] using hrm y
  · intro v
    have hfun : (fun y : P.M => P.S.scalar 0 y) = fun _ => 1 := funext hscalar
    have hz : scalarDifferential P.S 0 P.basepoint v = 0 := by
      unfold scalarDifferential
      rw [hfun, mfderiv_const]
      rfl
    rw [hz, abs_zero, hscalar P.basepoint]
    positivity
  · rw [scalar_derivWithin_terminal_of_normalized_shrinking_spherical_space_form_flow
      P hround hbase P.basepoint, hscalar P.basepoint]
    norm_num

theorem exists_canonicalWitness_of_shrinkingSphericalSpaceFormFlow
    (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    (hround : IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) P)
    (hbase : PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) P 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    Nonempty (CanonicalWitness P.S eps
      (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) 2 P.basepoint 0) := by
  obtain ⟨W, _⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    P hround hbase heps heps1
  exact ⟨W⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end RoundModelWitness

end
