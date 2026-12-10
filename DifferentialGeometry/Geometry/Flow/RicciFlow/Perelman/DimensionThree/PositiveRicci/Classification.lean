module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Classification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.EarlyTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Scale.Transfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.NoncollapseInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Blowup
public import DifferentialGeometry.Topology.ThreeManifold.Closed

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci



open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem hamilton_ball_rm
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M)
    (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q)
    {r : Real} (hr : 0 < r) (hrle : r ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (i : Nat) :
    (hamiltonRescaledBall (I := I) P Q hsel
      (DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow + i) r hr).IsRmControlled := by
  let j := DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow + i
  let B := hamiltonRescaledBall (I := I) P Q hsel j r hr
  change B.IsRmControlled
  unfold DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.IsRmControlled
  dsimp only [B, hamiltonRescaledBall, DimensionThree.PositiveRicci.hamiltonRescaledInitialTime]
  have hrsq : r ^ 2 ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2 := by
    nlinarith
      [mul_nonneg (sub_nonneg.mpr hrle)
        (add_nonneg hr.le DimensionThree.PositiveRicci.hamilton_reference_radius_pos.le)]
  constructor
  · intro t ht
    apply DimensionThree.PositiveRicci.Compactness.hamilton_shi_car (I := I) h0omega P hD Q hsel hwindow i
    refine ⟨?_, ht.2⟩
    dsimp only [DimensionThree.PositiveRicci.Compactness.hamiltonShiLeft]
    nlinarith [ht.1, hrsq, sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius]
  · intro t ht x _hx
    have htShi : t ∈ Set.Icc DimensionThree.PositiveRicci.Compactness.hamiltonShiLeft 0 := by
      refine ⟨?_, ht.2⟩
      dsimp only [DimensionThree.PositiveRicci.Compactness.hamiltonShiLeft]
      nlinarith [ht.1, hrsq, sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius]
    have hsq :=
      DimensionThree.PositiveRicci.Compactness.hamilton_shi_rm (I := I) P Q hsel hwindow hrm i t htShi x
    change r ^ 4 *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).metric t) x 4
          ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).rm04 t x) ≤ 1
    have hmul :=
      mul_le_mul_of_nonneg_left hsq (pow_nonneg hr.le 4)
    calc
      r ^ 4 *
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).metric t) x 4
              ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).rm04 t x)
          ≤ r ^ 4 * (100 : Real) ^ 2 := hmul
      _ ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 4 * (100 : Real) ^ 2 := by
        gcongr
      _ = 1 := by
        norm_num [DimensionThree.PositiveRicci.hamiltonReferenceRadius]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem hamilton_source_rm
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M)
    (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q)
    {r : Real} (hr : 0 < r) (hrle : r ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (i : Nat) :
    let X := DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
    let hzero : (0 : Real) ∈ X.D.carrier := by
      change (0 : Real) ∈ Set.Icc (-(DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2)) 0
      exact ⟨neg_nonpos.mpr (sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius), le_rfl⟩
    letI : TopologicalSpace (X.term i).M := (X.term i).topology
    letI : ChartedSpace H (X.term i).M := (X.term i).charted
    letI : IsManifold I ∞ (X.term i).M := (X.term i).smooth
    letI : IsManifold I 1 (X.term i).M :=
      IsManifold.of_le (I := I) (M := (X.term i).M) (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term i).M := by
      change IsManifold I ∞ (X.term i).M
      infer_instance
    letI : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
    letI : T2Space (X.term i).M := (X.term i).t2
    (PointedFlowData.baseFlowBall (I := I) (X.term i)
      hzero r hr).IsRmControlled := by
  let X := DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  let hzero : (0 : Real) ∈ X.D.carrier := by
    change (0 : Real) ∈ Set.Icc (-(DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2)) 0
    exact ⟨neg_nonpos.mpr (sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius), le_rfl⟩
  let : TopologicalSpace (X.term i).M := (X.term i).topology
  let : ChartedSpace H (X.term i).M := (X.term i).charted
  let : IsManifold I ∞ (X.term i).M := (X.term i).smooth
  let : IsManifold I 1 (X.term i).M :=
    IsManifold.of_le (I := I) (M := (X.term i).M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term i).M := by
    change IsManifold I ∞ (X.term i).M
    infer_instance
  let : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
  let : T2Space (X.term i).M := (X.term i).t2
  let B := PointedFlowData.baseFlowBall (I := I) (X.term i)
    hzero r hr
  change B.IsRmControlled
  unfold DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.IsRmControlled
  have hrsq : r ^ 2 ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2 := by
    nlinarith
      [mul_nonneg (sub_nonneg.mpr hrle)
        (add_nonneg hr.le DimensionThree.PositiveRicci.hamilton_reference_radius_pos.le)]
  constructor
  · intro t ht
    have ht' : t ∈ Set.Icc ((0 : Real) - r ^ 2) 0 := by
      simpa only [B, PointedFlowData.baseFlowBall] using ht
    change t ∈ Set.Icc (-(DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2)) 0
    exact ⟨by linarith [ht'.1, hrsq], ht'.2⟩
  · intro t ht x _hx
    have ht' : t ∈ Set.Icc ((0 : Real) - r ^ 2) 0 := by
      simpa only [B, PointedFlowData.baseFlowBall] using ht
    let j := DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow + i
    have htShi : t ∈ Set.Icc DimensionThree.PositiveRicci.Compactness.hamiltonShiLeft 0 := by
      refine ⟨?_, ht'.2⟩
      dsimp only [DimensionThree.PositiveRicci.Compactness.hamiltonShiLeft]
      linarith [ht'.1, hrsq, sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius]
    have hsq :=
      DimensionThree.PositiveRicci.Compactness.hamilton_shi_rm (I := I) P Q hsel hwindow hrm i t htShi x
    change r ^ 4 *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).metric t) x 4
          ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).rm04 t x) ≤ 1
    have hmul :=
      mul_le_mul_of_nonneg_left hsq (pow_nonneg hr.le 4)
    calc
      r ^ 4 *
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).metric t) x 4
              ((DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel j).rm04 t x)
          ≤ r ^ 4 * (100 : Real) ^ 2 := hmul
      _ ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 4 * (100 : Real) ^ 2 := by
        gcongr
      _ = 1 := by
        norm_num [DimensionThree.PositiveRicci.hamiltonReferenceRadius]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_hamilton_vol
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M)
    (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius) :
    ∃ V : FlowNoncollapsingScale (I := I)
        (DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow),
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.IsFlowNoncollapsingScaleBound (I := I) V := by
  classical
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank Real E) := ⟨by
    rw [hM.2.2.2]
    norm_num⟩
  have hsol : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) P.S P.D :=
    P.isSmooth.isSolution
  have hnlc :
      DifferentialGeometry.RicciFlow.Noncollapsing.NoLocalCollapsing P.S P.D DimensionThree.PositiveRicci.hamiltonReferenceRadius := by
    have htransport :
        ∀ (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
          (hD' : D =
            DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
              0 omega h0omega)
          (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
          DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) S D →
            DifferentialGeometry.RicciFlow.Noncollapsing.NoLocalCollapsing S D DimensionThree.PositiveRicci.hamiltonReferenceRadius := by
      intro D hD' S hS
      subst D
      exact DifferentialGeometry.RicciFlow.Perelman.no_local_open
        (I := I) (M := M) h0omega S hS hM.2.2.2 DimensionThree.PositiveRicci.hamilton_reference_radius_pos
    exact htransport P.D hD P.S hsol
  rcases hnlc with ⟨kappa, hkappa, hbelow⟩
  let X := DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  have hzero : (0 : Real) ∈ X.D.carrier := by
    change (0 : Real) ∈ Set.Icc (-(DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2)) 0
    exact ⟨neg_nonpos.mpr (sq_nonneg DimensionThree.PositiveRicci.hamiltonReferenceRadius), le_rfl⟩
  let c : Real := (2 * DimensionThree.PositiveRicci.hamiltonReferenceRadius ^ 2) / omega
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos
      (mul_pos (by norm_num) (sq_pos_of_pos DimensionThree.PositiveRicci.hamilton_reference_radius_pos)) h0omega
  let r : Real := min DimensionThree.PositiveRicci.hamiltonReferenceRadius (Real.sqrt c * DimensionThree.PositiveRicci.hamiltonReferenceRadius)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min DimensionThree.PositiveRicci.hamilton_reference_radius_pos
      (mul_pos (Real.sqrt_pos.2 hc) DimensionThree.PositiveRicci.hamilton_reference_radius_pos)
  have hrle : r ≤ DimensionThree.PositiveRicci.hamiltonReferenceRadius := by
    exact min_le_left _ _
  let V : FlowNoncollapsingScale (I := I) X :=
    { zero_mem := hzero
      kappa := kappa
      kappa_pos := hkappa
      radius := r
      radius_pos := hr }
  refine ⟨V, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i
    simpa only [V, X] using
      (hamilton_source_rm (I := I) h0omega P hD Q hsel hwindow hrm
        hr hrle i)
  · intro i
    let j := DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow + i
    have hj : DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
      simpa only [j] using
        Nat.le_add_right (DimensionThree.PositiveRicci.Compactness.hamiltonStart (I := I) P Q hsel hwindow) i
    have hbuf := DimensionThree.PositiveRicci.Compactness.hamiltonBuf_spec (I := I) P Q hsel hwindow j hj
    have hscale : 0 < DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j := hsel.1 j
    have htime := hsel.2.2.1 j
    rw [hD] at htime
    have hcscale : c ≤ DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j := by
      apply (div_le_iff₀ h0omega).2
      have hlt :
          DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j * Q.time j <
            DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j * omega :=
        mul_lt_mul_of_pos_left htime.2 hscale
      linarith
    have hsqrt :
        Real.sqrt c ≤
          Real.sqrt (DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j) :=
      Real.sqrt_le_sqrt hcscale
    have hradius :
        r ≤ Real.sqrt (DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j) * DimensionThree.PositiveRicci.hamiltonReferenceRadius := by
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right hsqrt DimensionThree.PositiveRicci.hamilton_reference_radius_pos.le)
    let B := hamiltonRescaledBall (I := I) P Q hsel j r hr
    have hRmB : B.IsRmControlled := by
      simpa only [B, j] using
        (hamilton_ball_rm (I := I) h0omega P hD Q hsel hwindow hrm
          hr hrle i)
    have hbelow_i :=
      DifferentialGeometry.RicciFlow.Perelman.parabolic_noncollapse
        (I := I) P.S (Q.time j)
        (DimensionThree.PositiveRicci.hamiltonBlowupScale (I := I) P Q j) hscale (hsel.2.2.1 j)
        kappa DimensionThree.PositiveRicci.hamiltonReferenceRadius hbelow
    have hkB : B.IsKappaNoncollapsed kappa :=
      hbelow_i.2 (DimensionThree.PositiveRicci.hamiltonRescaledInitialTime (I := I) P Q hsel j) B
        hradius hRmB
    with_unfolding_all
      exact hkB



end DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci

end

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci



open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

theorem hamilton_constant_positive_sectional_curvature_of_volume_noncollapse
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M)
    (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (hscalar : forall t : Real, t ∈ P.D.carrier →
      forall x : M, 0 < P.S.scalar t x)
    (hpinch : DimensionThree.PositiveRicci.hamiltonPinchingEstimate (I := I) P)
    (V : FlowNoncollapsingScale (I := I)
      (DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow))
    (hvol : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.IsFlowNoncollapsingScaleBound (I := I) V) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  classical
  let X := DimensionThree.PositiveRicci.Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  change FlowNoncollapsingScale (I := I) X at V
  change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.IsFlowNoncollapsingScaleBound (I := I) V at hvol
  have hcpl : Compactness.CheegerGromov.Pointed.SeqMetricComplete (I := I) (X.atZero (I := I)) := by
    refine ⟨?_⟩
    intro k
    change Compactness.CheegerGromov.Pointed.MetricComplete (I := I) ((X.term k).atTime (I := I) 0)
    dsimp only [Compactness.CheegerGromov.Pointed.MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term k).M ?_ ?_
    with_unfolding_all
      exact hM.1
  have hconn : forall k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    with_unfolding_all
      exact hM.2.1
  let hderiv : FlowCompactnessBounds (I := I) X :=
    DimensionThree.PositiveRicci.Compactness.hamiltonSourceCompactnessBounds (I := I) h0omega hM.1 P hD Q hsel hrm hwindow
  have hinj : FlowScaleInjectivityBound (I := I) X :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.flowInjOfVol (I := I) X hcpl hconn hderiv.atZeroGeom V hvol
  exact DimensionThree.PositiveRicci.hamilton_constant_positive_sectional_curvature_of_injectivity_radius_bound
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch hinj

theorem hamilton_constant_positive_sectional_curvature_of_pinching
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M)
    (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius)
    (hscalar : ∀ t : Real, t ∈ P.D.carrier →
      ∀ x : M, 0 < P.S.scalar t x)
    (hpinch : DimensionThree.PositiveRicci.hamiltonPinchingEstimate (I := I) P) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  obtain ⟨V, hV⟩ :=
    exists_hamilton_vol (I := I) h0omega hM P hD Q hsel hrm hwindow
  exact hamilton_constant_positive_sectional_curvature_of_volume_noncollapse
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch V hV

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem hamilton_admits_constant_positive_sectional_curvature
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hpos : admitsPositiveRicci (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank Real E) := ⟨by
    rw [hM.2.2.2]; norm_num⟩
  rcases hpos with ⟨g0, hg0⟩
  let : CompactSpace M := hM.1
  rcases DimensionThree.PositiveRicci.exists_hamilton_finite_time_flow_on_closed_open
      (I := I) (M := M) hM g0 hg0 with
    ⟨omega, h0omega, P, hD⟩
  have hnonnegative : DimensionThree.PositiveRicci.hamiltonRicciNonnegative (I := I) P omega :=
    DimensionThree.PositiveRicci.hamilton_ricci_nonnegative (I := I) (M := M) h0omega hM hg0 P hD
  have hscalarBlow : DimensionThree.PositiveRicci.hamiltonScalarBlowup (I := I) P :=
    DimensionThree.PositiveRicci.hamilton_scalar_blowup (I := I) (M := M) h0omega hM P hD hnonnegative
  rcases DimensionThree.PositiveRicci.exists_hamilton_blowup_point_sequence
      (I := I) (M := M) h0omega P hD hscalarBlow with
    ⟨Q, hsel⟩
  have hric : DimensionThree.PositiveRicci.hamiltonRescaledRicciNonnegative (I := I) P Q :=
    DimensionThree.PositiveRicci.hamilton_rescaled_ricci_nonnegative
      (I := I) (M := M) h0omega hM g0 hg0 P hD Q hsel
  have hpinch : DimensionThree.PositiveRicci.hamiltonPinchingEstimate (I := I) P :=
    DimensionThree.PositiveRicci.hamilton_pinching_implies_pinch_estimate
      (I := I) (M := M) h0omega hM g0 hg0 P hD
  have hrm : DimensionThree.PositiveRicci.hamiltonRiemannCurvatureBound (I := I) P Q :=
    DimensionThree.PositiveRicci.hamilton_rescaled_curvature_bound (I := I) (M := M) hM g0 P Q hsel hric
  have hwindow : DimensionThree.PositiveRicci.hamiltonWindow (I := I) P Q DimensionThree.PositiveRicci.hamiltonReferenceRadius :=
    DimensionThree.PositiveRicci.hamilton_reference_radius_window (I := I) P Q hsel
  have hscalar :
      ∀ t : Real, t ∈ P.D.carrier → ∀ x : M, 0 < P.S.scalar t x :=
    DimensionThree.PositiveRicci.hamilton_scalar_positive (I := I) (M := M) h0omega hM g0 hg0 P hD
  exact hamilton_constant_positive_sectional_curvature_of_pinching
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch



end DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci
