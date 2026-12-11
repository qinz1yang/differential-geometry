module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.Bound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Completeness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.BoundedGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Canonical.Compatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.Local
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci.Compactness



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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
def hamiltonCommonD :
    DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval :=
  DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed
    (-(hamiltonReferenceRadius ^ 2)) 0 (neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius))

def hamiltonShiLeft : Real :=
  -(2 * hamiltonReferenceRadius ^ 2)

noncomputable def hamiltonWinStart
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) : Nat :=
  Classical.choose hwindow

noncomputable def hamiltonBufStart
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q) : Nat :=
  Classical.choose (hsel.2.2.2.1 (2 * hamiltonReferenceRadius ^ 2))

noncomputable def hamiltonStart
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) : Nat :=
  max (hamiltonWinStart (I := I) P Q hwindow) (hamiltonBufStart (I := I) P Q hsel)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem hamiltonStart_spec
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    ∀ i : Nat, hamiltonStart (I := I) P Q hsel hwindow ≤ i →
      ∀ s : Real, -(hamiltonReferenceRadius ^ 2) ≤ s → s ≤ 0 →
        -(hamiltonBlowupScale (I := I) P Q i * Q.time i) ≤ s ∧ s ≤ 0 :=
  fun i hi s hs h0 =>
    Classical.choose_spec hwindow i
      (le_trans (Nat.le_max_left _ _) hi) s hs h0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamiltonBuf_spec
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    ∀ i : Nat, hamiltonStart (I := I) P Q hsel hwindow ≤ i →
      2 * hamiltonReferenceRadius ^ 2 ≤
        hamiltonBlowupScale (I := I) P Q i * Q.time i :=
  fun i hi =>
    Classical.choose_spec (hsel.2.2.2.1 (2 * hamiltonReferenceRadius ^ 2)) i
      (le_trans (Nat.le_max_right _ _) hi)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamilton_car_subset
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (i : Nat) :
    hamiltonCommonD.carrier ⊆
      (DifferentialGeometry.RicciFlow.parabolicInterval P.D
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hsel.2.2.1 (hamiltonStart (I := I) P Q hsel hwindow + i))).carrier := by
  intro s hs
  change s ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 at hs
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  have hj : hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
    simpa only [j] using
      Nat.le_add_right (hamiltonStart (I := I) P Q hsel hwindow) i
  have hw := hamiltonStart_spec (I := I) P Q hsel hwindow j hj s hs.1 hs.2
  rw [DifferentialGeometry.RicciFlow.parabolicInterval_carrier]
  change hamiltonRescaledTime (I := I) P Q j s ∈ P.D.carrier
  rw [hD]
  have hscale := hsel.1 j
  have htimeMem := hsel.2.2.1 j
  rw [hD] at htimeMem
  have hnum : 0 ≤ hamiltonBlowupScale (I := I) P Q j * Q.time j + s := by
    linarith [hw.1]
  have hlo : 0 ≤ hamiltonRescaledTime (I := I) P Q j s := by
    rw [show hamiltonRescaledTime (I := I) P Q j s =
        (hamiltonBlowupScale (I := I) P Q j * Q.time j + s) /
          hamiltonBlowupScale (I := I) P Q j by
      unfold hamiltonRescaledTime
      field_simp [ne_of_gt hscale]]
    exact div_nonneg hnum hscale.le
  have hsdiv : s / hamiltonBlowupScale (I := I) P Q j ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hw.2 hscale.le
  have hhi : hamiltonRescaledTime (I := I) P Q j s < omega := by
    unfold hamiltonRescaledTime
    linarith [htimeMem.2, hsdiv]
  exact ⟨hlo, hhi⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamilton_regularity_subset
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (i : Nat) :
    hamiltonCommonD.regular ⊆
      (DifferentialGeometry.RicciFlow.parabolicInterval P.D
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hsel.2.2.1 (hamiltonStart (I := I) P Q hsel hwindow + i))).regular := by
  intro s hs
  change s ∈ Set.Ioo (-(hamiltonReferenceRadius ^ 2)) 0 at hs
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  have hj : hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
    simpa only [j] using
      Nat.le_add_right (hamiltonStart (I := I) P Q hsel hwindow) i
  have hw0 :=
    hamiltonStart_spec (I := I) P Q hsel hwindow j hj (-(hamiltonReferenceRadius ^ 2))
      le_rfl (neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius))
  rw [DifferentialGeometry.RicciFlow.parabolicInterval_regular]
  change hamiltonRescaledTime (I := I) P Q j s ∈ P.D.regular
  rw [hD]
  have hscale := hsel.1 j
  have htimeMem := hsel.2.2.1 j
  rw [hD] at htimeMem
  have hnum : 0 < hamiltonBlowupScale (I := I) P Q j * Q.time j + s := by
    linarith [hw0.1, hs.1]
  have hlo : 0 < hamiltonRescaledTime (I := I) P Q j s := by
    rw [show hamiltonRescaledTime (I := I) P Q j s =
        (hamiltonBlowupScale (I := I) P Q j * Q.time j + s) /
          hamiltonBlowupScale (I := I) P Q j by
      unfold hamiltonRescaledTime
      field_simp [ne_of_gt hscale]]
    exact div_pos hnum hscale
  have hsdiv : s / hamiltonBlowupScale (I := I) P Q j < 0 :=
    div_neg_of_neg_of_pos hs.2 hscale
  have hhi : hamiltonRescaledTime (I := I) P Q j s < omega := by
    unfold hamiltonRescaledTime
    linarith [htimeMem.2, hsdiv]
  exact ⟨hlo, hhi⟩

noncomputable def hamiltonSourceSequence
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    PointedFlowSeq.{u, uE, uH} (I := I) where
  D := hamiltonCommonD
  term := fun i =>
    { M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := Q.point (hamiltonStart (I := I) P Q hsel hwindow + i)
      S :=
        (hamiltonRescaledSolution (I := I) P Q hsel
          (hamiltonStart (I := I) P Q hsel hwindow + i))
      isSolution :=
        DifferentialGeometry.RicciFlow.isSolutionOn_timeRestrict (I := I)
          (DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
            P.isSmooth.isSolution
            (Q.time (hamiltonStart (I := I) P Q hsel hwindow + i))
            (hamiltonBlowupScale (I := I) P Q
              (hamiltonStart (I := I) P Q hsel hwindow + i))
            (hsel.1 (hamiltonStart (I := I) P Q hsel hwindow + i))
            (hsel.2.2.1 (hamiltonStart (I := I) P Q hsel hwindow + i)))
          (hamilton_car_subset (I := I) h0omega P hD Q hsel hwindow i)
          (hamilton_regularity_subset (I := I) h0omega P hD Q hsel hwindow i) }

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem sourceSeq_carrier
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier =
      Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem sourceSeq_regular
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.regular =
      Set.Ioo (-(hamiltonReferenceRadius ^ 2)) 0 := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamilton_shi_car
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (i : Nat) :
    Set.Icc hamiltonShiLeft 0 ⊆
      (DifferentialGeometry.RicciFlow.parabolicInterval P.D
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hsel.2.2.1 (hamiltonStart (I := I) P Q hsel hwindow + i))).carrier := by
  intro s hs
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  have hj : hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
    simpa only [j] using
      Nat.le_add_right (hamiltonStart (I := I) P Q hsel hwindow) i
  have hbuf := hamiltonBuf_spec (I := I) P Q hsel hwindow j hj
  rw [DifferentialGeometry.RicciFlow.parabolicInterval_carrier]
  change hamiltonRescaledTime (I := I) P Q j s ∈ P.D.carrier
  rw [hD]
  have hscale := hsel.1 j
  have htimeMem := hsel.2.2.1 j
  rw [hD] at htimeMem
  have hsleft : -(2 * hamiltonReferenceRadius ^ 2) ≤ s := by
    simpa only [hamiltonShiLeft] using hs.1
  have hnum : 0 ≤ hamiltonBlowupScale (I := I) P Q j * Q.time j + s := by
    linarith [hsleft]
  have hlo : 0 ≤ hamiltonRescaledTime (I := I) P Q j s := by
    rw [show hamiltonRescaledTime (I := I) P Q j s =
        (hamiltonBlowupScale (I := I) P Q j * Q.time j + s) /
          hamiltonBlowupScale (I := I) P Q j by
      unfold hamiltonRescaledTime
      field_simp [ne_of_gt hscale]]
    exact div_nonneg hnum hscale.le
  have hsdiv : s / hamiltonBlowupScale (I := I) P Q j ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hs.2 hscale.le
  have hhi : hamiltonRescaledTime (I := I) P Q j s < omega := by
    unfold hamiltonRescaledTime
    linarith [htimeMem.2, hsdiv]
  exact ⟨hlo, hhi⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamilton_shi_regularity
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (i : Nat) :
    Set.Ioc hamiltonShiLeft 0 ⊆
      (DifferentialGeometry.RicciFlow.parabolicInterval P.D
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + i))
        (hsel.2.2.1 (hamiltonStart (I := I) P Q hsel hwindow + i))).regular := by
  intro s hs
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  have hj : hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
    simpa only [j] using
      Nat.le_add_right (hamiltonStart (I := I) P Q hsel hwindow) i
  have hbuf := hamiltonBuf_spec (I := I) P Q hsel hwindow j hj
  rw [DifferentialGeometry.RicciFlow.parabolicInterval_regular]
  change hamiltonRescaledTime (I := I) P Q j s ∈ P.D.regular
  rw [hD]
  have hscale := hsel.1 j
  have htimeMem := hsel.2.2.1 j
  rw [hD] at htimeMem
  have hsleft : -(2 * hamiltonReferenceRadius ^ 2) < s := by
    simpa only [hamiltonShiLeft] using hs.1
  have hnum : 0 < hamiltonBlowupScale (I := I) P Q j * Q.time j + s := by
    linarith [hsleft]
  have hlo : 0 < hamiltonRescaledTime (I := I) P Q j s := by
    rw [show hamiltonRescaledTime (I := I) P Q j s =
        (hamiltonBlowupScale (I := I) P Q j * Q.time j + s) /
          hamiltonBlowupScale (I := I) P Q j by
      unfold hamiltonRescaledTime
      field_simp [ne_of_gt hscale]]
    exact div_pos hnum hscale
  have hsdiv : s / hamiltonBlowupScale (I := I) P Q j ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hs.2 hscale.le
  have hhi : hamiltonRescaledTime (I := I) P Q j s < omega := by
    unfold hamiltonRescaledTime
    linarith [htimeMem.2, hsdiv]
  exact ⟨hlo, hhi⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hamilton_shi_rm
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (i : Nat) :
    ∀ s ∈ Set.Icc hamiltonShiLeft 0, ∀ x : M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          ((hamiltonRescaledSolution (I := I) P Q hsel
            (hamiltonStart (I := I) P Q hsel hwindow + i)).metric s) x 4
          ((hamiltonRescaledSolution (I := I) P Q hsel
            (hamiltonStart (I := I) P Q hsel hwindow + i)).rm04 s x) ≤
        (100 : Real) ^ 2 := by
  intro s hs x
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  have hj : hamiltonStart (I := I) P Q hsel hwindow ≤ j := by
    simpa only [j] using
      Nat.le_add_right (hamiltonStart (I := I) P Q hsel hwindow) i
  have hbuf := hamiltonBuf_spec (I := I) P Q hsel hwindow j hj
  have hsleft : -(2 * hamiltonReferenceRadius ^ 2) ≤ s := by
    simpa only [hamiltonShiLeft] using hs.1
  have hleft :
      -(hamiltonBlowupScale (I := I) P Q j * Q.time j) ≤ s := by
    linarith
  have hold := hrm j s x hleft hs.2
  have hold' :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          (P.S.metric (DifferentialGeometry.RicciFlow.parabolicTime
            (Q.time j) (hamiltonBlowupScale (I := I) P Q j) s)) x 4
          (P.S.rm04 (DifferentialGeometry.RicciFlow.parabolicTime
            (Q.time j) (hamiltonBlowupScale (I := I) P Q j) s) x) ≤
        (100 : Real) ^ 2 *
          (hamiltonBlowupScale (I := I) P Q j) ^ 2 := by
    rw [show DifferentialGeometry.RicciFlow.parabolicTime
      (Q.time j) (hamiltonBlowupScale (I := I) P Q j) s =
        Q.time j + s / hamiltonBlowupScale (I := I) P Q j by rfl]
    simpa [hamiltonRiemannNormSq, hamiltonSolution, hamiltonRescaledTime] using hold
  have hscale := hsel.1 j
  have hmul := mul_le_mul_of_nonneg_left hold'
    (sq_nonneg (hamiltonBlowupScale (I := I) P Q j)⁻¹)
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
      ((hamiltonRescaledSolution (I := I) P Q hsel j).metric s) x 4
      ((hamiltonRescaledSolution (I := I) P Q hsel j).rm04 s x) ≤
    (100 : Real) ^ 2
  unfold hamiltonRescaledSolution
  rw [DifferentialGeometry.RicciFlow.parabolicRmNormSq]
  calc
    (hamiltonBlowupScale (I := I) P Q j)⁻¹ ^ 2 *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          (P.S.metric (DifferentialGeometry.RicciFlow.parabolicTime
            (Q.time j) (hamiltonBlowupScale (I := I) P Q j) s)) x 4
          (P.S.rm04 (DifferentialGeometry.RicciFlow.parabolicTime
            (Q.time j) (hamiltonBlowupScale (I := I) P Q j) s) x) ≤
      (hamiltonBlowupScale (I := I) P Q j)⁻¹ ^ 2 *
        ((100 : Real) ^ 2 *
          (hamiltonBlowupScale (I := I) P Q j) ^ 2) := hmul
    _ = (100 : Real) ^ 2 := by
      field_simp [ne_of_gt hscale]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem hamilton_win_equiv
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q) :
    ∃ A Bmax : Real, 0 ≤ A ∧ 1 ≤ Bmax ∧
      (∀ t : Real, t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0 ≤ Bmax) ∧
      ∀ i : Nat,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) Set.univ
          (-(hamiltonReferenceRadius ^ 2)) 0
          ((hamiltonRescaledSolution (I := I) P Q hsel
            (hamiltonStart (I := I) P Q hsel hwindow + i)).metric 0)
          (fun _ t ↦
            (hamiltonRescaledSolution (I := I) P Q hsel
              (hamiltonStart (I := I) P Q hsel hwindow + i)).metric t)
          (fun t ↦ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0) := by
  let C : Real := (100 : Real) ^ 2
  let A : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt C
  let timeRadius : Real := hamiltonReferenceRadius ^ 2
  let Bmax : Real := Real.exp (2 * A * timeRadius)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hRadius : 0 ≤ timeRadius := by
    dsimp only [timeRadius]
    positivity
  have hBmax : 1 ≤ Bmax := by
    dsimp only [Bmax]
    exact Real.one_le_exp
      (mul_nonneg (mul_nonneg (by norm_num) hA) hRadius)
  have habs : ∀ t : Real, t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
      |t| ≤ timeRadius := by
    intro t ht
    rw [abs_of_nonpos ht.2]
    dsimp only [timeRadius]
    nlinarith [ht.1]
  have hB : ∀ t : Real, t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0 ≤ Bmax := by
    intro t ht
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor]
    simp only [one_mul, sub_zero]
    dsimp only [Bmax]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (habs t ht)
      (mul_nonneg (by norm_num) hA)
  refine ⟨A, Bmax, hA, hBmax, hB, ?_⟩
  intro i
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  let Draw := DifferentialGeometry.RicciFlow.parabolicInterval P.D
    (Q.time j) (hamiltonBlowupScale (I := I) P Q j)
    (hsel.2.2.1 j)
  let Sraw : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := I) (M := M) :=
    hamiltonRescaledSolution (I := I) P Q hsel j
  have hraw : DifferentialGeometry.RicciFlow.IsSolutionOn
      (I := I) Sraw Draw := by
    exact DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
      P.isSmooth.isSolution (Q.time j)
      (hamiltonBlowupScale (I := I) P Q j)
      (hsel.1 j) (hsel.2.2.1 j)
  let Sseq : Nat → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := I) (M := M) := fun _ ↦ Sraw
  have hSseq : ∀ n : Nat,
      DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) (Sseq n) _ :=
    fun _ ↦ hraw
  have hcarrier : Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ⊆ Draw.carrier := by
    intro t ht
    apply hamilton_shi_car (I := I) h0omega P hD Q hsel hwindow i
    refine ⟨?_, ht.2⟩
    dsimp only [hamiltonShiLeft]
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos, ht.1]
  have hregular : Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ⊆ Draw.regular := by
    intro t ht
    apply hamilton_shi_regularity (I := I) h0omega P hD Q hsel hwindow i
    refine ⟨?_, ht.2⟩
    dsimp only [hamiltonShiLeft]
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos, ht.1]
  have hquad :=
    DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions
      (I := I)
      Sseq Set.univ (-(hamiltonReferenceRadius ^ 2)) 0 C
    (fun _ t ht x _hx ↦ by
      simpa only [Sseq, Sraw, C, j] using
        hamilton_shi_rm (I := I) P Q hsel hwindow hrm i t
          (by
            refine ⟨?_, ht.2⟩
            dsimp only [hamiltonShiLeft]
            nlinarith [sq_pos_of_pos hamilton_reference_radius_pos, ht.1])
          x)
  have hequiv0 : ∀ n : Nat,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ
        (Sraw.metric 0) ((Sseq n).metric 0) 1 := by
    intro n
    refine ⟨le_rfl, ?_⟩
    intro x _hx v
    simp only [Sseq, inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hzero : (0 : Real) ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 :=
    ⟨neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius), le_rfl⟩
  have hequiv :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metric_uniform_equivalent_on_window_of_solutions (I := I)
      Sseq hSseq Set.univ (-(hamiltonReferenceRadius ^ 2)) 0 0 1 A
      (Sraw.metric 0) hregular hzero le_rfl hA hequiv0 hquad.2
  simpa only [Sseq, Sraw, j] using hequiv

private theorem hamilton_win_shi
    {omega : Real} (h0omega : 0 < omega)
    (hcompact : CompactSpace M)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q) :
    ∀ N : Nat, ∃ KShi : Real, 0 ≤ KShi ∧
      ∀ i : Nat,
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I) Set.univ
          (-(hamiltonReferenceRadius ^ 2)) 0
          (fun _ t ↦
            (hamiltonRescaledSolution (I := I) P Q hsel
              (hamiltonStart (I := I) P Q hsel hwindow + i)).metric t)
          N KShi := by
  let : CompactSpace M := hcompact
  intro N
  let KShi : Real :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.shiOpenConst (Module.finrank Real E) ((100 : Real) ^ 2)
      hamiltonShiLeft (-(hamiltonReferenceRadius ^ 2)) 0 N
  refine ⟨KShi, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.shiOpenConst_nonneg _ _ _ _ _ _, ?_⟩
  intro i
  let j := hamiltonStart (I := I) P Q hsel hwindow + i
  let Draw := DifferentialGeometry.RicciFlow.parabolicInterval P.D
    (Q.time j) (hamiltonBlowupScale (I := I) P Q j)
    (hsel.2.2.1 j)
  let Sraw : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := I) (M := M) :=
    hamiltonRescaledSolution (I := I) P Q hsel j
  have hraw : DifferentialGeometry.RicciFlow.IsSolutionOn
      (I := I) Sraw Draw := by
    exact DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
      P.isSmooth.isSolution (Q.time j)
      (hamiltonBlowupScale (I := I) P Q j)
      (hsel.1 j) (hsel.2.2.1 j)
  let Fraw : PointedFlowData (I := I) Draw :=
    { M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := Q.point j
      S := Sraw
      isSolution := hraw }
  have hcomplete :
      Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (Fraw.atTime (I := I) hamiltonShiLeft) := by
    dsimp only [Compactness.CheegerGromov.Pointed.MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact Fraw.M ?_ ?_
    simpa only [Fraw] using hcompact
  have halphaBeta : hamiltonShiLeft < -(hamiltonReferenceRadius ^ 2) := by
    dsimp only [hamiltonShiLeft]
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos]
  have hbetaZero : -(hamiltonReferenceRadius ^ 2) ≤ (0 : Real) :=
    neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius)
  have hShi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.movingShi_of_bound (I := I) Fraw
    halphaBeta hbetaZero
    (hamilton_shi_car (I := I) h0omega P hD Q hsel hwindow i)
    (hamilton_shi_regularity (I := I) h0omega P hD Q hsel hwindow i)
    hcomplete (by positivity : (0 : Real) ≤ (100 : Real) ^ 2)
    (by
      intro t ht x
      change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          (Sraw.metric t) x 4 (Sraw.rm04 t x) ≤
        (100 : Real) ^ 2
      simpa only [Sraw, j, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
        hamilton_shi_rm (I := I) P Q hsel hwindow hrm i t ht x)
    N
  simpa only [Fraw, Sraw, j, KShi] using hShi

omit [NeZero (Module.finrank Real E)] in
theorem hamilton_source_chart_jet_bound
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    {P₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) P₀ subseq)
    {R : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      SmoothRiemannianMetric I P₀.M}
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (I := I) Φ} {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)
    (k r : Nat) (x₀ : P₀.M) (i j : Fin (Module.finrank Real E))
    {C : Set E}
    (hCtarget : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      C ⊆ (extChartAt I x₀).target)
    (hCgrow : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      (extChartAt I x₀).symm '' C ⊆ bf.grow k) :
    letI : TopologicalSpace P₀.M := P₀.topology
    letI : ChartedSpace H P₀.M := P₀.charted
    letI : T2Space P₀.M := P₀.t2
    letI : IsManifold I ∞ P₀.M := P₀.smooth
    ContinuousOn
      (fun p : Real × E =>
        iteratedFDeriv Real r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I)
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt (I := I) Φ R bf hsrc k p.1) x₀ i j) p.2)
      (Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ×ˢ C) := by
  let X := hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  change PointedCGHMaps (I := I) X P₀ subseq at Φ
  let : TopologicalSpace P₀.M := P₀.topology
  let : ChartedSpace H P₀.M := P₀.charted
  let : T2Space P₀.M := P₀.t2
  let : IsManifold I ∞ P₀.M := P₀.smooth
  let : SigmaCompactSpace P₀.M := P₀.sigmaCompact
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M)
      (n := (∞ : WithTop ℕ∞)) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M)
      (n := (∞ : WithTop ℕ∞)) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) :=
    sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) :=
    sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) :=
    sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
    sourceDomSmooth (I := I) Φ k
  let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
      (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : SigmaCompactSpace ↥(targetOpen (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k (htgt k)
  let : T2Space ↥(targetOpen (I := I) Φ k) :=
    targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(targetOpen (I := I) Φ k))
      (n := (∞ : WithTop ℕ∞)) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
      ↥(targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (TargetDomain (I := I) Φ k) :=
    targetDomTop (I := I) Φ k
  let : ChartedSpace H (TargetDomain (I := I) Φ k) :=
    targetDomCharted (I := I) Φ k
  let : T2Space (TargetDomain (I := I) Φ k) :=
    targetDomT2 (I := I) Φ k
  let : IsManifold I ∞ (TargetDomain (I := I) Φ k) :=
    targetDomSmooth (I := I) Φ k
  let : IsManifold I 1 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
      (TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (TargetDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (TargetDomain (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k (htgt k)
  let j₀ := hamiltonStart (I := I) P Q hsel hwindow + subseq k
  let Draw := DifferentialGeometry.RicciFlow.parabolicInterval P.D
    (Q.time j₀) (hamiltonBlowupScale (I := I) P Q j₀)
    (hsel.2.2.1 j₀)
  let Sraw : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := I) (M := (X.term (subseq k)).M) := by
    change DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := I) (M := M)
    exact hamiltonRescaledSolution (I := I) P Q hsel j₀
  have hraw : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) Sraw Draw := by
    change DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
      (hamiltonRescaledSolution (I := I) P Q hsel j₀) _
    exact DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
      P.isSmooth.isSolution (Q.time j₀)
      (hamiltonBlowupScale (I := I) P Q j₀)
      (hsel.1 j₀) (hsel.2.2.1 j₀)
  let S := DifferentialGeometry.RicciFlow.solutionOnPullback (I := I)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := I) Sraw (targetOpen (I := I) Φ k))
    (sourceTargetDiff (I := I) Φ k)
  have hS : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) S Draw := by
    exact DifferentialGeometry.RicciFlow.isSolutionOn_pullback (I := I)
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := I) Sraw (targetOpen (I := I) Φ k))
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen (I := I) Sraw hraw
        (targetOpen (I := I) Φ k))
      (sourceTargetDiff (I := I) Φ k)
  have hreg : Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ⊆
      Draw.regular := by
    intro t ht
    apply hamilton_shi_regularity (I := I) h0omega P hD Q hsel hwindow (subseq k)
    refine ⟨?_, ht.2⟩
    dsimp only [hamiltonShiLeft]
    have htleft := ht.1
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos]
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.gSeqJet_of_solution (Φ := Φ) (R := R) (bf := bf)
    (hsrc := hsrc) k S hS hreg
  · intro t x v w
    rfl
  · exact hCtarget
  · exact hCgrow

omit [NeZero (Module.finrank Real E)] in
theorem hamilton_limit_chart_jets_continuous
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    {P₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) P₀ subseq)
    {R : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      SmoothRiemannianMetric I P₀.M}
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (I := I) Φ} {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc (-(hamiltonReferenceRadius ^ 2)) 0) :
    letI : TopologicalSpace P₀.M := P₀.topology
    letI : ChartedSpace H P₀.M := P₀.charted
    letI : T2Space P₀.M := P₀.t2
    letI : IsManifold I ∞ P₀.M := P₀.smooth
    ∀ (r : Nat) (x₀ : P₀.M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × E =>
          iteratedFDeriv Real r
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
              (I := I) (co.gInf p.1) x₀ i j) p.2)
        (Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ×ˢ
          interior (extChartAt I x₀).target) := by
  let : TopologicalSpace P₀.M := P₀.topology
  let : ChartedSpace H P₀.M := P₀.charted
  let : T2Space P₀.M := P₀.t2
  let : IsManifold I ∞ P₀.M := P₀.smooth
  let : SigmaCompactSpace P₀.M := P₀.sigmaCompact
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.gramJets_of_stage (I := I) (Φ := Φ) co
  intro r x₀ i j C hCc hCtgt
  let K : Set P₀.M := (extChartAt I x₀).symm '' C
  have hKc : IsCompact K := by
    dsimp only [K]
    exact hCc.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) x₀).mono hCtgt)
  obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover K hKc
  filter_upwards [Filter.eventually_ge_atTop kgrow] with k hk
  apply hamilton_source_chart_jet_bound (I := I) (htgt := htgt) h0omega P hD Q hsel hwindow Φ
    (co.φ k) r x₀ i j hCtgt
  simpa only [K] using hkgrow (co.φ k) (hk.trans (co.strictMono.id_le k))

omit [NeZero (Module.finrank ℝ E)] in
theorem hamilton_limit_chart_gram_smooth
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    {P₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) P₀ subseq)
    {R : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      SmoothRiemannianMetric I P₀.M}
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (I := I) Φ} {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc (-(hamiltonReferenceRadius ^ 2)) 0) :
    letI : TopologicalSpace P₀.M := P₀.topology
    letI : ChartedSpace H P₀.M := P₀.charted
    letI : T2Space P₀.M := P₀.t2
    letI : IsManifold I ∞ P₀.M := P₀.smooth
    ∀ (x₀ : P₀.M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × P₀.M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
            (I := I) (co.gInf p.1) x₀ p.2 i j)
        (Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let : TopologicalSpace P₀.M := P₀.topology
  let : ChartedSpace H P₀.M := P₀.charted
  let : T2Space P₀.M := P₀.t2
  let : IsManifold I ∞ P₀.M := P₀.smooth
  let : SigmaCompactSpace P₀.M := P₀.sigmaCompact
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.gramSmoothIcc (htgt := htgt) (I := I) (Φ := Φ)
    (neg_lt_zero.mpr (sq_pos_of_pos hamilton_reference_radius_pos))
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl
  · exact hamilton_limit_chart_jets_continuous (htgt := htgt) (I := I) h0omega P hD Q hsel hwindow Φ co

omit [NeZero (Module.finrank ℝ E)] in
theorem hamilton_limit_is_solution
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    {P₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) P₀ subseq)
    {R : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      SmoothRiemannianMetric I P₀.M}
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (I := I) Φ} {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc (-(hamiltonReferenceRadius ^ 2)) 0) :
    letI : TopologicalSpace P₀.M := P₀.topology
    letI : ChartedSpace H P₀.M := P₀.charted
    letI : T2Space P₀.M := P₀.t2
    letI : IsManifold I ∞ P₀.M := P₀.smooth
    letI : SigmaCompactSpace P₀.M := P₀.sigmaCompact
    DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
      ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
          (I := I) (M := P₀.M)) (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D := by
  let : TopologicalSpace P₀.M := P₀.topology
  let : ChartedSpace H P₀.M := P₀.charted
  let : T2Space P₀.M := P₀.t2
  let : IsManifold I ∞ P₀.M := P₀.smooth
  let : SigmaCompactSpace P₀.M := P₀.sigmaCompact
  let J : Set Real := Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0
  have hJlt : -(hamiltonReferenceRadius ^ 2) < (0 : Real) :=
    neg_lt_zero.mpr (sq_pos_of_pos hamilton_reference_radius_pos)
  have hJ : UniqueDiffOn Real J := by
    simpa only [J] using uniqueDiffOn_Icc hJlt
  have hcarrier :
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier = J := by
    simpa only [J] using sourceSeq_carrier (I := I) h0omega P hD Q hsel hwindow
  have hcarrierSub :
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier ⊆ J := by
    simpa only [hcarrier] using (Set.Subset.rfl : J ⊆ J)
  have hjoint := hamilton_limit_chart_gram_smooth (htgt := htgt) (I := I) h0omega P hD Q hsel hwindow Φ co
  have hsmooth :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.metricSmooth (htgt := htgt) (I := I) (Φ := Φ) hcarrier co
  have hpde : ∀ t ∈
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.regular,
      ∀ (x : P₀.M) (v w : TangentSpace I x),
        HasDerivAt (fun s : Real => (co.gInf s).inner x v w)
          ((-2 : Real) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor
              (I := I) (co.gInf t) x v w) t := by
    intro t ht x v w
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.metricPDE_regular (htgt := htgt) (I := I) (Φ := Φ)
      hcarrierSub co ht x v w
  have hscalarCont :
      ContinuousOn
        (fun q : Real × P₀.M =>
          DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (co.gInf q.1) q.2)
        ((hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier ×ˢ
          (Set.univ : Set P₀.M)) := by
    simpa only [hcarrier, J] using
      DifferentialGeometry.Geometry.Curvature.scalarCont_of_joint
        (I := I) co.gInf J hjoint
  have hscalarTime : ∀ t ∈
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier,
      ∀ x : P₀.M,
        DifferentiableWithinAt Real
          (fun s : Real =>
            DifferentialGeometry.Geometry.Curvature.metricScalarAt
              (I := I) (co.gInf s) x)
          (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier t := by
    intro t ht x
    have htJ : t ∈ J := hcarrier ▸ ht
    have htime :=
      DifferentialGeometry.Geometry.Curvature.scalarTime_of_joint
        (I := I) co.gInf J hJ hjoint t htJ x
    simpa only [hcarrier] using htime
  have hricciCont :=
    (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
      (I := I) co.gInf J hjoint).1
  have hrm04Cont := DifferentialGeometry.Geometry.Curvature.rm04Cont_of_joint
    (I := I) co.gInf J hjoint
  apply DifferentialGeometry.RicciFlow.isSolutionOn_of_reg
    (I := I) co.gInf hsmooth hpde hscalarCont hscalarTime
  · simpa only [hcarrier] using hricciCont
  · simpa only [hcarrier] using hrm04Cont

noncomputable def hamiltonSourceCompactnessBounds
    {omega : Real} (h0omega : 0 < omega)
    (hcompact : CompactSpace M)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    FlowCompactnessBounds (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) := by
  classical
  letI : CompactSpace M := hcompact
  let X := hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  let Cderiv : Nat -> Real := fun k =>
    Real.sqrt
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.rmOpenBound (Module.finrank Real E) ((100 : Real) ^ 2)
        hamiltonShiLeft (-(hamiltonReferenceRadius ^ 2)) 0 k k)
  have halphaBeta : hamiltonShiLeft < -(hamiltonReferenceRadius ^ 2) := by
    dsimp only [hamiltonShiLeft]
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos]
  have hbetaZero : -(hamiltonReferenceRadius ^ 2) ≤ (0 : Real) :=
    neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius)
  have hsp : FlowDerivBounds (I := I) X := by
    refine
      { C := Cderiv
        nonneg := fun k => Real.sqrt_nonneg _
        bound := ?_ }
    intro i k
    let : TopologicalSpace (X.term i).M := (X.term i).topology
    let : ChartedSpace H (X.term i).M := (X.term i).charted
    let : IsManifold I ∞ (X.term i).M := (X.term i).smooth
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term i).M := by
      change IsManifold I ∞ (X.term i).M
      infer_instance
    let : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
    let : T2Space (X.term i).M := (X.term i).t2
    let j := hamiltonStart (I := I) P Q hsel hwindow + i
    let Draw := DifferentialGeometry.RicciFlow.parabolicInterval P.D
      (Q.time j) (hamiltonBlowupScale (I := I) P Q j)
      (hsel.2.2.1 j)
    let Sraw : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
        (I := I) (M := M) :=
      hamiltonRescaledSolution (I := I) P Q hsel j
    have hraw : DifferentialGeometry.RicciFlow.IsSolutionOn
        (I := I) Sraw Draw := by
      exact DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
        P.isSmooth.isSolution (Q.time j)
        (hamiltonBlowupScale (I := I) P Q j)
        (hsel.1 j) (hsel.2.2.1 j)
    let Fraw : PointedFlowData (I := I) Draw :=
      { M := M
        topology := inferInstance
        charted := inferInstance
        smooth := inferInstance
        sigmaCompact := inferInstance
        t2 := inferInstance
        t2TangentBundle := inferInstance
        basepoint := Q.point j
        S := Sraw
        isSolution := hraw }
    have hcomplete :
        Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (Fraw.atTime (I := I) hamiltonShiLeft) := by
      dsimp only [Compactness.CheegerGromov.Pointed.MetricComplete, PointedFlowData.atTime]
      refine @complete_of_compact Fraw.M ?_ ?_
      simpa only [Fraw] using hcompact
    have hsq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.movingRm_of_bound (I := I) Fraw
      halphaBeta hbetaZero
      (hamilton_shi_car (I := I) h0omega P hD Q hsel hwindow i)
      (hamilton_shi_regularity (I := I) h0omega P hD Q hsel hwindow i)
      hcomplete (by positivity : (0 : Real) ≤ (100 : Real) ^ 2)
      (by
        intro t ht x
        change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
            (Sraw.metric t) x 4 (Sraw.rm04 t x) ≤
          (100 : Real) ^ 2
        simpa only [Sraw, j,
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
          hamilton_shi_rm (I := I) P Q hsel hwindow hrm i t ht x)
      k
    unfold HasSpacetimeCurvDerivBound
    intro t ht x
    have ht' : t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 := by
      change t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 at ht
      exact ht
    unfold CurvatureOperator.Derivatives.curvDerivNorm Cderiv
    change Real.sqrt
        (CurvatureOperator.Derivatives.curvDerivNormSq k ((X.term i).S.metric t) x) ≤
      Real.sqrt
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.rmOpenBound (Module.finrank Real E) ((100 : Real) ^ 2)
          hamiltonShiLeft (-(hamiltonReferenceRadius ^ 2)) 0 k k)
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq (S := (X.term i).S)]
    apply Real.sqrt_le_sqrt
    change DifferentialGeometry.RicciFlow.nablaKRm04NormSqIntrinsic (I := I)
        (Sraw)
        k t x ≤
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.rmOpenBound (Module.finrank Real E) ((100 : Real) ^ 2)
        hamiltonShiLeft (-(hamiltonReferenceRadius ^ 2)) 0 k k
    simpa only [Fraw, Sraw, j] using hsq k le_rfl t ht' x
  have hzero : (0 : Real) ∈ X.D.carrier := by
    change (0 : Real) ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0
    exact ⟨hbetaZero, le_rfl⟩
  exact
    { spacetime := hsp
      atZeroGeom := hsp.atTime hzero }

omit [NeZero (Module.finrank Real E)] in
theorem hamilton_source_covariant_lipschitz_bound
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    {P₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat → Nat}
    (Φ : PointedCGHMaps (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) P₀ subseq)
    (R : letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      SmoothRiemannianMetric I P₀.M)
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)
    (Bmax : Real) (hBmax : 1 ≤ Bmax)
    (hequiv :
      letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : T2Space P₀.M := P₀.t2
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      letI : SigmaCompactSpace P₀.M := P₀.sigmaCompact
      ∀ k : Nat,
        letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
          sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
          sourceDomCharted (I := I) Φ k
        letI : T2Space (SourceDomain (I := I) Φ k) :=
          sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
          sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
        ∀ t : Real, t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
            (Set.univ : Set (SourceDomain (I := I) Φ k))
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Φ R k)
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Φ k t) Bmax)
    (hShi :
      letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : T2Space P₀.M := P₀.t2
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      letI : SigmaCompactSpace P₀.M := P₀.sigmaCompact
      ∀ N : Nat, ∃ KShi : Real, 0 ≤ KShi ∧
        ∀ k : Nat,
          letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
            sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
            sourceDomCharted (I := I) Φ k
          letI : T2Space (SourceDomain (I := I) Φ k) :=
            sourceDomT2 (I := I) Φ k
          letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
            sourceDomSmooth (I := I) Φ k
          letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
            sourceDomSigmaOf (I := I) Φ k (hsrc k)
          DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I)
            (Set.univ : Set (SourceDomain (I := I) Φ k))
            (-(hamiltonReferenceRadius ^ 2)) 0
            (fun _ t ↦ DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Φ k t) N KShi)
    (hinit :
      letI : TopologicalSpace P₀.M := P₀.topology
      letI : ChartedSpace H P₀.M := P₀.charted
      letI : T2Space P₀.M := P₀.t2
      letI : IsManifold I ∞ P₀.M := P₀.smooth
      letI : SigmaCompactSpace P₀.M := P₀.sigmaCompact
      ∀ q : Nat, ∃ Cq : Real, 0 ≤ Cq ∧
        ∀ k : Nat,
          letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
            sourceDomTop (I := I) Φ k
          letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
            sourceDomCharted (I := I) Φ k
          letI : T2Space (SourceDomain (I := I) Φ k) :=
            sourceDomT2 (I := I) Φ k
          letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
            sourceDomSmooth (I := I) Φ k
          letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
            sourceDomSigmaOf (I := I) Φ k (hsrc k)
          ∀ y : SourceDomain (I := I) Φ k,
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
                (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Φ k 0)
                (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Φ R k) y ≤ Cq) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.SourceMetricCovariantLipschitzBounds (I := I) Φ R (-(hamiltonReferenceRadius ^ 2)) 0 := by
  refine DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.source_metric_covariant_lipschitz_bounds_of_flow (I := I)
    (β := -(hamiltonReferenceRadius ^ 2)) (ψ := 0) (t₀ := 0)
    Φ R hsrc
    (fun k ↦
      DifferentialGeometry.RicciFlow.parabolicInterval P.D
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
        (hsel.2.2.1
          (hamiltonStart (I := I) P Q hsel hwindow + subseq k)))
    (fun k ↦ DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.sourceFlowOf (I := I) Φ k
      (hamiltonRescaledSolution (I := I) (M := M) P Q hsel
        (hamiltonStart (I := I) P Q hsel hwindow + subseq k)))
    (fun k ↦ DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_sourceFlowOf (I := I) Φ k (hsrc k) (htgt k)
      (hamiltonRescaledSolution (I := I) (M := M) P Q hsel
        (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
      (DifferentialGeometry.RicciFlow.parabolicSolution_isSolutionOn (I := I) P.S
        P.isSmooth.isSolution
        (Q.time (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
        (hamiltonBlowupScale (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
        (hsel.1 (hamiltonStart (I := I) P Q hsel hwindow + subseq k))
        (hsel.2.2.1
          (hamiltonStart (I := I) P Q hsel hwindow + subseq k))))
    ?_ ?_ ?_ Bmax hBmax hequiv hShi hinit
  · intro k r
    rfl
  · exact ⟨neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius), le_rfl⟩
  · intro k s hs
    apply hamilton_shi_regularity (I := I) h0omega P hD Q hsel hwindow (subseq k)
    refine ⟨?_, hs.2⟩
    dsimp only [hamiltonShiLeft]
    nlinarith [sq_pos_of_pos hamilton_reference_radius_pos, hs.1]

theorem exists_hamilton_smooth_flow_limit_subsequence
    {omega : Real} (h0omega : 0 < omega)
    (hcompact : CompactSpace M)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (canon : Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness (I := I)
      ((hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).atZero
        (I := I))) :
    ∃ d : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.SmoothFlowLimitSubsequence (I := I)
        (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) canon.compactness,
      ∀ t : Real,
        t ∈ (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow).D.carrier →
          Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (d.limit.L.atTime (I := I) t) := by
  classical
  let : CompactSpace M := hcompact
  let X := hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  let mc := canon.compactness
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (I := I) X
    mc.limit mc.subseq mc.maps
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  have hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (I := I) Phi := by
    intro k
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
      (PointedCGHMaps.source_open (I := I) Phi k)
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (I := I) Phi := by
    intro k
    let : TopologicalSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).topology
    let : ChartedSpace H (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).charted
    let : SigmaCompactSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
      (PointedCGHMaps.target_open (I := I) Phi k)
  let bf := Classical.choice (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.nonempty_bumpFamily (I := I) Phi)
  let gRefT : ∀ k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).charted
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).smooth
      SmoothRiemannianMetric I (X.term (mc.subseq k)).M :=
    fun k =>
      letI : TopologicalSpace (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).charted
      letI : T2Space (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).t2
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).smooth
      letI : SigmaCompactSpace (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).sigmaCompact
      (X.term (mc.subseq k)).S.metric 0
  have hcanonRel := Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.metric_uniformly_equivalent (I := I) canon
  obtain ⟨Crel, hCrel, hrelZero⟩ := hcanonRel
  have hrel : ∀ k : Nat,
      letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
        sourceDomTop (I := I) Phi k
      letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
        sourceDomCharted (I := I) Phi k
      letI : T2Space (SourceDomain (I := I) Phi k) :=
        sourceDomT2 (I := I) Phi k
      letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
        sourceDomSmooth (I := I) Phi k
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (SourceDomain (I := I) Phi k))
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.targetReferenceMetricPullback (I := I) Phi gRefT k) Crel := by
    intro k
    with_unfolding_all
      exact hrelZero k
  have hinit := Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.metric_covariant_derivatives_bounded (I := I) canon
  have hcp := Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.metric_converges_on_compact_sets (I := I) canon
  obtain ⟨A, Bmax, hA, hBmax, hBmajor, hwindowRaw⟩ :=
    hamilton_win_equiv (I := I) h0omega P hD Q hsel hwindow hrm
  let B : Real → Real := fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0
  have hequivT : ∀ k : Nat,
      letI : TopologicalSpace (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).topology
      letI : ChartedSpace H (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).charted
      letI : T2Space (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).t2
      letI : IsManifold I ∞ (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).smooth
      letI : SigmaCompactSpace (X.term (mc.subseq k)).M :=
        (X.term (mc.subseq k)).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) (Phi.target k)
        (-(hamiltonReferenceRadius ^ 2)) 0 (gRefT k)
        (fun _ t => (X.term (mc.subseq k)).S.metric t) B := by
    intro k
    let : TopologicalSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).topology
    let : ChartedSpace H (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).charted
    let : T2Space (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).t2
    let : IsManifold I ∞ (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).smooth
    let : SigmaCompactSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).sigmaCompact
    have hall := hwindowRaw (mc.subseq k)
    intro i t ht
    refine ⟨(hall i t ht).1, ?_⟩
    intro x _hx v
    with_unfolding_all
      exact (hall i t ht).2 x (Set.mem_univ x) v
  have hShiT : ∀ N : Nat, ∃ KShi : Real, 0 ≤ KShi ∧
      ∀ k : Nat,
        letI : TopologicalSpace (X.term (mc.subseq k)).M :=
          (X.term (mc.subseq k)).topology
        letI : ChartedSpace H (X.term (mc.subseq k)).M :=
          (X.term (mc.subseq k)).charted
        letI : T2Space (X.term (mc.subseq k)).M :=
          (X.term (mc.subseq k)).t2
        letI : IsManifold I ∞ (X.term (mc.subseq k)).M :=
          (X.term (mc.subseq k)).smooth
        letI : SigmaCompactSpace (X.term (mc.subseq k)).M :=
          (X.term (mc.subseq k)).sigmaCompact
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I) (Phi.target k)
          (-(hamiltonReferenceRadius ^ 2)) 0
          (fun _ t => (X.term (mc.subseq k)).S.metric t) N KShi := by
    intro N
    obtain ⟨KShi, hKShi, hShiAll⟩ :=
      hamilton_win_shi (I := I) h0omega hcompact P hD Q hsel hwindow hrm N
    refine ⟨KShi, hKShi, ?_⟩
    intro k
    let : TopologicalSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).topology
    let : ChartedSpace H (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).charted
    let : T2Space (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).t2
    let : IsManifold I ∞ (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).smooth
    let : SigmaCompactSpace (X.term (mc.subseq k)).M :=
      (X.term (mc.subseq k)).sigmaCompact
    intro s hs i t ht x _hx
    with_unfolding_all
      exact hShiAll (mc.subseq k) s hs i t ht x (Set.mem_univ x)
  have hShiSource : ∀ N : Nat, ∃ KShi : Real, 0 ≤ KShi ∧
      ∀ k : Nat,
        letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
          sourceDomTop (I := I) Phi k
        letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
          sourceDomCharted (I := I) Phi k
        letI : T2Space (SourceDomain (I := I) Phi k) :=
          sourceDomT2 (I := I) Phi k
        letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
          sourceDomSmooth (I := I) Phi k
        letI : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
          sourceDomSigmaOf (I := I) Phi k (hsrc k)
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I)
          (Set.univ : Set (SourceDomain (I := I) Phi k))
          (-(hamiltonReferenceRadius ^ 2)) 0
          (fun _ t => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k t) N KShi := by
    intro N
    obtain ⟨KShi, hKShi, hShi⟩ := hShiT N
    exact ⟨KShi, hKShi, fun k =>
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceShi (I := I) Phi hsrc htgt (-(hamiltonReferenceRadius ^ 2)) 0
        N KShi hShi k⟩
  have hBsrc : 1 ≤ Crel * Bmax :=
    one_le_mul_of_one_le_of_one_le hCrel hBmax
  have hequivSource : ∀ k : Nat,
      letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
        sourceDomTop (I := I) Phi k
      letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
        sourceDomCharted (I := I) Phi k
      letI : T2Space (SourceDomain (I := I) Phi k) :=
        sourceDomT2 (I := I) Phi k
      letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
        sourceDomSmooth (I := I) Phi k
      letI : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
        sourceDomSigmaOf (I := I) Phi k (hsrc k)
      ∀ t : Real, t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
          (Set.univ : Set (SourceDomain (I := I) Phi k))
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k)
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k t) (Crel * Bmax) := by
    intro k t ht
    let : TopologicalSpace (SourceDomain (I := I) Phi k) :=
      sourceDomTop (I := I) Phi k
    let : ChartedSpace H (SourceDomain (I := I) Phi k) :=
      sourceDomCharted (I := I) Phi k
    let : T2Space (SourceDomain (I := I) Phi k) :=
      sourceDomT2 (I := I) Phi k
    let : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
      sourceDomSmooth (I := I) Phi k
    let : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
      sourceDomSigmaOf (I := I) Phi k (hsrc k)
    have hEq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceEquivOn (I := I) Phi mc.limit.metric hsrc htgt
      (-(hamiltonReferenceRadius ^ 2)) 0 gRefT B Crel hequivT hrel k t ht
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (I := I) hEq
      (mul_le_mul_of_nonneg_left (hBmajor t ht)
        (zero_le_one.trans hCrel))
  have sourceData : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.SourceMetricCovariantLipschitzBounds (I := I) Phi mc.limit.metric
      (-(hamiltonReferenceRadius ^ 2)) 0 :=
    hamilton_source_covariant_lipschitz_bound (I := I) h0omega P hD Q hsel hwindow
      Phi mc.limit.metric hsrc htgt (Crel * Bmax) hBsrc
      hequivSource hShiSource hinit
  let cLow : Real := (Crel * Bmax)⁻¹
  have hcLow : 0 < cLow :=
    inv_pos.mpr (zero_lt_one.trans_le hBsrc)
  have hbound :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
        ∀ (y : SourceDomain (I := I) Phi k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
                sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
                sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow * mc.limit.metric.inner (y : mc.limit.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
              sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
              sourceDomCharted (I := I) Phi k
            letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
              sourceDomSmooth (I := I) Phi k
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k t).inner y v v := by
    intro k t ht y v
    with_unfolding_all
      exact ((hequivSource k t ht).2 y (Set.mem_univ y) v).1
  have hcovTail :
      letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : T2Space mc.limit.M := mc.limit.t2
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real),
        t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
          ∀ z : mc.limit.M, z ∈ bf.grow k →
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
              (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt (I := I) Phi mc.limit.metric bf hsrc k t)
              mc.limit.metric z ≤ C := by
    have hcovSource : ∀ q : Nat, ∃ C : Real, 0 ≤ C ∧
        ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
          ∀ y : SourceDomain (I := I) Phi k,
            (y : mc.limit.M) ∈ bf.grow k →
              letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
                sourceDomTop (I := I) Phi k
              letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
                sourceDomCharted (I := I) Phi k
              letI : T2Space (SourceDomain (I := I) Phi k) :=
                sourceDomT2 (I := I) Phi k
              letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
                sourceDomSmooth (I := I) Phi k
              letI : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
                sourceDomSigmaOf (I := I) Phi k (hsrc k)
              DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
                (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (I := I) Phi k t)
                (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (I := I) Phi mc.limit.metric k) y ≤ C := by
      intro q
      obtain ⟨C, hC, hcov⟩ := sourceData.cov q
      exact ⟨C, hC, fun k t ht y _hy => hcov k t ht y⟩
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.covTail_of_bounds (I := I) Phi mc.limit.metric bf hsrc
      (-(hamiltonReferenceRadius ^ 2)) 0 hcovSource
  let co := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.metricConvergenceDataOfSourceCovariantLipschitz (I := I) Phi mc.limit.metric bf hsrc
    (neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius)) hBsrc hequivSource sourceData
  have hcarrier : X.D.carrier ⊆ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 := by
    intro t ht
    change t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 at ht
    exact ht
  have hzeroMem : (0 : Real) ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 :=
    ⟨neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius), le_rfl⟩
  have hzero : co.gInf 0 = mc.limit.metric :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gInf_zero_eq (I := I) Phi mc.limit.metric bf hsrc
      (-(hamiltonReferenceRadius ^ 2)) 0 co hzeroMem mc.limit.metric
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.conv0_of_cp (I := I) Phi mc.limit.metric hsrc
        mc.limit.metric hcp)
  have hsol :=
    hamilton_limit_is_solution (I := I) (htgt := htgt) h0omega P hD Q hsel hwindow Phi co
  let L := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric (I := I) X.D mc.limit co.gInf hsol
  have hL0 : L.atTime (I := I) 0 = mc.limit :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero
  have hscalarRaw := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.scalar_convergence (I := I) (Φ := Phi)
    mc.limit.metric bf hsrc htgt (-(hamiltonReferenceRadius ^ 2)) 0 cLow hcLow
    hbound hcovTail co hcarrier
  have hricciRaw := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.ricci_convergence (I := I) (Φ := Phi)
    mc.limit.metric bf hsrc htgt (-(hamiltonReferenceRadius ^ 2)) 0 cLow hcLow
    hbound hcovTail co hcarrier
  have hricRaw := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.ricNorm_convergence (I := I) (Φ := Phi)
    mc.limit.metric bf hsrc htgt (-(hamiltonReferenceRadius ^ 2)) 0 cLow hcLow
    hbound hcovTail co hcarrier
  have map_cast {P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
      {s : Nat → Nat} (h : P₁ = P₂)
      (maps : PointedCGHMaps (I := I) X P₂ s)
      (k : Nat) (x : P₁.M) :
      HEq ((h.symm ▸ maps : PointedCGHMaps (I := I) X P₁ s).map k x)
        (maps.map k (h ▸ x)) := by
    cases h
    rfl
  have hmap (k : Nat) (x : mc.limit.M) :
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) X
          (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)).map k x =
        (Phi.compSubseq co.φ co.strictMono).map k x := by
    have hx : hL0 ▸ x = x :=
      eq_of_heq ((eqRec_heq
        (φ := fun Q₀ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I) => Q₀.M) hL0) x)
    exact
      (eq_of_heq (map_cast hL0 (Phi.compSubseq co.φ co.strictMono) k x)).trans
        (congrArg (fun y => (Phi.compSubseq co.φ co.strictMono).map k y) hx)
  have scalar : ScalarPullbackTendsto (I := I)
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) X
          (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold ScalarPullbackTendsto FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (I := I) (co.gInf t) x))
    refine Filter.Tendsto.congr'
      (Filter.Eventually.of_forall (fun k => ?_)) (hscalarRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => (X.term ((mc.subseq ∘ co.φ) k)).S.scalar t y)
      (hmap k x).symm
  have ricciNorm : RicNormPullback (I := I)
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) X
          (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold RicNormPullback FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (co.gInf t) x 2
        (DifferentialGeometry.Geometry.Curvature.metricRicci
          (I := I) (co.gInf t) x)))
    refine Filter.Tendsto.congr'
      (Filter.Eventually.of_forall (fun k => ?_)) (hricRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => DifferentialGeometry.Geometry.Metric.Family.ricciNorm
        (I := I) (X.term ((mc.subseq ∘ co.φ) k)).S t y)
      (hmap k x).symm
  let d := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.smoothFlowLimitSubsequenceOfMaps (I := I) (X := X) mc L mc.limit rfl hL0
    Phi mc.limit.metric bf hsrc (-(hamiltonReferenceRadius ^ 2)) 0 hcarrier co
    (fun _ _ => HEq.rfl) scalar hricciRaw ricciNorm
  refine ⟨d, ?_⟩
  intro t ht
  have htWindow : t ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 := hcarrier ht
  have hseq : ∀ (k : Nat) (s : Real),
      s ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0 →
        ∀ (x : mc.limit.M) (v : TangentSpace I x),
          min cLow 1 * mc.limit.metric.inner x v v ≤
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt (I := I) Phi mc.limit.metric bf hsrc
              (co.φ k) s).inner x v v := by
    intro k s hs x v
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_lower (I := I) Phi mc.limit.metric bf hsrc
      cLow (-(hamiltonReferenceRadius ^ 2)) 0 hcLow hbound (co.φ k) s hs x v
  have hcomplete := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.complete_at (I := I) Phi mc.limit_complete co
    (lt_min hcLow one_pos) hseq htWindow
  have hdL : d.limit.L = L :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.smoothFlowLimitSubsequenceOfMaps_limit (I := I) (X := X) mc L mc.limit rfl hL0
      Phi mc.limit.metric bf hsrc (-(hamiltonReferenceRadius ^ 2)) 0 hcarrier co
      (fun _ _ => HEq.rfl) scalar hricciRaw ricciNorm
  rw [hdL]
  change Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
    ({ mc.limit with metric := co.gInf t } :
      Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
  exact hcomplete

structure HamiltonSourceLink
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) where
  origIndex : Nat -> Nat
  strictMono : StrictMono origIndex
  toOrig : forall i : Nat,
    letI : TopologicalSpace (X.term i).M := (X.term i).topology
    letI : ChartedSpace H (X.term i).M := (X.term i).charted
    (X.term i).M ≃ₘ⟮I, I⟯ M
  time_mem : forall (i : Nat) (t : Real), t ∈ X.D.carrier ->
    t ∈ (DifferentialGeometry.RicciFlow.parabolicInterval P.D (Q.time (origIndex i))
      (hamiltonBlowupScale (I := I) P Q (origIndex i))
      (hsel.2.2.1 (origIndex i))).carrier
  basepoint_map : forall i : Nat,
    letI : TopologicalSpace (X.term i).M := (X.term i).topology
    letI : ChartedSpace H (X.term i).M := (X.term i).charted
    toOrig i (X.term i).basepoint = Q.point (origIndex i)
  metric_eq : forall i : Nat,
    letI : TopologicalSpace (X.term i).M := (X.term i).topology
    letI : ChartedSpace H (X.term i).M := (X.term i).charted
    letI : IsManifold I ∞ (X.term i).M := (X.term i).smooth
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term i).M := by
      change IsManifold I ∞ (X.term i).M
      infer_instance
    letI : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
    letI : T2Space (X.term i).M := (X.term i).t2
    forall t : Real, t ∈ X.D.carrier ->
      (X.term i).S.metric t =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((hamiltonRescaledSolution (I := I) P Q hsel (origIndex i)).metric t)
          (toOrig i)
  baseScalar : forall i : Nat,
    letI : TopologicalSpace (X.term i).M := (X.term i).topology
    letI : ChartedSpace H (X.term i).M := (X.term i).charted
    letI : IsManifold I ∞ (X.term i).M := (X.term i).smooth
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term i).M := by
      change IsManifold I ∞ (X.term i).M
      infer_instance
    letI : SigmaCompactSpace (X.term i).M := (X.term i).sigmaCompact
    letI : T2Space (X.term i).M := (X.term i).t2
    (X.term i).S.scalar 0 (X.term i).basepoint =
      hamiltonRescaledScalar (I := I) P Q (origIndex i) 0 (Q.point (origIndex i))

noncomputable def hamiltonSourceLink
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius) :
    HamiltonSourceLink (I := I) (M := M) P Q hsel
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow) := by
  refine
    { origIndex := fun i => hamiltonStart (I := I) P Q hsel hwindow + i
      strictMono := ?_
      toOrig := fun _ => _root_.Diffeomorph.refl I M ∞
      time_mem := ?_
      basepoint_map := ?_
      metric_eq := ?_
      baseScalar := ?_ }
  · intro i j hij
    exact Nat.add_lt_add_left hij (hamiltonStart (I := I) P Q hsel hwindow)
  · intro i t ht
    exact hamilton_car_subset (I := I) h0omega P hD Q hsel hwindow i ht
  · intro i
    rfl
  · intro i t _ht
    change
      (hamiltonRescaledSolution (I := I) P Q hsel
          (hamiltonStart (I := I) P Q hsel hwindow + i)).metric t =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((hamiltonRescaledSolution (I := I) P Q hsel
            (hamiltonStart (I := I) P Q hsel hwindow + i)).metric t)
          (_root_.Diffeomorph.refl I M ∞)
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    have hmfd :
        mfderiv I I
            (_root_.Diffeomorph.refl I M ∞ : M ≃ₘ⟮I, I⟯ M) x =
          ContinuousLinearMap.id ℝ (TangentSpace I x) := by
      have h1 :
          mfderiv I I
              (fun y : M =>
                (_root_.Diffeomorph.refl I M ∞ : M ≃ₘ⟮I, I⟯ M) y) x =
            mfderiv I I (id : M → M) x := rfl
      rw [h1]
      exact mfderiv_id
    rw [hmfd]
    rfl
  · intro i
    change
      (hamiltonRescaledSolution (I := I) P Q hsel
        (hamiltonStart (I := I) P Q hsel hwindow + i)).scalar 0
          (Q.point (hamiltonStart (I := I) P Q hsel hwindow + i)) =
        hamiltonRescaledScalar (I := I) P Q
          (hamiltonStart (I := I) P Q hsel hwindow + i) 0
          (Q.point (hamiltonStart (I := I) P Q hsel hwindow + i))
    simp only [hamiltonRescaledSolution,
      DifferentialGeometry.RicciFlow.parabolicSolution_scalar,
      DifferentialGeometry.RicciFlow.parabolicTime,
      hamiltonRescaledScalar, hamiltonRescaledTime, hamiltonScalar, hamiltonSolution]



end DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci.Compactness
