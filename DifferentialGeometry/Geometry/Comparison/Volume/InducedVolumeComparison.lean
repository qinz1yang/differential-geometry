import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Topology.Manifold.ConnectedComponent

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (modelVolume euclideanUnitBallVolume)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem sectionalBoundedBelowAt_restrictOpen_iff
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (p : U) (K : ℝ) :
    SectionalBoundedBelowAt (g.restrictOpen U) p K ↔
      SectionalBoundedBelowAt g p.val K := by
  have hRm (v w : TangentSpace I p) :
      metricRm04StandardAt (g.restrictOpen U) p v w w v =
        metricRm04StandardAt g p.val v w w v := by
    simpa only [mfderiv_subtype_val_apply] using
      metricRm04StandardAt_restrictOpen g U p v w w v
  have hGram (v w : TangentSpace I p) :
      K * ((g.restrictOpen U).inner p v v * (g.restrictOpen U).inner p w w -
        (g.restrictOpen U).inner p v w ^ 2) =
      K * (g.inner p.val v v * g.inner p.val w w - g.inner p.val v w ^ 2) := by
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
  constructor
  · intro h v w
    exact (hGram v w).symm.trans_le ((h v w).trans_eq (hRm v w))
  · intro h v w
    exact (hGram v w).trans_le ((h v w).trans_eq (hRm v w).symm)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem ballVolume_le_modelVolume_of_sectional_lower_on_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (x : M) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hsec : ∀ q ∈ riemannianBallOf g x s, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g x s ≤ ENNReal.ofReal (modelVolume (-κ) 3 s) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let C := connectedComponentOpen (I := I) x
  have : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) x
  have : SigmaCompactSpace C :=
    (show IsClosed (C : Set M) from isClosed_connectedComponent).sigmaCompactSpace
  let xC : C := ⟨x, mem_connectedComponent⟩
  have hgC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hg
  have hballC : (Subtype.val : C → M) ⁻¹' riemannianBallOf g x s =
      riemannianBallOf (g.restrictOpen C) xC s := by
    ext q
    change riemannianEDistOf g x q < _ ↔ riemannianEDistOf (g.restrictOpen C) xC q < _
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  have hsecC : ∀ q ∈ riemannianBallOf (g.restrictOpen C) xC s,
      SectionalBoundedBelowAt (g.restrictOpen C) q (-κ) := by
    intro q hq
    let : IsManifold I 1 C := IsManifold.of_le (n := ∞) (by decide)
    rw [sectionalBoundedBelowAt_restrictOpen_iff]
    rw [← hballC] at hq
    exact hsec q hq
  have hBG : ballVolume (g.restrictOpen C) xC s ≤ ENNReal.ofReal (modelVolume (-κ) 3 s) := by
    let : IsManifold I 1 C := IsManifold.of_le (n := ∞) (by decide)
    have : T3Space C := by
      let := Manifold.metrizableSpace I C
      infer_instance
    have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
    let := inducedEMetricSpace (g.restrictOpen C)
    let : RiemannianBundle (fun x : C => TangentSpace I x) :=
      ⟨(g.restrictOpen C).toRiemannianMetric⟩
    have : IsRiemannianManifold I C :=
      inducedEMetricSpace_isRiemannianManifold (g.restrictOpen C)
    have : IsContinuousRiemannianBundle E (fun x : C => TangentSpace I x) :=
      isContinuousRiemannianBundle_of_smoothRiemannianMetric (g.restrictOpen C)
    have : CompleteSpace C := by
      let := inducedEMetricSpace (g.restrictOpen C)
      exact hgC.complete
    have hEnorm := isMetricNorm_of_smoothRiemannianMetric (g.restrictOpen C)
    rw [VolumeComparison.collapseBallVolume_eq_comparison (g.restrictOpen C) hEnorm]
    exact VolumeComparison.localBishopGromov_upper_sectional_three
      (g.restrictOpen C) hEnorm hdim xC hκ hs hsecC
  have hsub : riemannianBallOf g x s ⊆ (C : Set M) :=
    Geometry.Metric.edistOf_ball_subset_connCompOpen g x s
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hcont : Continuous (fun q => riemannianEDistOf g x q) := by
    let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    exact Geometry.Riemannian.continuous_riemannianEDist g x
  have hmeas : MeasurableSet (riemannianBallOf g x s) :=
    (isOpen_lt hcont continuous_const).measurableSet
  have hvol := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset g C
    hmeas hsub
  unfold ballVolume at hBG ⊢
  rw [← hvol, hballC]
  exact hBG

end DifferentialGeometry.Geometry.Comparison.Volume
