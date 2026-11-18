module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.InteriorBallLowerBound
public import DifferentialGeometry.Geometry.Comparison.Volume.CurvatureScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import DifferentialGeometry.Geometry.Measure.BallVolumeFiniteness
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
  (modelVolume euclideanUnitBallVolume collapseBallVolume_eq_comparison
   localBishopGromov_cross_sectional_three localBishopGromov_relative_ratios_sectional_three
   sectionalThree_volume_upper_at_modified_scale sectionalThree_volume_lower_at_modified_scale
   ballVolume_ratio_at_curvature_scale sectional_lower_on_ball_of_le_curvatureRadius)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_restrictOpen_iff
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
    have : IsRiemannianManifold I C := inferInstance
    have : IsContinuousRiemannianBundle E (fun x : C => TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle ((g.restrictOpen C).toContinuousRiemannianMetric)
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

section MovedInstances

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section ComparisonMoves

variable [ConnectedSpace M]

omit [I.Boundaryless] [ConnectedSpace M] in
private theorem inducedPackage_elim (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) {P : Prop}
    (h : ∀ [NeZero (Module.finrank ℝ E)] [PseudoEMetricSpace M]
      [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace M],
      IsMetricNorm (I := I) g → P) : P := by
  have : T3Space M := by
    let := Manifold.metrizableSpace I M
    infer_instance
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let := inducedEMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold I M := inferInstance
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedEMetricSpace.mp hg
  exact h (isMetricNorm_of_smoothRiemannianMetric g)

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius_aux
    (g : SmoothRiemannianMetric I M) {p : M} {r : ℝ} (hr : 0 < r)
    (hR : ENNReal.ofReal r ≤ curvatureRadius g p) :
    ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact fun q hq => sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hq
  · have hfin : curvatureRadius g p ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have hreal : (curvatureRadius g p).toReal = r := by
      rw [← heq, ENNReal.toReal_ofReal hr.le]
    simpa only [hreal] using sectionalBoundedBelowAt_of_curvatureRadius_ne_top g hfin

theorem ballVolume_cross_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R R₀ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R) (hRR₀ : R < R₀)
    (hsec : ∀ q ∈ riemannianBallOf g p R₀, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_cross_sectional_three g hEnorm hdim p hκ hs hsR hRR₀ hsec

theorem ballVolume_relative_ratios_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    0 < (ballVolume g p s).toReal ∧ 0 < (ballVolume g p R).toReal ∧
      ballVolume g p s < ⊤ ∧ ballVolume g p R < ⊤ ∧
      (ballVolume g p R).toReal / (ballVolume g p s).toReal ≤
        modelVolume (-κ) 3 R / modelVolume (-κ) 3 s ∧
      modelVolume (-κ) 3 s / modelVolume (-κ) 3 R ≤
        (ballVolume g p s).toReal / (ballVolume g p R).toReal := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_relative_ratios_sectional_three g hEnorm hdim p hκ hs hsR hsec

theorem ballVolume_twice_scale_le_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_volume_upper_at_modified_scale g hEnorm hdim p hw hr hρ hrρ hvol hsec

theorem ballVolume_scale_lower_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w u ρ : ℝ} (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hvol : ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p u, SectionalBoundedBelowAt g q (-(u ^ 2)⁻¹)) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_volume_lower_at_modified_scale g hEnorm hdim p hw hu hρ hρu hvol hsec

theorem ballVolume_twice_scale_le_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hRp : ENNReal.ofReal (2 * ρ) ≤ curvatureRadius g p) :
    (ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  ballVolume_twice_scale_le_of_attained g hg hdim p hw hr hρ hrρ hvol
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius_aux g (by positivity) hRp)

theorem ballVolume_scale_lower_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w u ρ : ℝ} (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hvol : ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hRp : ENNReal.ofReal u ≤ curvatureRadius g p) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 :=
  ballVolume_scale_lower_of_attained g hg hdim p hw hu hρ hρu hvol
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius_aux g hu hRp)

end ComparisonMoves

section HausdorffMove

variable {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M'']
  [IsManifold I ∞ M''] [T3Space M''] [SigmaCompactSpace M''] [ConnectedSpace M'']

omit [I.Boundaryless] in
theorem normalizedHausdorffMeasure_ball_eq_ballVolume (g : SmoothRiemannianMetric I M'')
    (hdim : Module.finrank ℝ E = 3) (p : M'') (r : ℝ) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M'' := borel M''
    haveI : BorelSpace M'' := ⟨rfl⟩
    normalizedHausdorffMeasure 3 (Metric.ball p r) = ballVolume g p r := by
  let := inducedMetricSpace g
  let : MeasurableSpace M'' := borel M''
  have : BorelSpace M'' := ⟨rfl⟩
  rw [inducedMetricSpace_ball g p r]
  exact congrArg (fun μ : Measure M'' => μ (riemannianBallOf g p r))
    (DifferentialGeometry.Geometry.Metric.lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure g hdim)

end HausdorffMove

section FinitenessMoves

variable [NeZero (Module.finrank ℝ E)]

theorem ballVolume_lt_top_of_riemannianMetricComplete {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    ballVolume g p r < ⊤ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hsub : riemannianBallOf g p r ⊆ riemannianClosedBallOf g p r := fun q hq => by
    change riemannianEDistOf (I := I) g p q < ENNReal.ofReal r at hq
    exact hq.le
  exact (measure_mono hsub).trans_lt (hg.closedEBall_isCompact p r).measure_lt_top

end FinitenessMoves

section CurvatureScaleMove

variable [T2Space (TangentBundle I M)]

theorem ballVolume_lower_near_curvature_scale
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hg : RiemannianMetricComplete g) (p q : M) {R r w : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R / 4)
    (hq : q ∈ riemannianBallOf g p (R / 8))
    (hscale : ENNReal.ofReal R ≤ curvatureRadius g p)
    (hvol : ENNReal.ofReal (w * R ^ 3) ≤ ballVolume g p R) :
    ENNReal.ofReal (w * Real.exp (-7) / 4096 * r ^ 3) ≤ ballVolume g q r := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let c := Real.exp (-4) * ((R / 2) / (2 * R)) ^ 3
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcoef : c * (w * R ^ 3) = (w * Real.exp (-4) / 8) * (R / 2) ^ 3 := by
    dsimp only [c]
    field_simp [hR.ne']
    ring
  have hhalf : ENNReal.ofReal ((w * Real.exp (-4) / 8) * (R / 2) ^ 3) ≤
      ballVolume g p (R / 2) := calc
    _ = ENNReal.ofReal c * ENNReal.ofReal (w * R ^ 3) := by
      rw [← ENNReal.ofReal_mul hc, hcoef]
    _ ≤ ENNReal.ofReal c * ballVolume g p R := mul_le_mul' le_rfl hvol
    _ ≤ ballVolume g p (R / 2) :=
      ballVolume_ratio_at_curvature_scale g hdim hg p (half_pos hR)
        (half_le_self hR.le) hscale
  have hsec : ∀ x ∈ riemannianBallOf g p (R / 2),
      SectionalBoundedBelowAt g x (-((R / 2) ^ 2)⁻¹) := by
    intro x hx
    exact sectional_lower_on_ball_of_le_curvatureRadius g p hR hscale
      (riemannianBallOf_mono g p (half_le_self hR.le) hx)
  have hnear := DifferentialGeometry.Geometry.Riemannian.VolumeComparison.riemannianBallOf_volume_lower_of_nearby_center g hg p q
    (s := R / 2) (w := w * Real.exp (-4) / 8) (half_pos hR) hr
    (by linarith : r ≤ (R / 2) / 2)
    (by simpa only [show (R / 2) / 4 = R / 8 by ring] using hq) hsec
    (by simpa only [hdim, ballVolume] using hhalf)
  have hexp : Real.exp (-4) * Real.exp (-3) = Real.exp (-7) := by
    rw [← Real.exp_add]
    norm_num
  have hfactor : (w * Real.exp (-4) / 8) * Real.exp (-3) / (8 : ℝ) ^ 3 * r ^ 3 =
      w * Real.exp (-7) / 4096 * r ^ 3 := by
    calc
      _ = w * (Real.exp (-4) * Real.exp (-3)) / 4096 * r ^ 3 := by ring
      _ = _ := by rw [hexp]
  simpa only [hdim, Nat.reduceSub, Nat.cast_ofNat,
    show -3 * (2 : ℝ) / 2 = -3 by ring, hfactor, ballVolume] using hnear

end CurvatureScaleMove

section BufferMove

variable {M' : Type*} [m : MetricSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [SigmaCompactSpace M']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M'] in
private theorem connectedSpace_of_aligned_metric_aux (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M') :
    ConnectedSpace M' := by
  have : PathConnectedSpace M' := by
    refine ⟨⟨p⟩, fun x y => ?_⟩
    by_contra h
    have hp : IsEmpty (Path x y) := not_nonempty_iff.mp h
    have hinf : riemannianEDistOf g x y = ⊤ := by
      rw [edistOf_iInf]
      exact le_antisymm le_top (le_iInf fun γ => (hp.false γ).elim)
    rw [hmetric] at hinf
    exact ENNReal.ofReal_ne_top hinf
  infer_instance

theorem ballVolume_rescaled_two_le_of_buffer [CompleteSpace M'] (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M')
    {w r ρ L : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ) (hL : 2 ≤ L)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ y ∈ riemannianBallOf g p (L * ρ), SectionalBoundedBelowAt g y (-((L * ρ) ^ 2)⁻¹)) :
    ballVolume (scaleMetric (ρ⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρ) 2) g) p 2 ≤
      ENNReal.ofReal (8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) := by
  have : ConnectedSpace M' := connectedSpace_of_aligned_metric_aux g hmetric p
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have h2L : 2 * ρ ≤ L * ρ := mul_le_mul_of_nonneg_right hL hρ.le
  have hsec2 : ∀ y ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g y (-((2 * ρ) ^ 2)⁻¹) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf g p (L * ρ) :=
      lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal h2L)
    refine (hsec y hy').mono (neg_le_neg ?_)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2L 2)
  have hupper := DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume_rescaled_two_le_of_attained g hg hdim p hw hr hρ hrρ hvol hsec2
  have hscale : scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g =
      scaleMetric (ρ⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρ) 2) g := by
    simp only [inv_pow]
  rw [hscale] at hupper
  let : MetricSpace M' := m.rescale ρ⁻¹ (inv_pos.mpr hρ)
  have : CompleteSpace M' :=
    (m.rescale_completeSpace_iff ρ⁻¹ (inv_pos.mpr hρ)).mpr inferInstance
  have hfin := DifferentialGeometry.ballVolume_lt_top_of_completeSpace
    (scaleMetric (ρ⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρ) 2) g)
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := m) g hmetric hρ) p 2
  have hC : 0 ≤ ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg (Real.sinh t)
  exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne (by positivity)).mpr hupper

end BufferMove

end MovedInstances


theorem ballVolume_le_modelVolume_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    (hg : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) g) (x : M)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hsec : ∀ q ∈ riemannianBallOf g x s, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g x s ≤ ENNReal.ofReal (modelVolume (-κ) 3 s) := by
  exact ballVolume_le_modelVolume_of_sectional_lower_on_ball g hg (by simp [DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace]) x hκ hs hsec

end DifferentialGeometry.Geometry.Comparison.Volume

namespace DifferentialGeometry.Integral.Measure

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem riemannianVolumeMeasure_riemannianClosedBallOf_lt_top {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    riemannianVolumeMeasure I M g (riemannianClosedBallOf g p r) < ⊤ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (hg.closedEBall_isCompact p r).measure_lt_top

end DifferentialGeometry.Integral.Measure
