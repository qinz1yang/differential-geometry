module

public import DifferentialGeometry.Geometry.Comparison.Laplacian.Radial
public import DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.MinimizingSegment
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.MeanCurvature
public import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
structure CalabiSplitData
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (r : Real) where
  splitPoint : M
  endpointVector : TangentSpace I splitPoint
  initialLength : Real
  terminalLength : Real
  branch : DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm splitPoint
  initialLength_pos : 0 < initialLength
  initialLength_nonneg : 0 ≤ initialLength
  terminalLength_pos : 0 < terminalLength
  length_sum : initialLength + terminalLength = r
  half_le_terminalLength : r / 2 ≤ terminalLength
  initial_edist : riemannianEDist I O splitPoint = ENNReal.ofReal initialLength
  endpointVector_norm : Real.sqrt (g.inner splitPoint endpointVector endpointVector) = terminalLength
  source_mem : (endpointVector : E) ∈ branch.hom.source
  map_eq : branch.hom (endpointVector : E) = x

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
structure CalabiConjugacyData
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (r : Real) extends CalabiSplitData (I := I) g hEnorm O x r where
  conjugateScale : Real
  one_lt_conjugateScale : 1 < conjugateScale
  no_conjugate :
    ∀ t ∈ Set.Ioo (0 : Real) conjugateScale,
      ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm splitPoint
        ((t • endpointVector : TangentSpace I splitPoint) : E)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
structure CalabiTail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (r : Real) extends CalabiConjugacyData (I := I) g hEnorm O x r

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.exp_eq
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w))}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r) :
    expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector = x :=
  (tail.branch.hom_eq tail.source_mem).trans tail.map_eq

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.target_mem
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w))}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r) :
    x ∈ tail.branch.dom := by
  have hmem : tail.branch.hom (tail.endpointVector : E) ∈ tail.branch.hom.target :=
    tail.branch.hom.map_source tail.source_mem
  rw [tail.map_eq] at hmem
  exact hmem

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.right_edist
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal) :
    riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength := by
  have hrpos : 0 < r := by linarith [tail.initialLength_pos, tail.terminalLength_pos, tail.length_sum]
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hr
    linarith
  have hrE : riemannianEDist I O x = ENNReal.ofReal r := by
    rw [hr, ENNReal.ofReal_toReal hfin]
  have hupper := DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint tail.endpointVector
    (s := (0 : Real)) (t := 1) zero_le_one
  rw [intrinsicGeodesic_zero, ← expMapIntrinsic_def, tail.exp_eq, tail.endpointVector_norm,
    sub_zero, mul_one] at hupper
  refine le_antisymm hupper ?_
  have htri : riemannianEDist I O x ≤
      riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
    Manifold.riemannianEDist_triangle
  rw [hrE, tail.initial_edist] at htri
  have hsplitE : ENNReal.ofReal r = ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  rw [hsplitE] at htri
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.inner_normalized_tangent
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r) :
    g.inner tail.splitPoint (tail.terminalLength⁻¹ • tail.endpointVector) (tail.terminalLength⁻¹ • tail.endpointVector) = 1 := by
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (metric_inner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g tail.splitPoint, hu_sq]
  field_simp [tail.terminalLength_pos.ne']

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.intrinsicGeodesic_normalized_tangent_ell
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r) :
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength⁻¹ • tail.endpointVector) tail.terminalLength = x := by
  rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint
    (tail.terminalLength⁻¹ • tail.endpointVector) tail.terminalLength, smul_smul,
    mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul, ← expMapIntrinsic_def]
  exact tail.exp_eq

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.arcLength_normalized_tangent_le
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    {eta : Real → M}
    (heta : ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength))
    (heta0 : eta 0 = tail.splitPoint) (hetaell : eta tail.terminalLength = x) :
    DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength⁻¹ • tail.endpointVector))
        0 tail.terminalLength ≤ DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g eta 0 tail.terminalLength := by
  have heta_nonneg : 0 ≤ DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g eta 0 tail.terminalLength := by
    unfold DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength
    exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
      (fun _ _ => Real.sqrt_nonneg _)
  have hed : riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
      ENNReal.ofReal (DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g eta 0 tail.terminalLength) :=
    DifferentialGeometry.Geometry.Comparison.Variation.Curve.riemannianEDist_le_arcLength
      (I := I) g tail.terminalLength_pos.le heta
      (fun t _ => hEnorm (eta t) _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [heta0, hetaell, tail.right_edist hr,
    ENNReal.toReal_ofReal tail.terminalLength_pos.le,
    ENNReal.toReal_ofReal heta_nonneg] at hreal
  rw [DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance.arcLength_radial (I := I) g hEnorm tail.splitPoint (tail.terminalLength⁻¹ • tail.endpointVector),
    tail.inner_normalized_tangent, Real.sqrt_one, sub_zero, mul_one]
  exact hreal

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def CalabiTail.shrink
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w))}
    {O x : M} {r b' : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (hone : 1 < b') (hle : b' ≤ tail.conjugateScale) :
    CalabiTail (I := I) g hEnorm O x r where
  toCalabiSplitData := tail.toCalabiSplitData
  conjugateScale := b'
  one_lt_conjugateScale := hone
  no_conjugate t ht := tail.no_conjugate t ⟨ht.1, ht.2.trans_le hle⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.mem_eball
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w))}
    {O x : M} {r R t : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (hreach : tail.initialLength + tail.terminalLength * tail.conjugateScale < R)
    (ht : t ∈ Set.Icc (0 : Real) tail.conjugateScale) :
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector t ∈
      Metric.eball O (ENNReal.ofReal R) := by
  have hellt : 0 ≤ tail.terminalLength * t :=
    mul_nonneg tail.terminalLength_pos.le ht.1
  have hdist :=
    DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint tail.endpointVector
      (s := (0 : Real)) (t := t) ht.1
  have hseg :
      riemannianEDist I tail.splitPoint
          (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector t) ≤
        ENNReal.ofReal (tail.terminalLength * t) := by
    rw [intrinsicGeodesic_zero (I := I) g hEnorm tail.splitPoint tail.endpointVector] at hdist
    simpa only [tail.endpointVector_norm, sub_zero] using hdist
  have hreal : tail.initialLength + tail.terminalLength * t < R := by
    have hmul : tail.terminalLength * t ≤ tail.terminalLength * tail.conjugateScale :=
      mul_le_mul_of_nonneg_left ht.2 tail.terminalLength_pos.le
    linarith
  have hR : 0 < R := by
    have hbase : 0 ≤ tail.initialLength + tail.terminalLength * t :=
      add_nonneg tail.initialLength_nonneg hellt
    linarith
  rw [Metric.mem_eball, edist_comm,
    IsRiemannianManifold.out (I := I) O
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector t)]
  calc
    riemannianEDist I O
        (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector t) ≤
        riemannianEDist I O tail.splitPoint +
          riemannianEDist I tail.splitPoint
            (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector t) :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal (tail.terminalLength * t) :=
      add_le_add tail.initial_edist.le hseg
    _ = ENNReal.ofReal (tail.initialLength + tail.terminalLength * t) :=
      (ENNReal.ofReal_add tail.initialLength_nonneg hellt).symm
    _ < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff hR).2 hreal

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_calabiTail_of_split
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr : 0 < r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (s₀ : Real) (hs₀ : s₀ ∈ Set.Ioo (0 : Real) 1) (hs₀half : s₀ ≤ 1 / 2) :
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      tail.initialLength = s₀ * r ∧ tail.terminalLength = (1 - s₀) * r := by
  classical
  let z : TangentBundle I M :=
    DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm O v s₀
  let u : TangentSpace I z.proj := (1 - s₀) • z.snd
  let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) z.proj z.snd
  let uE : E := (1 - s₀) • zE
  have huE :
      uE = tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u := by
    dsimp only [uE, zE, u]
    rw [map_smul]
  let left : Real := s₀ * r
  let ell : Real := (1 - s₀) * r
  have hs₀_closed : s₀ ∈ Set.Icc (0 : Real) 1 :=
    ⟨hs₀.1.le, hs₀.2.le⟩
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hr_def
    linarith
  have hlen_dist :
      Real.sqrt (g.inner O v v) =
        (riemannianEDist I O x).toReal :=
    hlen.trans hr_def
  have hnot :
      ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
        (tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u) := by
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.tail_not_conj_of_min
        (I := I) g hEnorm v hexp hlen_dist (hr_def ▸ hr) hs₀
  obtain ⟨B, hsource⟩ :=
    DifferentialGeometry.Geometry.Exponential.Inverse.branch_of_not_conj (I := I) g hEnorm hnot
  have hexp_tail :
      expMapIntrinsic (I := I) g hEnorm z.proj u = x := by
    have hcontinue :=
      congrFun
        (DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_continuation
          (I := I) g hEnorm O v s₀) (1 - s₀)
    have hend :
        intrinsicGeodesic (I := I) g hEnorm O v 1 = x := by
      simpa only [expMapIntrinsic_def] using hexp
    change intrinsicGeodesic (I := I) g hEnorm z.proj u 1 = x
    dsimp only [u]
    rw [intrinsicGeodesic_smul (I := I) g hEnorm]
    rw [show z.proj =
        intrinsicGeodesic (I := I) g hEnorm O v s₀ by
          exact DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj
            (I := I) g hEnorm O v s₀]
    rw [show z.snd =
        (mfderiv 𝓘(Real, Real) I
          (intrinsicGeodesic (I := I) g hEnorm O v) s₀ :
            Real →L[Real] TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm O v s₀)) 1 by rfl]
    calc
      intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm O v s₀)
          (mfderiv 𝓘(Real, Real) I
            (intrinsicGeodesic (I := I) g hEnorm O v) s₀ 1)
          (1 - s₀) =
          intrinsicGeodesic (I := I) g hEnorm O v (1 - s₀ + s₀) :=
        hcontinue.symm
      _ = intrinsicGeodesic (I := I) g hEnorm O v 1 := by
        congr 1
        ring
      _ = x := hend
  have hmap_eq : B.hom uE = x :=
    by
      rw [huE]
      exact (B.hom_eq hsource).symm.trans hexp_tail
  have hscale_cont : Continuous (fun t : Real => t • uE) :=
    continuous_id.smul continuous_const
  have hsource_nhds :
      {t : Real | t • uE ∈ B.hom.source} ∈ 𝓝 (1 : Real) := by
    apply hscale_cont.continuousAt.preimage_mem_nhds
    rw [huE]
    simpa only [one_smul] using B.hom.open_source.mem_nhds hsource
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hsource_nhds
  let b : Real := 1 + ε / 2
  have hb : 1 < b := by
    dsimp [b]
    linarith
  have hsource_tail :
      ∀ t ∈ Set.Icc (1 : Real) b,
        t • uE ∈ B.hom.source := by
    intro t ht
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [b] at ht
    calc
      t - 1 ≤ ε / 2 := by linarith [ht.2]
      _ < ε := by linarith [hε]
  have htail_no :
      ∀ t ∈ Set.Ioc (0 : Real) 1,
        ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
          (t • uE) := by
    intro t ht
    have htModel :
        t • uE = tangentSpaceModelContinuousLinearEquiv (I := I) z.proj (t • u) := by
      dsimp only [uE, zE, u]
      rw [map_smul, map_smul]
    rw [htModel]
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.tail_no_conj
        (I := I) g hEnorm v hexp hlen_dist (hr_def ▸ hr) hs₀ t ht
  have hno :
      ∀ t ∈ Set.Ioo (0 : Real) b,
        ¬ DifferentialGeometry.Geometry.ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
          (t • uE) := by
    intro t ht
    rcases le_total t 1 with ht1 | h1t
    · exact htail_no t ⟨ht.1, ht1⟩
    · exact B.not_conj (hsource_tail t ⟨h1t, ht.2.le⟩)
  have hspeed :
      g.inner z.proj z.snd z.snd = g.inner O v v := by
    rw [show z.proj = intrinsicGeodesic (I := I) g hEnorm O v s₀ by
      exact DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj
        (I := I) g hEnorm O v s₀]
    rw [show z.snd =
        (mfderiv 𝓘(Real, Real) I
          (intrinsicGeodesic (I := I) g hEnorm O v) s₀ :
            Real →L[Real] TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm O v s₀)) 1 by rfl]
    exact DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm O v s₀
  have hu_norm :
      Real.sqrt (g.inner z.proj u u) = ell := by
    dsimp only [u]
    rw [DifferentialGeometry.Geometry.Exponential.sqrt_gInner_smul_self (I := I) g z.proj
      (sub_nonneg.mpr hs₀.2.le) z.snd, hspeed, hlen]
  have hleft :
      riemannianEDist I O z.proj = ENNReal.ofReal left := by
    simpa only [z, DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj, left] using
      DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.minSegment_edist
        (I := I) g hEnorm v hexp hlen hr_def hfin hs₀_closed
  have hleftPos : 0 < left := by
    exact mul_pos hs₀.1 hr
  refine ⟨{
    splitPoint := z.proj
    endpointVector := u
    initialLength := left
    terminalLength := ell
    branch := B
    conjugateScale := b
    initialLength_pos := hleftPos
    initialLength_nonneg := hleftPos.le
    terminalLength_pos := by
      exact mul_pos (sub_pos.mpr hs₀.2) hr
    length_sum := by
      dsimp [left, ell]
      ring
    half_le_terminalLength := by
      dsimp only [ell]
      nlinarith
    initial_edist := hleft
    endpointVector_norm := hu_norm
    source_mem := hsource
    map_eq := hmap_eq
    one_lt_conjugateScale := hb
    no_conjugate := hno
  }, rfl, rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabiTail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr : 0 < r)
    (hr_def : r = (riemannianEDist I O x).toReal) :
    Nonempty (CalabiTail (I := I) g hEnorm O x r) := by
  obtain ⟨tail, -, -⟩ := exists_calabiTail_of_split
    (I := I) g hEnorm v hexp hlen hr hr_def (1 / 4) (by norm_num) (by norm_num)
  exact ⟨tail⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabiTail_lt
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r R : Real} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr : 0 < r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (hrR : r < R) :
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      tail.initialLength + tail.terminalLength * tail.conjugateScale < R := by
  obtain ⟨tail⟩ :=
    exists_calabiTail (I := I) g hEnorm v hexp hlen hr hr_def
  let b' : Real :=
    min tail.conjugateScale (1 + (R - r) / (2 * tail.terminalLength))
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hden : 0 < 2 * tail.terminalLength := mul_pos (by norm_num) tail.terminalLength_pos
  have haux : 1 < 1 + (R - r) / (2 * tail.terminalLength) := by
    have : 0 < (R - r) / (2 * tail.terminalLength) := div_pos hgap hden
    linarith
  have hb' : 1 < b' := by
    exact lt_min tail.one_lt_conjugateScale haux
  have hb_le : b' ≤ tail.conjugateScale := min_le_left _ _
  let tail' : CalabiTail (I := I) g hEnorm O x r :=
    tail.shrink hb' hb_le
  refine ⟨tail', ?_⟩
  change tail.initialLength + tail.terminalLength * b' < R
  have hb_aux : b' ≤ 1 + (R - r) / (2 * tail.terminalLength) :=
    min_le_right _ _
  have hmul :
      tail.terminalLength * b' ≤
        tail.terminalLength * (1 + (R - r) / (2 * tail.terminalLength)) :=
    mul_le_mul_of_nonneg_left hb_aux tail.terminalLength_pos.le
  have hscale :
      tail.terminalLength * (1 + (R - r) / (2 * tail.terminalLength)) =
        tail.terminalLength + (R - r) / 2 := by
    field_simp [ne_of_gt tail.terminalLength_pos]
  calc
    tail.initialLength + tail.terminalLength * b' ≤
        tail.initialLength +
          tail.terminalLength * (1 + (R - r) / (2 * tail.terminalLength)) :=
      by linarith
    _ = r + (R - r) / 2 := by
      rw [hscale]
      linarith [tail.length_sum]
    _ < R := by linarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiSplitData.calabi_support_of_frame
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real}
    (S : CalabiSplitData (I := I) g hEnorm O x r)
    (w : Fin (Module.finrank Real E - 1) → TangentSpace I S.splitPoint)
    (hwLI : LinearIndependent Real w)
    (hwperp : ∀ i, g.inner S.splitPoint S.endpointVector (w i) = 0) :
    let rho : M → Real := fun y =>
      S.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius
        (I := I) g S.branch y
    ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
    rho x = r ∧
    (∀ᶠ y in 𝓝 x, (riemannianEDist I O y).toReal ≤ rho y) ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x ∧
    g.inner x
        (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
    laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x =
      DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveMean (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector)
          (fun i => DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi (I := I) g hEnorm S.splitPoint S.endpointVector (w i)) 1 /
        S.terminalLength := by
  classical
  dsimp only
  have hexp : expMapIntrinsic (I := I) g hEnorm S.splitPoint S.endpointVector = x :=
    (S.branch.hom_eq S.source_mem).trans S.map_eq
  have htarget : x ∈ S.branch.dom := by
    have hmem : S.branch.hom (S.endpointVector : E) ∈ S.branch.hom.target :=
      S.branch.hom.map_source S.source_mem
    rw [S.map_eq] at hmem
    exact hmem
  have hsqrt_pos :
      0 < Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector) := by
    rw [S.endpointVector_norm]
    exact S.terminalLength_pos
  have hu_pos : 0 < g.inner S.splitPoint S.endpointVector S.endpointVector :=
    Real.sqrt_pos.mp hsqrt_pos
  let rho : M → Real := fun y =>
    S.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y
  have hbr_inf :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_infAt (I := I) S.branch S.source_mem hu_pos
    rw [hexp] at h
    exact h
  have hrho_inf : ContMDiffAt I 𝓘(Real, Real) ∞ rho x := by
    exact contMDiffAt_const.add hbr_inf
  have hrad_x :
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch x = S.terminalLength := by
    calc
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch x =
          DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch
            (expMapIntrinsic (I := I) g hEnorm S.splitPoint S.endpointVector) :=
        congrArg (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) hexp.symm
      _ = Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector) :=
        DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_exp (I := I) S.branch S.source_mem
      _ = S.terminalLength := S.endpointVector_norm
  have hrho_x : rho x = r := by
    dsimp only [rho]
    rw [hrad_x, S.length_sum]
  have hupper :
      ∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y := by
    filter_upwards [
      S.branch.hom.open_target.mem_nhds htarget] with y hy
    have hrad_nonneg :
        0 ≤ DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y :=
      Real.sqrt_nonneg _
    have hdist :
        riemannianEDist I O y ≤
          ENNReal.ofReal S.initialLength +
            ENNReal.ofReal
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y) := by
      calc
        riemannianEDist I O y ≤
            riemannianEDist I O S.splitPoint +
              riemannianEDist I S.splitPoint y :=
          Manifold.riemannianEDist_triangle
        _ ≤ ENNReal.ofReal S.initialLength +
              ENNReal.ofReal
                (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch y) := by
          exact add_le_add S.initial_edist.le
            (S.branch.edist_le_radius hy)
    have hreal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal S.initialLength_nonneg,
      ENNReal.toReal_ofReal hrad_nonneg] at hreal
    exact hreal
  have hbr_diff :
      MDifferentiableAt I 𝓘(Real, Real)
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x :=
    hbr_inf.mdifferentiableAt (by simp)
  have hgrad_rho :
      gradientFun (I := I) g rho x =
        gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    calc
      gradientFun (I := I) g rho x =
          gradientFun (I := I) g (fun _ : M => S.initialLength) x +
            gradientFun (I := I) g
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
        exact gradientFun_add (I := I) g
          mdifferentiableAt_const hbr_diff
      _ = gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
        rw [gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm S.splitPoint S.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x =
        (Real.sqrt (g.inner S.splitPoint S.endpointVector S.endpointVector))⁻¹ •
          Vx := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.grad_branchRadius
        (I := I) S.branch S.source_mem hu_pos
    rw [hexp] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      exact h
  have hspeed :
      g.inner x Vx Vx =
        g.inner S.splitPoint S.endpointVector S.endpointVector := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq
        (I := I) g hEnorm S.splitPoint S.endpointVector 1
    rw [← expMapIntrinsic_def, hexp] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    exact h
  have hu_sq :
      g.inner S.splitPoint S.endpointVector S.endpointVector = S.terminalLength ^ 2 := by
    have hsq :=
      Real.sq_sqrt
        (metric_inner_self_nonneg (I := I) g S.splitPoint S.endpointVector)
    rw [S.endpointVector_norm] at hsq
    exact hsq.symm
  have hgrad_norm :
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 := by
    rw [hgrad_rho, hgrad_br,
      SmoothRiemannianMetric.metric_inner_smul_self (I := I) g x, hspeed, S.endpointVector_norm,
      hu_sq]
    field_simp [S.terminalLength_pos.ne']
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_open
      (I := I) S.branch S.source_mem hu_pos
  rw [hexp] at hxU
  have hrhoU :
      ContMDiffOn I 𝓘(Real, Real) ∞ rho U := by
    dsimp only [rho]
    change ContMDiffOn I 𝓘(Real, Real) ∞
      ((fun _ : M => S.initialLength) + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) U
    exact contMDiffOn_const.add hbrU
  have hrho_ev :
      ∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real) rho y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact
      ((hrhoU y hy).contMDiffAt
        (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hrho_grad :
      MDiffAt
        (T% fun y : M =>
          gradientFun (I := I) g rho y) x :=
    gradientFun_mdiffOn (I := I) g hUopen hrhoU hxU
  have hbr_ev :
      ∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real)
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact
      ((hbrU y hy).contMDiffAt
        (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbr_grad :
      MDiffAt
        (T% fun y : M =>
          gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) y) x :=
    gradientFun_mdiffOn (I := I) g hUopen hbrU hxU
  have hlap_rho :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x =
        laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g S.branch) x := by
    exact laplacian_add_const
      (I := I) (leviCivitaConnection (I := I) g) g S.initialLength hbr_ev hbr_grad
  have hlap_br :=
    DifferentialGeometry.Geometry.Comparison.Laplacian.branchLap_eq_mean
      (I := I) g hEnorm S.branch S.endpointVector w
        S.source_mem hu_pos hwLI hwperp (by simp)
  dsimp only at hlap_br
  rw [← expMapIntrinsic_def, hexp, S.endpointVector_norm] at hlap_br
  refine ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
    hgrad_norm, hlap_rho.trans hlap_br⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabi_support_of_tail_of_frame
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (w : Fin (Module.finrank Real E - 1) → TangentSpace I tail.splitPoint)
    (hwLI : LinearIndependent Real w)
    (hwperp : ∀ i, g.inner tail.splitPoint tail.endpointVector (w i) = 0) :
    let rho : M → Real := fun y =>
      tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius
        (I := I) g tail.branch y
    ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
    rho x = r ∧
    (∀ᶠ y in 𝓝 x, (riemannianEDist I O y).toReal ≤ rho y) ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x ∧
    g.inner x
        (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
    laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x =
      DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.curveMean (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector)
          (fun i => DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi (I := I) g hEnorm tail.splitPoint tail.endpointVector (w i)) 1 /
        tail.terminalLength :=
  CalabiSplitData.calabi_support_of_frame (I := I) g hEnorm tail.toCalabiSplitData w hwLI hwperp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem CalabiTail.inner_grad_support_eq_deriv
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (F : C^∞⟮I, M; Real⟯) :
    g.inner x (gradFun (I := I) g F x)
        (gradientFun (I := I) g
          (fun y => tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y) x) =
      deriv (F ∘ intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1 /
        tail.terminalLength := by
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  let rho : M → Real := fun y =>
    tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hbr_inf :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_infAt (I := I) tail.branch tail.source_mem hu_pos
    rw [tail.exp_eq] at h
    exact h
  have hbr_diff :
      MDifferentiableAt I 𝓘(Real, Real)
        (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x :=
    hbr_inf.mdifferentiableAt (by simp)
  have hgrad_rho :
      gradientFun (I := I) g rho x =
        gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    calc
      gradientFun (I := I) g rho x =
          gradientFun (I := I) g (fun _ : M => tail.initialLength) x +
            gradientFun (I := I) g
              (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
        exact gradientFun_add (I := I) g
          mdifferentiableAt_const hbr_diff
      _ = gradientFun (I := I) g
            (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
        rw [gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x =
        (Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector))⁻¹ • Vx := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.grad_branchRadius (I := I) tail.branch tail.source_mem hu_pos
    rw [tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      rfl
  have hderiv :
      deriv (F ∘ intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1 =
        g.inner x (gradFun (I := I) g F x) Vx := by
    have h := DifferentialGeometry.Geometry.Comparison.Hessian.deriv_comp_eq_inner_grad_velocity (I := I) g F.contMDiff
      (intrinsicGeodesic_contMDiff (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1
    rw [← expMapIntrinsic_def, tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      rfl
  change g.inner x (gradFun (I := I) g F x)
      (gradientFun (I := I) g rho x) = _
  rw [hgrad_rho, hgrad_br, map_smul, smul_eq_mul,
    tail.endpointVector_norm, hderiv]
  ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabi_support_of_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : Real) (hq : 0 ≤ q)
    {O x : M} {r : Real}
    (tail : CalabiTail (I := I) g hEnorm O x r)
    (hRic : 0 < Module.finrank Real E - 1 →
      let γ : Real → M :=
        intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector
      ∀ t ∈ Set.Ioo (0 : Real) tail.conjugateScale,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (γ t)
              (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) γ t)
              (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) γ t)
            (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) γ t)) :
    let rho : M → Real := fun y =>
      tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius
        (I := I) g tail.branch y
    ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
    rho x = r ∧
    (∀ᶠ y in 𝓝 x, (riemannianEDist I O y).toReal ≤ rho y) ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M => gradientFun (I := I) g rho y) x ∧
    g.inner x
        (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
    laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x ≤
      2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
        ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  classical
  dsimp only
  have hr : 0 < r := by
    rw [← tail.length_sum]
    exact add_pos tail.initialLength_pos tail.terminalLength_pos
  have hu_pos : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨w, hwLI, hwperp, hmean⟩ :=
    DifferentialGeometry.Geometry.Comparison.Volume.Bishop.exists_intrMean_on
      (I := I) g hEnorm tail.splitPoint tail.endpointVector q tail.conjugateScale
        hq tail.one_lt_conjugateScale hu_pos tail.no_conjugate hRic
  obtain ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
      hgrad_norm, hlap_eq⟩ :=
    calabi_support_of_tail_of_frame
      (I := I) g hEnorm tail w hwLI hwperp
  dsimp only at hmean
  rw [tail.endpointVector_norm] at hmean
  have hlap_bound :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (fun y => tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y) x ≤
        ((Module.finrank Real E - 1 : Nat) : Real) / tail.terminalLength +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
    rw [hlap_eq]
    exact hmean
  have hfrac :
      ((Module.finrank Real E - 1 : Nat) : Real) / tail.terminalLength ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r := by
    apply (div_le_iff₀ tail.terminalLength_pos).2
    rw [show
      2 * ((Module.finrank Real E - 1 : Nat) : Real) / r * tail.terminalLength =
        (2 * ((Module.finrank Real E - 1 : Nat) : Real) * tail.terminalLength) / r by
          ring]
    apply (le_div_iff₀ hr).2
    have hn :
        0 ≤ ((Module.finrank Real E - 1 : Nat) : Real) :=
      Nat.cast_nonneg _
    have hrell : r ≤ 2 * tail.terminalLength := by
      linarith [tail.half_le_terminalLength]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hrell)]
  refine ⟨hrho_inf, hrho_x, hupper, hrho_ev, hrho_grad,
    hgrad_norm, ?_⟩
  linarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabiData_lt
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : Real) (hq : 0 ≤ q)
    {O x : M} {R : Real}
    (hRic : 0 < Module.finrank Real E - 1 →
      ∀ y ∈ Metric.eball O (ENNReal.ofReal R),
        ∀ w : TangentSpace I y,
          -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
              g.inner y w w ≤ ricciTensor (I := I) g y w w)
    (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (hR : (riemannianEDist I O x).toReal < R) :
    let r := (riemannianEDist I O x).toReal
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      tail.initialLength + tail.terminalLength * tail.conjugateScale < R ∧
      let rho : M → Real := fun y =>
        tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (T% fun y : M => gradientFun (I := I) g rho y) x ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      laplacian (I := I) (leviCivitaConnection (I := I) g) g rho x ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  classical
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (DifferentialGeometry.Geometry.Exponential.riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r :=
    ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hexp, hlen⟩ :=
    DifferentialGeometry.Geometry.Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, hreach⟩ :=
    exists_calabiTail_lt (I := I) g hEnorm v hexp hlen hr rfl hR
  refine ⟨tail, hreach,
    calabi_support_of_tail (I := I) g hEnorm q hq tail ?_⟩
  intro hd
  dsimp only
  intro t ht
  apply hRic hd _ (tail.mem_eball hreach ⟨ht.1.le, ht.2.le⟩)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabiData
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : Real) (hq : 0 ≤ q)
    (hRic : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    let r := (riemannianEDist I O x).toReal
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      let rho : M → Real := fun y =>
        tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y) ∧
      (∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (T% fun y : M => gradientFun (I := I) g rho y) x ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      laplacian (I := I)
          (leviCivitaConnection (I := I) g) g rho x ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  classical
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (DifferentialGeometry.Geometry.Exponential.riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := by
    exact ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hexp, hlen⟩ :=
    DifferentialGeometry.Geometry.Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail⟩ :=
    exists_calabiTail (I := I) g hEnorm v hexp hlen hr rfl
  refine ⟨tail, calabi_support_of_tail (I := I) g hEnorm q hq tail ?_⟩
  intro _
  dsimp only
  intro t ht
  exact hRic _ _

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabiData_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (q : Real) (hq : 0 ≤ q)
    (hRic : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDistOf (I := I) g O x ≠ (⊤ : ENNReal)) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun y : M => TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := inferInstance
    letI : CompleteSpace M := hcomplete.complete
    let hEnorm : IsMetricNorm (I := I) (M := M) g :=
      fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
    let r := (riemannianEDist I O x).toReal
    ∃ tail : CalabiTail (I := I) g hEnorm O x r,
      let rho : M → Real := fun y =>
        tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y) ∧
      (∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(Real, Real) rho y) ∧
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (T% fun y : M => gradientFun (I := I) g rho y) x ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 ∧
      laplacian (I := I)
          (leviCivitaConnection (I := I) g) g rho x ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  intro hEnorm
  exact exists_calabiData (I := I) (M := M) g hEnorm q hq hRic hOx hfin

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabiDist_support
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : Real) (hq : 0 ≤ q)
    (hRic : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real,
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) ≤ 1 ∧
      laplacian (I := I)
          (leviCivitaConnection (I := I) g) g rho x ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  dsimp only
  obtain ⟨tail, hrho_inf, hrho_x, hupper, -, -,
      hgrad_norm, hlap⟩ :=
    exists_calabiData (I := I) g hEnorm q hq hRic hOx hfin
  exact
    ⟨fun y => tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y,
      hrho_inf, hrho_x, hupper, hgrad_norm.le, hlap⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabiDist_support_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (q : Real) (hq : 0 ≤ q)
    (hRic : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)))
    {O x : M} (hOx : O ≠ x)
    (hfin : riemannianEDistOf (I := I) g O x ≠ (⊤ : ENNReal)) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun y : M => TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := inferInstance
    letI : CompleteSpace M := hcomplete.complete
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real,
      ContMDiffAt I 𝓘(Real, Real) ∞ rho x ∧
      rho x = r ∧
      (∀ᶠ y in 𝓝 x,
        (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) ≤ 1 ∧
      laplacian (I := I)
          (leviCivitaConnection (I := I) g) g rho x ≤
        2 * ((Module.finrank Real E - 1 : Nat) : Real) / r +
          ((Module.finrank Real E - 1 : Nat) : Real) * q := by
  dsimp only
  obtain ⟨tail, hrho_inf, hrho_x, hupper, -, -, hgrad_norm, hlap⟩ :=
    exists_calabiData_of_complete_metric (I := I) g hcomplete q hq hRic hOx hfin
  exact ⟨_, hrho_inf, hrho_x, hupper, hgrad_norm.le, hlap⟩

private theorem continuousAt_fiber_smul
    {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace Real F]
    {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module Real (V b)]
    [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle Real F V]
    {b : X → B} {v : ∀ x, V (b x)} {a : X → Real} {x₀ : X}
    (hv : ContinuousAt (fun x => TotalSpace.mk' F (b x) (v x)) x₀)
    (ha : ContinuousAt a x₀) :
    ContinuousAt (fun x => TotalSpace.mk' F (b x) (a x • v x)) x₀ := by
  rw [FiberBundle.continuousAt_totalSpace] at hv ⊢
  refine ⟨hv.1, ?_⟩
  let e := trivializationAt F V (b x₀)
  have hb : ∀ᶠ x in 𝓝 x₀, b x ∈ e.baseSet :=
    hv.1 (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (b x₀)))
  have heq :
      (fun x => (e (TotalSpace.mk' F (b x) (a x • v x))).2) =ᶠ[𝓝 x₀]
        fun x => a x • (e (TotalSpace.mk' F (b x) (v x))).2 := by
    filter_upwards [hb] with x hx
    exact (e.linear Real hx).map_smul (a x) (v x)
  exact (ha.smul hv.2).congr_of_eventuallyEq heq

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem edistOf_le_two_arcs
    (g : SmoothRiemannianMetric I M)
    {γ δ : Real → M} {a b c d : Real}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hγ : ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b))
    (hδ : ContMDiffOn 𝓘(Real, Real) I 1 δ (Set.Icc c d))
    (hjoin : γ b = δ c) :
    riemannianEDistOf (I := I) g (γ a) (δ d) ≤
      ENNReal.ofReal
          (DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g γ a b) +
        ENNReal.ofReal
          (DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g δ c d) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist I (γ a) (δ d) ≤ _
  calc
    riemannianEDist I (γ a) (δ d) ≤
        riemannianEDist I (γ a) (γ b) +
          riemannianEDist I (γ b) (δ d) :=
      Manifold.riemannianEDist_triangle
    _ = riemannianEDist I (γ a) (γ b) +
          riemannianEDist I (δ c) (δ d) := by rw [hjoin]
    _ ≤ ENNReal.ofReal
          (DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g γ a b) +
        ENNReal.ofReal
          (DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g δ c d) :=
      add_le_add
        (riemannianEDistOf_le_arcLength (I := I) g hab hγ)
        (riemannianEDistOf_le_arcLength (I := I) g hcd hδ)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabi_tail_of
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (hOx : riemannianEDist I O x ≠ ⊤)
    (B : DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm x) :
    ∃ (v : TangentSpace I O) (s₀ : Real),
      expMapIntrinsic (I := I) g hEnorm O v = x ∧
      Real.sqrt (g.inner O v v) = (riemannianEDist I O x).toReal ∧
      0 < s₀ ∧ s₀ < 1 ∧
      let velocity : Real → TangentBundle I M :=
        DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm O v
      let tail : Real → TangentBundle I M := fun s =>
        ⟨(velocity s).proj, (1 - s) • (velocity s).snd⟩
      tail s₀ ∈ B.hom.source ∧
        ((tail s₀).proj, x) ∈ B.dom ∧
        expMapIntrinsic (I := I) g hEnorm (tail s₀).proj (tail s₀).snd = x ∧
        B.inv ((tail s₀).proj, x) = tail s₀ := by
  obtain ⟨v, hvx, hvmin⟩ :=
    DifferentialGeometry.Geometry.Exponential.minExp_of_ne_top
      (I := I) g hEnorm O x hOx
  let velocity : Real → TangentBundle I M :=
    DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm O v
  let tail : Real → TangentBundle I M := fun s =>
    ⟨(velocity s).proj, (1 - s) • (velocity s).snd⟩
  have hvelocity : Continuous velocity :=
    (DifferentialGeometry.Geometry.Exponential.Intrinsic.lift_isIntegral (I := I) g hEnorm O v).continuous
  have htail : ContinuousAt tail 1 := by
    apply continuousAt_fiber_smul hvelocity.continuousAt
    fun_prop
  have hvelocity_one : (velocity 1).proj = x := by
    change intrinsicGeodesic (I := I) g hEnorm O v 1 = x
    simpa only [expMapIntrinsic_def] using hvx
  have htail_one :
      tail 1 = (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M) := by
    apply TotalSpace.ext hvelocity_one
    apply heq_of_eq
    simp only [tail, sub_self, zero_smul]
    rfl
  have htail_mem : tail 1 ∈ B.hom.source := by
    rw [htail_one]
    exact B.zero_mem
  have hsource_nhds : {s : Real | tail s ∈ B.hom.source} ∈ 𝓝 (1 : Real) :=
    htail.preimage_mem_nhds (B.hom.open_source.mem_nhds htail_mem)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hsource_nhds
  let d : Real := min ε 1 / 2
  let s₀ : Real := 1 - d
  have hd_pos : 0 < d := by
    dsimp [d]
    exact half_pos (lt_min hε zero_lt_one)
  have hd_lt_one : d < 1 := by
    dsimp [d]
    nlinarith [min_le_right ε (1 : Real)]
  have hd_lt_ε : d < ε := by
    dsimp [d]
    nlinarith [min_le_left ε (1 : Real), lt_min hε zero_lt_one]
  have hs₀_pos : 0 < s₀ := by
    dsimp [s₀]
    linarith
  have hs₀_lt : s₀ < 1 := by
    dsimp [s₀]
    linarith
  have hs₀_ball : s₀ ∈ Metric.ball (1 : Real) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |s₀ - 1| = d := by
      dsimp [s₀]
      rw [abs_of_nonpos]
      · ring
      · linarith
    rw [this]
    exact hd_lt_ε
  have hs₀_source : tail s₀ ∈ B.hom.source := hε_sub hs₀_ball
  have hs₀_exp :
      expMapIntrinsic (I := I) g hEnorm (tail s₀).proj (tail s₀).snd = x := by
    have hcontinue :=
      congrFun (DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_continuation (I := I) g hEnorm O v s₀) (1 - s₀)
    have hend :
        intrinsicGeodesic (I := I) g hEnorm O v 1 = x := by
      simpa only [expMapIntrinsic_def] using hvx
    change intrinsicGeodesic (I := I) g hEnorm (velocity s₀).proj
      ((1 - s₀) • (velocity s₀).snd) 1 = x
    rw [intrinsicGeodesic_smul (I := I) g hEnorm]
    rw [show (velocity s₀).proj =
        intrinsicGeodesic (I := I) g hEnorm O v s₀ by
          exact DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_proj
            (I := I) g hEnorm O v s₀]
    rw [show (velocity s₀).snd =
        (mfderiv 𝓘(Real, Real) I
          (intrinsicGeodesic (I := I) g hEnorm O v) s₀ :
            Real →L[Real] TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm O v s₀)) 1 by rfl]
    calc
      intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm O v s₀)
          (mfderiv 𝓘(Real, Real) I
            (intrinsicGeodesic (I := I) g hEnorm O v) s₀ 1)
          (1 - s₀) =
          intrinsicGeodesic (I := I) g hEnorm O v (1 - s₀ + s₀) :=
        hcontinue.symm
      _ = intrinsicGeodesic (I := I) g hEnorm O v 1 := by
        congr 1
        ring
      _ = x := hend
  have hs₀_dom : ((tail s₀).proj, x) ∈ B.dom := by
    have hmap : B.hom (tail s₀) ∈ B.hom.target :=
      B.hom.map_source hs₀_source
    have hhom : B.hom (tail s₀) = ((tail s₀).proj, x) := by
      have hdiag :
          DifferentialGeometry.Geometry.Exponential.Variation.Smoothness.diagExp (I := I) g hEnorm (tail s₀) = ((tail s₀).proj, x) := by
        change ((tail s₀).proj,
          expMapIntrinsic (I := I) g hEnorm (tail s₀).proj (tail s₀).snd) =
            ((tail s₀).proj, x)
        rw [hs₀_exp]
      change (fun u ↦ B.hom u) (tail s₀) = ((tail s₀).proj, x)
      exact (B.hom_eq hs₀_source).trans hdiag
    change ((tail s₀).proj, x) ∈ B.hom.target
    rwa [← hhom]
  refine ⟨v, s₀, hvx, hvmin, hs₀_pos, hs₀_lt, ?_⟩
  dsimp only
  refine ⟨hs₀_source, hs₀_dom, hs₀_exp, ?_⟩
  exact B.inv_eq_of_exp hs₀_source hs₀_exp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_calabi_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O x : M) (hOx : riemannianEDist I O x ≠ ⊤) :
    ∃ (v : TangentSpace I O) (s₀ : Real),
      expMapIntrinsic (I := I) g hEnorm O v = x ∧
      Real.sqrt (g.inner O v v) = (riemannianEDist I O x).toReal ∧
      0 < s₀ ∧ s₀ < 1 ∧
      let velocity : Real → TangentBundle I M :=
        DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm O v
      let tail : Real → TangentBundle I M := fun s =>
        ⟨(velocity s).proj, (1 - s) • (velocity s).snd⟩
      tail s₀ ∈
          (DifferentialGeometry.Geometry.Exponential.DiagonalExponential.standardDiagonalInverseBranch
            (I := I) g hEnorm x).hom.source ∧
        ((tail s₀).proj, x) ∈
          (DifferentialGeometry.Geometry.Exponential.DiagonalExponential.standardDiagonalInverseBranch
            (I := I) g hEnorm x).dom ∧
        expMapIntrinsic (I := I) g hEnorm (tail s₀).proj (tail s₀).snd = x ∧
        (DifferentialGeometry.Geometry.Exponential.DiagonalExponential.standardDiagonalInverseBranch
          (I := I) g hEnorm x).inv
          ((tail s₀).proj, x) = tail s₀ := by
  exact calabi_tail_of (I := I) g hEnorm O x hOx
    (DifferentialGeometry.Geometry.Exponential.DiagonalExponential.standardDiagonalInverseBranch (I := I) g hEnorm x)

omit [SigmaCompactSpace M] in
theorem exists_calabi_coefficient_of_abs_ricci_le
    (g : SmoothRiemannianMetric I M)
    {Λ : Real}
    (hΛ : 0 ≤ Λ)
    (hricQuad : ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) g y v v| ≤
        Λ * g.inner y v v) :
    let dNat : Nat := Module.finrank Real E
    let d : Real := (dNat : Real)
    let nNat : Nat := dNat - 1
    let n : Real := (nNat : Real)
    ∃ q : Real,
      0 ≤ q ∧
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) g (-(n * q ^ 2)) ∧
      n * q = Real.sqrt ((d - 1) * Λ) := by
  dsimp only
  let dNat : Nat := Module.finrank Real E
  let d : Real := (dNat : Real)
  let nNat : Nat := dNat - 1
  let n : Real := (nNat : Real)
  have hdNat_pos : 0 < dNat := by
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  have hdNat_one : 1 ≤ dNat := hdNat_pos
  have hdn : d - 1 = n := by
    dsimp only [d, n, nNat]
    rw [Nat.cast_sub hdNat_one]
    norm_num
  let q : Real :=
    if nNat = 0 then 0 else Real.sqrt (Λ / n)
  have hq : 0 ≤ q := by
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  have hRicLower :
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) g (-(n * q ^ 2)) := by
    by_cases hn0 : nNat = 0
    · have hd1 : dNat = 1 := by omega
      simpa only [q, hn0, ite_eq_left, zero_pow, zero_mul, mul_zero, neg_zero,
        n, nNat, hd1, Nat.cast_zero] using
        (DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricciLower_dim1
          (I := I) g hd1)
    · have hnNat_pos : 0 < nNat := Nat.pos_of_ne_zero hn0
      have hn : 0 < n := by
        dsimp only [n]
        exact_mod_cast hnNat_pos
      have hq_sq : q ^ 2 = Λ / n := by
        dsimp only [q]
        rw [ite_eq_right hn0, Real.sq_sqrt (div_nonneg hΛ hn.le)]
      intro y v
      have habs := hricQuad y v
      have hneg :
          -(Λ * g.inner y v v) ≤
            ricciTensor (I := I) g y v v :=
        neg_le_of_abs_le habs
      rw [hq_sq]
      have hcoeff : n * (Λ / n) = Λ := by
        field_simp
      rw [hcoeff]
      simpa only [neg_mul] using hneg
  have hnq :
      n * q = Real.sqrt ((d - 1) * Λ) := by
    by_cases hn0 : nNat = 0
    · simp only [q, hn0, ite_eq_left, n, Nat.cast_zero, zero_mul, mul_zero,
        hdn, Real.sqrt_zero]
    · rw [hdn]
      have hnNat_pos : 0 < nNat := Nat.pos_of_ne_zero hn0
      have hn : 0 < n := by
        dsimp only [n]
        exact_mod_cast hnNat_pos
      have hq_def : q = Real.sqrt (Λ / n) := by
        simp only [q, hn0, ite_false]
      have hq_nonneg : 0 ≤ q := hq
      have hq_sq : q ^ 2 = Λ / n := by
        rw [hq_def, Real.sq_sqrt (div_nonneg hΛ hn.le)]
      have hright_sq :
          (Real.sqrt (n * Λ)) ^ 2 = n * Λ :=
        Real.sq_sqrt (mul_nonneg hn.le hΛ)
      have hleft_nonneg : 0 ≤ n * q := mul_nonneg hn.le hq_nonneg
      have hright_nonneg :
          0 ≤ Real.sqrt (n * Λ) := Real.sqrt_nonneg _
      have hscale : n * q ^ 2 = Λ := by
        rw [hq_sq]
        field_simp
      have hleft_sq : (n * q) ^ 2 = n * Λ := by
        nlinarith
      nlinarith
  exact ⟨q, hq, hRicLower, hnq⟩

end DifferentialGeometry
