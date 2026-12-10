module

public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Analysis.Real.SqrtPow
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Curvature.AsymptoticScalarCurvature
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def ballVolume (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure (I := I) (M := M) g
    {x : M | riemannianEDist I p x < ENNReal.ofReal r}

def normalizedBallVolume (g : SmoothRiemannianMetric I M) (p : M)
    (R : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ballVolume g p R.1 /
    ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) * R.1 ^ Module.finrank ℝ E)

def asymptoticVolumeRatio (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  ⨅ R : Set.Ioi (0 : ℝ), normalizedBallVolume g p R

theorem normalizedBallVolume_antitone [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0) :
    Antitone (normalizedBallVolume g p) := by
  intro r R hrR
  let n : ℕ := Module.finrank ℝ E
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hω : 0 < Volume.Model.euclideanUnitBallVolume n := Volume.Model.euclideanUnitBallVolume_pos n
  have hdenR : 0 < ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume n * R.1 ^ n) :=
    ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos R.2 n))
  have hdenr : 0 < ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume n * r.1 ^ n) :=
    ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos r.2 n))
  have hrel := Segment.Ball.segmentBall_vol_pow (I := I) g hEnorm p r.2 hrR hRic
  change ballVolume g p R.1 /
      ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume n * R.1 ^ n) ≤
    ballVolume g p r.1 /
      ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume n * r.1 ^ n)
  apply (ENNReal.div_le_iff hdenR.ne' ENNReal.ofReal_ne_top).2
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hdenr.ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  calc
    ballVolume g p R.1 * ENNReal.ofReal
        (Volume.Model.euclideanUnitBallVolume n * r.1 ^ n) =
        ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume n) *
          (ballVolume g p R.1 * ENNReal.ofReal (r.1 ^ n)) := by
      rw [ENNReal.ofReal_mul hω.le]
      ac_rfl
    _ ≤ ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume n) *
        (ENNReal.ofReal (R.1 ^ n) * ballVolume g p r.1) := by
      exact mul_le_mul_right hrel _
    _ = ballVolume g p r.1 * ENNReal.ofReal
        (Volume.Model.euclideanUnitBallVolume n * R.1 ^ n) := by
      rw [ENNReal.ofReal_mul hω.le]
      ac_rfl

theorem ballVolume_power_ratio [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ballVolume g p R / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
      ballVolume g p r / ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
  let n : ℕ := Module.finrank ℝ E
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hdenR : 0 < ENNReal.ofReal (R ^ n) :=
    ENNReal.ofReal_pos.mpr (pow_pos hR n)
  have hdenr : 0 < ENNReal.ofReal (r ^ n) :=
    ENNReal.ofReal_pos.mpr (pow_pos hr n)
  have hrel := Segment.Ball.segmentBall_vol_pow (I := I) g hEnorm p hr hrR hRic
  apply (ENNReal.div_le_iff hdenR.ne' ENNReal.ofReal_ne_top).2
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hdenr.ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa [n, ballVolume, mul_comm] using hrel

theorem ballVolume_radius_transfer [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) * ballVolume g p R ≤
      ballVolume g p r := by
  let n : ℕ := Module.finrank ℝ E
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hdenR : 0 < ENNReal.ofReal (R ^ n) :=
    ENNReal.ofReal_pos.mpr (pow_pos hR n)
  have hrel := Segment.Ball.segmentBall_vol_pow (I := I) g hEnorm p hr hrR hRic
  change ENNReal.ofReal ((r / R) ^ n) * ballVolume g p R ≤ ballVolume g p r
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hR n),
    ← ENNReal.mul_div_right_comm]
  apply (ENNReal.div_le_iff hdenR.ne' ENNReal.ofReal_ne_top).2
  simpa [n, ballVolume, mul_comm, mul_left_comm, mul_assoc] using hrel

theorem tendsto_normalizedBallVolume_atTop [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0) :
    Tendsto (normalizedBallVolume g p) atTop
      (𝓝 (asymptoticVolumeRatio g p)) := by
  exact tendsto_atTop_iInf (normalizedBallVolume_antitone g hEnorm p hRic)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_le_normalizedBallVolume
    (g : SmoothRiemannianMetric I M) (p : M) (R : Set.Ioi (0 : ℝ)) :
    asymptoticVolumeRatio g p ≤ normalizedBallVolume g p R := by
  exact iInf_le (normalizedBallVolume g p) R

theorem ballVolume_le_euclidean [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0)
    {R : ℝ} (hR : 0 < R) :
    ballVolume g p R ≤ ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
        R ^ Module.finrank ℝ E) := by
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hRic0 : RicciBoundedBelow (I := I) g
      (-((Module.finrank ℝ E - 1 : ℕ) * (0 : ℝ) ^ 2)) := by
    simpa using hRic
  have hupper := Segment.Ball.segmentBall_vol_le_euclidean (I := I) g hEnorm p
    (q := 0) (le_refl 0) hR hRic0
  have hmodel :
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
          ENNReal.ofReal (Bishop.hyperbolicRadialVolume 0 (n - 1) R) =
        ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume n * R ^ n) := by
    rw [← ofReal_modelVolume_neg_sq 0 R n hn (le_refl 0)]
    norm_num only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero]
    rw [modelVolume_zero n R hn]
  exact hupper.trans_eq hmodel

theorem normalizedBallVolume_le_one [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0)
    (R : Set.Ioi (0 : ℝ)) :
    normalizedBallVolume g p R ≤ 1 := by
  let n : ℕ := Module.finrank ℝ E
  have hω : 0 < Volume.Model.euclideanUnitBallVolume n := Volume.Model.euclideanUnitBallVolume_pos n
  have hden : 0 < ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume n * R.1 ^ n) :=
    ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos R.2 n))
  apply (ENNReal.div_le_iff hden.ne' ENNReal.ofReal_ne_top).2
  simpa only [one_mul] using ballVolume_le_euclidean g hEnorm p hRic R.2

theorem asymptoticVolumeRatio_mem_Icc [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0) :
    asymptoticVolumeRatio g p ∈ Set.Icc (0 : ℝ≥0∞) 1 := by
  let R : Set.Ioi (0 : ℝ) := ⟨1, by simp⟩
  refine ⟨bot_le, ?_⟩
  exact (asymptoticVolumeRatio_le_normalizedBallVolume g p R).trans
    (normalizedBallVolume_le_one g hEnorm p hRic R)

theorem asymptoticVolumeRatio_ne_top [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (hRic : RicciBoundedBelow (I := I) g 0) :
    asymptoticVolumeRatio g p ≠ ⊤ := by
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (asymptoticVolumeRatio_mem_Icc g hEnorm p hRic).2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_mul_euclidean_le_ballVolume
    (g : SmoothRiemannianMetric I M) (p : M)
    {R : ℝ} (hR : 0 < R) :
    asymptoticVolumeRatio g p * ENNReal.ofReal
        (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
          R ^ Module.finrank ℝ E) ≤
      ballVolume g p R := by
  let n : ℕ := Module.finrank ℝ E
  have hω : 0 < Volume.Model.euclideanUnitBallVolume n := Volume.Model.euclideanUnitBallVolume_pos n
  have hden : 0 < ENNReal.ofReal
      (Volume.Model.euclideanUnitBallVolume n * R ^ n) :=
    ENNReal.ofReal_pos.mpr (mul_pos hω (pow_pos hR n))
  exact (ENNReal.le_div_iff_mul_le (Or.inl hden.ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp
      (asymptoticVolumeRatio_le_normalizedBallVolume g p ⟨R, hR⟩)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem ballVolume_lower_of_le_asymptoticVolumeRatio
    (g : SmoothRiemannianMetric I M) (p : M) {v R : ℝ}
    (hv : ENNReal.ofReal v ≤ asymptoticVolumeRatio g p) (hR : 0 < R) :
    ENNReal.ofReal v * ENNReal.ofReal
        (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
          R ^ Module.finrank ℝ E) ≤
      ballVolume g p R := by
  have hmul :
      ENNReal.ofReal v * ENNReal.ofReal
          (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
            R ^ Module.finrank ℝ E) ≤
        asymptoticVolumeRatio g p * ENNReal.ofReal
          (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
            R ^ Module.finrank ℝ E) := by
    simpa only [mul_comm] using
      (mul_le_mul_right hv
        (ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
          R ^ Module.finrank ℝ E)))
  exact hmul.trans (asymptoticVolumeRatio_mul_euclidean_le_ballVolume g p hR)

theorem nonnegativeRicciAVR [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    (∀ ⦃r R : ℝ⦄, 0 < r → r ≤ R →
        ballVolume g p R / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
          ballVolume g p r / ENNReal.ofReal (r ^ Module.finrank ℝ E)) ∧
    (∀ ⦃r R : ℝ⦄, 0 < r → r ≤ R →
        ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) * ballVolume g p R ≤
          ballVolume g p r) ∧
    (∀ ⦃R : ℝ⦄, 0 < R →
        ballVolume g p R ≤ ENNReal.ofReal
          (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
            R ^ Module.finrank ℝ E)) ∧
    Tendsto (normalizedBallVolume g p) atTop
      (𝓝 (asymptoticVolumeRatio g p)) ∧
    asymptoticVolumeRatio g p ∈ Set.Icc (0 : ℝ≥0∞) 1 ∧
    ∀ ⦃R : ℝ⦄, 0 < R →
      asymptoticVolumeRatio g p * ENNReal.ofReal
          (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E) *
            R ^ Module.finrank ℝ E) ≤
        ballVolume g p R := by
  refine ⟨?_, ?_, ?_, tendsto_normalizedBallVolume_atTop g hEnorm p hRic,
    asymptoticVolumeRatio_mem_Icc g hEnorm p hRic, ?_⟩
  · intro r R hr hrR
    exact ballVolume_power_ratio g hEnorm p hRic hr hrR
  · intro r R hr hrR
    exact ballVolume_radius_transfer g hEnorm p hRic hr hrR
  · intro R hR
    exact ballVolume_le_euclidean g hEnorm p hRic hR
  · intro R hR
    exact asymptoticVolumeRatio_mul_euclidean_le_ballVolume g p hR

section IntrinsicBasepoint

variable [ConnectedSpace M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem intrinsic_asymptoticVolumeRatio_basepoint_le
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow (I := I) g 0) (p q : M) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g q ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p := by
  have hp : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_one
        g hcomplete hRic p)
  let b : ℝ :=
    (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p).toReal
  have hcontinuous : Continuous (fun delta : ℝ =>
      ENNReal.ofReal ((1 + delta) ^ Module.finrank ℝ E * b)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun delta : ℝ =>
      ENNReal.ofReal ((1 + delta) ^ Module.finrank ℝ E * b))
      (𝓝[>] (0 : ℝ)) (𝓝
        (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p)) := by
    simpa only [add_zero, one_pow, one_mul, b, ENNReal.ofReal_toReal hp] using
      (hcontinuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with delta (hdelta : 0 < delta)
  have h := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_basepoint_le_mul
    g hcomplete hRic p q delta hdelta
  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_toReal hp]
  exact h

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_basepoint_eq
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow (I := I) g 0) (p q : M) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p =
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g q :=
  le_antisymm (intrinsic_asymptoticVolumeRatio_basepoint_le g hcomplete hRic q p)
    (intrinsic_asymptoticVolumeRatio_basepoint_le g hcomplete hRic p q)

end IntrinsicBasepoint

section AsymptoticComparison

variable [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] in
private theorem avrComparison_denominator_tendsto_top (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r : ℝ => DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n * ENNReal.ofReal (r ^ n))
      atTop (𝓝 (⊤ : ℝ≥0∞)) := by
  have hpow : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n))
      atTop (𝓝 (⊤ : ℝ≥0∞)) := by
    simpa only [Function.comp_def] using
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop hn)
  have hmul := ENNReal.Tendsto.const_mul (a := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n)
    hpow (Or.inl ENNReal.top_ne_zero)
  simpa only [ENNReal.mul_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne'] using hmul

private local instance avrComparisonMeasurable : MeasurableSpace M := borel M
private local instance avrComparisonBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] in
private theorem avrComparison_ballVolume_le_add
    (g h : SmoothRiemannianMetric I M) (p : M) {K : Set M} (hK : MeasurableSet K)
    {Q : ℝ} (hQ : 0 < Q)
    (hdist : ∀ x : M, riemannianEDistOf (I := I) h p x ≤
      riemannianEDistOf (I := I) g p x)
    (hmetric : ∀ x : M, x ∉ K → ∀ v : TangentSpace I x,
      Q * g.inner x v v ≤ h.inner x v v) (r : ℝ) :
    ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
      riemannianVolumeMeasure (I := I) (M := M) h (riemannianBallOf h p r) +
        ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
          riemannianVolumeMeasure (I := I) (M := M) g K := by
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))
  let A : Set M := riemannianBallOf g p r \ K
  have hball : MeasurableSet (riemannianBallOf g p r) := by
    have hcont : Continuous (fun x : M => riemannianEDistOf (I := I) g p x) :=
      Distance.continuous_riemannianEDist (I := I) g p
    exact (isOpen_lt hcont continuous_const).measurableSet
  have hA : MeasurableSet A := hball.diff hK
  have hlocal := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on h (scaleMetric Q hQ g) hA
    (Q := 1) one_pos (fun x hx v => by
      simpa only [scaleMetric_inner, one_mul] using hmetric x hx.2 v)
  have hscale : riemannianVolumeMeasure (I := I) (M := M) (scaleMetric Q hQ g) A =
      k * riemannianVolumeMeasure (I := I) (M := M) g A := by
    rw [volume_scale_apply]
    dsimp only [k]
    rw [sqrt_pow_eq_pow_sqrt Q hQ.le, ENNReal.ofReal_pow (Real.sqrt_nonneg Q)]
  rw [hscale] at hlocal
  simp only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hlocal
  have hAsubset : A ⊆ riemannianBallOf h p r := by
    intro x hx
    exact lt_of_le_of_lt (hdist x) hx.1
  have houtside : k * riemannianVolumeMeasure (I := I) (M := M) g A ≤
      riemannianVolumeMeasure (I := I) (M := M) h (riemannianBallOf h p r) :=
    hlocal.trans (measure_mono hAsubset)
  have hinside : k * riemannianVolumeMeasure (I := I) (M := M) g
      (riemannianBallOf g p r ∩ K) ≤ k * riemannianVolumeMeasure (I := I) (M := M) g K :=
    mul_le_mul_right (measure_mono inter_subset_right) k
  change k * riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤ _
  rw [← measure_sdiff_add_inter (riemannianBallOf g p r) hK, mul_add]
  exact add_le_add houtside hinside

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_mul_le_of_metric_lower_off_compact
    (g h : SmoothRiemannianMetric I M)
    (hgcomplete : RiemannianMetricComplete g) (hhcomplete : RiemannianMetricComplete h)
    (hgRic : RicciBoundedBelow (I := I) g 0) (hhRic : RicciBoundedBelow (I := I) h 0)
    (p : M) {K : Set M} (hK : IsCompact K) {Q : ℝ} (hQ : 0 < Q)
    (hdist : ∀ x : M, riemannianEDistOf (I := I) h p x ≤
      riemannianEDistOf (I := I) g p x)
    (hmetric : ∀ x : M, x ∉ K → ∀ v : TangentSpace I x,
      Q * g.inner x v v ≤ h.inner x v v) :
    ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) * DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio h p := by
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))
  let den : ℝ → ℝ≥0∞ := fun r => DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
    ENNReal.ofReal (r ^ Module.finrank ℝ E)
  let C : ℝ≥0∞ := k * riemannianVolumeMeasure (I := I) (M := M) g K
  let _ : IsLocallyFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) g
  have hKfinite : riemannianVolumeMeasure (I := I) (M := M) g K ≠ ⊤ := hK.measure_lt_top.ne
  have hkfinite : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCfinite : C ≠ ⊤ := ENNReal.mul_ne_top hkfinite hKfinite
  have hden : Tendsto den atTop (𝓝 (⊤ : ℝ≥0∞)) :=
    avrComparison_denominator_tendsto_top _ (NeZero.ne (Module.finrank ℝ E))
  have herror : Tendsto (fun r : ℝ => C / den r) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.div_top] using
      ENNReal.Tendsto.const_div (a := C) hden (Or.inr hCfinite)
  have hleft : Tendsto (fun r : ℝ => k * DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p r)
      atTop (𝓝 (k * DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p)) :=
    ENNReal.Tendsto.const_mul (DifferentialGeometry.Geometry.Comparison.Volume.tendsto_normalizedBallVolumeRatio_atTop g hgcomplete hgRic p)
      (Or.inr hkfinite)
  have hright : Tendsto (fun r : ℝ => DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio h p r + C / den r)
      atTop (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio h p)) := by
    simpa only [add_zero] using
      (DifferentialGeometry.Geometry.Comparison.Volume.tendsto_normalizedBallVolumeRatio_atTop h hhcomplete hhRic p).add herror
  apply le_of_tendsto_of_tendsto' hleft hright
  intro r
  have hraw := avrComparison_ballVolume_le_add g h p hK.isClosed.measurableSet
    hQ hdist hmetric r
  change k * (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) / den r) ≤
    riemannianVolumeMeasure (I := I) (M := M) h (riemannianBallOf h p r) / den r + C / den r
  simpa only [div_eq_mul_inv, add_mul, mul_assoc, C, k] using
    mul_le_mul_left hraw (den r)⁻¹

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_le_of_additive_distance_and_metric_le
    (g h : SmoothRiemannianMetric I M)
    (hgcomplete : RiemannianMetricComplete g) (hhcomplete : RiemannianMetricComplete h)
    (hgRic : RicciBoundedBelow (I := I) g 0) (hhRic : RicciBoundedBelow (I := I) h 0)
    (p : M) {C : ℝ} (hC : 0 ≤ C)
    (hdist : ∀ x : M, (riemannianEDistOf (I := I) g p x).toReal - C ≤
      (riemannianEDistOf (I := I) h p x).toReal)
    (hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      h.inner x v v ≤ g.inner x v v) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio h p ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p := by
  have hvolume : riemannianVolumeMeasure (I := I) (M := M) h ≤
      riemannianVolumeMeasure (I := I) (M := M) g := by
    simpa only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_smul] using
      volumeMeasure_le g h (Q := 1) one_pos (fun x v => by
        simpa only [one_mul] using hmetric x v)
  have hballs (r : ℝ) : riemannianBallOf h p r ⊆ riemannianBallOf g p (r + C) := by
    intro x hx
    apply (DifferentialGeometry.Geometry.Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt g p x (r + C)).mpr
    have hxreal := (DifferentialGeometry.Geometry.Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt h p x r).mp hx
    have hd := hdist x
    linarith
  have hfiniteRadius (r : ℝ) (hr : 0 < r) :
      DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio h p r ≤
        ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
          DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p (r + C) := by
    have ha : 0 < 1 + C / r := by
      have hdiv := div_nonneg hC hr.le
      linarith
    have hscale : (1 + C / r) * r = r + C := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    have hmeasure : riemannianVolumeMeasure (I := I) (M := M) h (riemannianBallOf h p r) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p (r + C)) :=
      (hvolume (riemannianBallOf h p r)).trans (measure_mono (hballs r))
    calc
      DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio h p r ≤
          riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p (r + C)) /
            (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
              ENNReal.ofReal (r ^ Module.finrank ℝ E)) :=
        mul_le_mul_left hmeasure _
      _ = ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
          DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p (r + C) := by
        simpa only [hscale] using DifferentialGeometry.Geometry.Comparison.Volume.riemannianVolumeMeasure_ball_div_eq_pow_mul_normalizedBallVolumeRatio g p r (1 + C / r) ha
  have hfraction : Tendsto (fun r : ℝ => C / r) atTop (𝓝 (0 : ℝ)) :=
    tendsto_id.const_div_atTop C
  have hsum : Tendsto (fun r : ℝ => 1 + C / r) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hfraction
  have hpower : Tendsto (fun r : ℝ => (1 + C / r) ^ Module.finrank ℝ E)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using hsum.pow (Module.finrank ℝ E)
  have hfactor : Tendsto
      (fun r : ℝ => ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [Function.comp_def, _root_.ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hpower
  have hshift : Tendsto (fun r : ℝ => r + C) atTop atTop :=
    tendsto_atTop_add_const_right atTop C tendsto_id
  have hratio : Tendsto (fun r : ℝ => DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p (r + C))
      atTop (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p)) := by
    simpa only [Function.comp_def] using
      (DifferentialGeometry.Geometry.Comparison.Volume.tendsto_normalizedBallVolumeRatio_atTop g hgcomplete hgRic p).comp hshift
  have hright : Tendsto
      (fun r : ℝ => ENNReal.ofReal ((1 + C / r) ^ Module.finrank ℝ E) *
        DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p (r + C))
      atTop (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul hfactor (Or.inl one_ne_zero)
      hratio (Or.inr ENNReal.one_ne_top)
  apply le_of_tendsto_of_tendsto
    (DifferentialGeometry.Geometry.Comparison.Volume.tendsto_normalizedBallVolumeRatio_atTop h hhcomplete hhRic p) hright
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact hfiniteRadius r (one_pos.trans_le hr)

end AsymptoticComparison

section FiniteAsymptoticScalarCurvatureRatio

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

private theorem finiteAscr_alpha_bounds {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    let a := min (1 / 2 : ℝ) (1 / (2 * Real.sqrt (C * B)))
    0 < a ∧ a ≤ 1 / 2 ∧ 4 * a ^ 2 * C * B ≤ 1 := by
  let a := min (1 / 2 : ℝ) (1 / (2 * Real.sqrt (C * B)))
  have hs : 0 < Real.sqrt (C * B) := Real.sqrt_pos.mpr (mul_pos hC hB)
  have ha : 0 < a := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  have hhalf : a ≤ 1 / 2 := min_le_left _ _
  have hsmall : a ≤ 1 / (2 * Real.sqrt (C * B)) := min_le_right _ _
  have hmul : a * (2 * Real.sqrt (C * B)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall
  have hsquare := (sq_le_sq₀ (mul_nonneg ha.le (by positivity)) zero_le_one).mpr hmul
  have hsqrt := Real.sq_sqrt (mul_pos hC hB).le
  refine ⟨ha, hhalf, ?_⟩
  calc
    4 * a ^ 2 * C * B = (a * (2 * Real.sqrt (C * B))) ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt]
      ring
    _ ≤ 1 := by simpa only [one_pow] using hsquare

private theorem finiteAscr_normalized_lower_identity
    (n : ℕ) (kappa a D : ℝ) (ha : 0 < a) (hD : 0 < D) :
    (ENNReal.ofReal kappa * ENNReal.ofReal (a * D) ^ n) /
        (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n * ENNReal.ofReal (((1 + a) * D) ^ n)) =
      (ENNReal.ofReal kappa / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n) *
        ENNReal.ofReal (a / (1 + a)) ^ n := by
  have hb : 0 < 1 + a := by positivity
  rw [← ENNReal.ofReal_pow (mul_pos ha hD).le]
  rw [ENNReal.mul_div_mul_comm
    (Or.inl (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne')
    (Or.inl (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n))]
  rw [← ENNReal.ofReal_div_of_pos (pow_pos (mul_pos hb hD) n)]
  rw [← div_pow, mul_div_mul_right a (1 + a) hD.ne',
    ENNReal.ofReal_pow (div_pos ha hb).le]

private local instance finiteAscrMeasurable : MeasurableSpace M := borel M
private local instance finiteAscrBorel : BorelSpace M := ⟨rfl⟩

section Distance

variable [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem finiteAscr_edist_ne_top (g : SmoothRiemannianMetric I M) (p x : M) :
    riemannianEDistOf g p x ≠ ⊤ := by
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  exact riemannianEDist_ne_top (I := I) p x

end Distance

variable [ConnectedSpace M] [NoncompactSpace M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem finiteAscr_exists_far_point
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) (r : ℝ) : ∃ x : M, r < (riemannianEDistOf g p x).toReal := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (hcomplete.closedEBall_isCompact p r).ne_univ
  refine ⟨x, lt_of_not_ge ?_⟩
  intro hle
  apply hx
  change riemannianEDistOf g p x ≤ ENNReal.ofReal r
  rw [← ENNReal.ofReal_toReal (finiteAscr_edist_ne_top g p x)]
  exact ENNReal.ofReal_le_ofReal hle

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_pos_of_asymptoticScalarCurvatureRatio_ne_top
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hoperator : ∀ x : M, metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (kappa : ℝ) (hkappa : 0 < kappa)
    (hnoncollapse : ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) g x r,
        r ^ 4 * normSq0S (I := I) g y 4 (metricRm04At (I := I) g y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g x r))
    (p : M) (hfinite : asymptoticScalarCurvatureRatio g p ≠ ⊤) :
    0 < DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p := by
  let A := (asymptoticScalarCurvatureRatio g p).toReal
  let C := (Module.finrank ℝ E : ℝ) ^ 2
  let alpha := min (1 / 2 : ℝ) (1 / (2 * Real.sqrt (C * (A + 1))))
  let L : ℝ≥0∞ :=
    (ENNReal.ofReal kappa / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E)) *
      ENNReal.ofReal (alpha / (1 + alpha)) ^ Module.finrank ℝ E
  have hn : 0 < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hC : 0 < C := sq_pos_of_pos hn
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  obtain ⟨ha, hhalf, hscale⟩ := finiteAscr_alpha_bounds hC
    (by linarith : 0 < A + 1)
  change 0 < alpha at ha
  change alpha ≤ 1 / 2 at hhalf
  change 4 * alpha ^ 2 * C * (A + 1) ≤ 1 at hscale
  have hb : 0 < 1 + alpha := by positivity
  have hL : 0 < L := ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.div_pos_iff.mpr ⟨(ENNReal.ofReal_pos.mpr hkappa).ne',
      DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _⟩,
      ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (div_pos ha hb)) _⟩
  have hRic : RicciBoundedBelow (I := I) g 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative g x (hoperator x) v
  obtain ⟨rho, hrho, htail⟩ := exists_scalar_distance_tail_bound_of_ascr_ne_top g p hfinite
  have hbound : L ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p := by
    refine le_iInf fun r => le_iInf fun hr => ?_
    obtain ⟨x, hx⟩ := finiteAscr_exists_far_point g hcomplete p (2 * rho + r + 1)
    let D := (riemannianEDistOf g p x).toReal
    change 2 * rho + r + 1 < D at hx
    have hD : 0 < D := by linarith
    have hrhoD : 2 * rho ≤ D := by linarith
    have hrD : r ≤ D := by linarith
    have hrad : 0 < alpha * D := mul_pos ha hD
    have houter : 0 < (1 + alpha) * D := mul_pos hb hD
    have hrout : r ≤ (1 + alpha) * D := by nlinarith
    have hcurvature : ∀ y ∈ riemannianBallOf g x (alpha * D),
        (alpha * D) ^ 4 * normSq0S (I := I) g y 4 (metricRm04At (I := I) g y) ≤ 1 := by
      intro y hy
      let d := (riemannianEDistOf g p y).toReal
      have hd : 0 ≤ d := ENNReal.toReal_nonneg
      have hxy := (DifferentialGeometry.Geometry.Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt g x y (alpha * D)).mp hy
      have htriangle := DifferentialGeometry.Geometry.Comparison.Volume.toReal_riemannianEDistOf_triangle g p y x
      rw [DifferentialGeometry.Geometry.Comparison.Volume.toReal_riemannianEDistOf_comm g y x] at htriangle
      change D ≤ d + (riemannianEDistOf g x y).toReal at htriangle
      have hhalfD : alpha * D ≤ D / 2 := by nlinarith
      have hdlarge : D / 2 ≤ d := by linarith
      have htailY := htail y (by change rho ≤ d; linarith)
      change metricScalarAt (I := I) g y * d ^ 2 ≤ A + 1 at htailY
      have hscalar : 0 ≤ metricScalarAt (I := I) g y :=
        metricScalarAt_nonnegative_of_curvatureOperator_nonnegative g y (hoperator y)
      have hnorm := sqrt_metricRm_normSq_le_finrank_sq_mul_scalar g y (hoperator y)
      change Real.sqrt (normSq0S (I := I) g y 4 (metricRm04At (I := I) g y)) ≤
        C * metricScalarAt (I := I) g y at hnorm
      have hDsq : D ^ 2 ≤ 4 * d ^ 2 := by
        calc
          D ^ 2 ≤ (2 * d) ^ 2 :=
            (sq_le_sq₀ hD.le (by positivity)).mpr (by linarith)
          _ = 4 * d ^ 2 := by ring
      have hroot : (alpha * D) ^ 2 *
          Real.sqrt (normSq0S (I := I) g y 4 (metricRm04At (I := I) g y)) ≤ 1 := by
        calc
          _ ≤ (alpha * D) ^ 2 * (C * metricScalarAt (I := I) g y) :=
            mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
          _ = (alpha ^ 2 * C * metricScalarAt (I := I) g y) * D ^ 2 := by ring
          _ ≤ (alpha ^ 2 * C * metricScalarAt (I := I) g y) * (4 * d ^ 2) :=
            mul_le_mul_of_nonneg_left hDsq (by positivity)
          _ = (4 * alpha ^ 2 * C) * (metricScalarAt (I := I) g y * d ^ 2) := by ring
          _ ≤ (4 * alpha ^ 2 * C) * (A + 1) :=
            mul_le_mul_of_nonneg_left htailY (by positivity)
          _ ≤ 1 := hscale
      have hnormnonneg := normSq0S_nonneg (I := I) g y 4 (metricRm04At (I := I) g y)
      have hrootsq := (sq_le_sq₀
        (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mpr hroot
      calc
        _ = ((alpha * D) ^ 2 *
            Real.sqrt (normSq0S (I := I) g y 4 (metricRm04At (I := I) g y))) ^ 2 := by
          rw [mul_pow ((alpha * D) ^ 2)
            (Real.sqrt (normSq0S (I := I) g y 4 (metricRm04At (I := I) g y))) 2,
            Real.sq_sqrt hnormnonneg]
          ring
        _ ≤ 1 := by simpa only [one_pow] using hrootsq
    have hvol := hnoncollapse x (alpha * D) hrad hcurvature
    have hballs : riemannianBallOf g x (alpha * D) ⊆
        riemannianBallOf g p ((1 + alpha) * D) := by
      have h := DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_subset_add_distance g p x (alpha * D)
      change riemannianBallOf g x (alpha * D) ⊆ riemannianBallOf g p (alpha * D + D) at h
      have hradius : alpha * D + D = (1 + alpha) * D := by ring
      rw [hradius] at h
      exact h
    have houtervol := hvol.trans (measure_mono hballs)
    have hnormalized : L ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p ((1 + alpha) * D) := by
      change L ≤ riemannianVolumeMeasure (I := I) (M := M) g
        (riemannianBallOf g p ((1 + alpha) * D)) /
        (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
          ENNReal.ofReal (((1 + alpha) * D) ^ Module.finrank ℝ E))
      calc
        L = (ENNReal.ofReal kappa * ENNReal.ofReal (alpha * D) ^ Module.finrank ℝ E) /
            (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
              ENNReal.ofReal (((1 + alpha) * D) ^ Module.finrank ℝ E)) :=
          (finiteAscr_normalized_lower_identity (Module.finrank ℝ E) kappa alpha D ha hD).symm
        _ ≤ _ := mul_le_mul_left houtervol _
    exact hnormalized.trans
      (DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio_antitoneOn g hcomplete hRic p hr houter hrout)
  exact hL.trans_le hbound

end FiniteAsymptoticScalarCurvatureRatio

end DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem asymptoticVolumeRatio_eq_zero_of_compactSpace [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    asymptoticVolumeRatio g p = 0 := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let n : ℕ := Module.finrank ℝ E
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let omegaN : ℝ := Volume.Model.euclideanUnitBallVolume n
  have hn : n ≠ 0 := NeZero.ne n
  have homega : 0 < omegaN := Volume.Model.euclideanUnitBallVolume_pos n
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hμ : μ Set.univ ≠ ⊤ := IsFiniteMeasure.measure_univ_lt_top.ne
  have hreal : Tendsto (fun k : ℕ => omegaN * (((k : ℝ) + 1) ^ n)) atTop atTop := by
    exact Tendsto.const_mul_atTop homega
      ((tendsto_pow_atTop hn).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hden : Tendsto
      (fun k : ℕ => ENNReal.ofReal (omegaN * (((k : ℝ) + 1) ^ n)))
      atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_nhds_top.mpr hreal
  have hquot : Tendsto
      (fun k : ℕ => μ Set.univ /
        ENNReal.ofReal (omegaN * (((k : ℝ) + 1) ^ n)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.div_top] using
      ENNReal.Tendsto.const_div hden (Or.inr hμ)
  have hle : ∀ k : ℕ,
      asymptoticVolumeRatio g p ≤
        μ Set.univ / ENNReal.ofReal (omegaN * (((k : ℝ) + 1) ^ n)) := by
    intro k
    let R : Set.Ioi (0 : ℝ) := ⟨(k : ℝ) + 1, by
      change (0 : ℝ) < (k : ℝ) + 1
      positivity⟩
    refine (asymptoticVolumeRatio_le_normalizedBallVolume g p R).trans ?_
    change ballVolume g p ((k : ℝ) + 1) /
        ENNReal.ofReal (omegaN * (((k : ℝ) + 1) ^ n)) ≤
      μ Set.univ / ENNReal.ofReal (omegaN * (((k : ℝ) + 1) ^ n))
    apply ENNReal.div_le_div_right
    exact measure_mono (Set.subset_univ _)
  exact le_antisymm
    (ge_of_tendsto hquot (Filter.Eventually.of_forall hle)) bot_le

omit [I.Boundaryless] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem not_compactSpace_of_pos_le_asymptoticVolumeRatio
    (g : SmoothRiemannianMetric I M) (p : M) {v : ℝ≥0∞}
    (hv : 0 < v) (hAVR : v ≤ asymptoticVolumeRatio g p) :
    ¬ CompactSpace M := by
  intro hcompact
  let _ : CompactSpace M := hcompact
  rw [asymptoticVolumeRatio_eq_zero_of_compactSpace (I := I) g p] at hAVR
  exact (not_lt_of_ge hAVR) hv

end DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
end
end
