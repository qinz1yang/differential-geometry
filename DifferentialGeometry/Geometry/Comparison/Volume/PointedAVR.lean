module

public import DifferentialGeometry.Geometry.Comparison.Volume.PointedLimitAVR
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedRicci
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem capturedPointedLimit_noncompact_ricciNonnegative_avrLower
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : ℕ → ℕ}
    {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : CanonicalPointedRiemannianCGConverges (I := I) X L subseq Phi)
    (capture : CapturesSourceBalls (I := I) X L subseq Phi)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (_hsourceNoncompact : ∀ i : ℕ,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      NoncompactSpace (X.obj i).M)
    (_hlimitComplete : MetricComplete (I := I) L)
    (_hlimitConnected :
      letI : TopologicalSpace L.M := L.topology
      ConnectedSpace L.M)
    (_hDim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ i : ℕ,
      let Y := X.obj i
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      RicciBoundedBelow (I := I) Y.metric 0)
    {v : ℝ} (hv : 0 < v)
    (hAVR : ∀ i : ℕ, ENNReal.ofReal v ≤
      pointedAsymptoticVolumeRatio (I := I) (X.obj i)) :
    (letI : TopologicalSpace L.M := L.topology;
      NoncompactSpace L.M) ∧
      (letI : TopologicalSpace L.M := L.topology
       letI : ChartedSpace H L.M := L.charted
       letI : IsManifold I ∞ L.M := L.smooth
       letI : T2Space L.M := L.t2
       letI : SigmaCompactSpace L.M := L.sigmaCompact
       RicciBoundedBelow (I := I) L.metric 0) ∧
      ENNReal.ofReal v ≤ pointedAsymptoticVolumeRatio (I := I) L := by
  have hvolume :=
    pointedAsymptoticVolumeRatio_lower_and_noncompact_of_source_AVR_real
      (I := I) C capture hcomplete hconnected hv hAVR
  have hcurvature :=
    ricciNonnegative_of_canonicalPointedLimit (I := I) C hRic
  exact ⟨hvolume.1, hcurvature, hvolume.2⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter MeasureTheory Set TopologicalSpace
open _root_.Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped ContDiff ENNReal _root_.Manifold _root_.Topology

universe u uE uH

section LocalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance pointedAvrLocalMMeasurable : MeasurableSpace M := borel M
private local instance pointedAvrLocalMBorel : BorelSpace M := ⟨rfl⟩
private local instance pointedAvrLocalNMeasurable : MeasurableSpace N := borel N
private local instance pointedAvrLocalNBorel : BorelSpace N := ⟨rfl⟩

omit [CompleteSpace E] in
private theorem pointedAvr_image_volume_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {A : Set M} (hA : MeasurableSet A) (hsource : A ⊆ F.source)
    {Q : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ x ∈ A, ∀ v : TangentSpace I x,
      h.inner (F x) (mfderiv I I (F : M → N) x v)
        (mfderiv I I (F : M → N) x v) ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := N) h ((F : M → N) '' A) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g A := by
  exact DifferentialGeometry.Geometry.Metric.volume_image_le_of_quadratic_bound g h F hA hsource hQ hmetric

end LocalVolume

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

local instance pointedAvrTopology : TopologicalSpace L.M := L.topology
local instance pointedAvrCharted : ChartedSpace H L.M := L.charted
local instance pointedAvrSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedAvrT2 : T2Space L.M := L.t2
local instance pointedAvrSigmaCompact : SigmaCompactSpace L.M := L.sigmaCompact
private local instance pointedAvrTangentT2 : T2Space (TangentBundle I L.M) := L.t2TangentBundle
private local instance pointedAvrMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedAvrBorel : BorelSpace L.M := ⟨rfl⟩

theorem exists_pointed_buffered_ball_volume_le
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L)
    {s r epsilon delta : ℝ} (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hbuffer : (1 + epsilon) * s < r) (hdelta : 0 < delta) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      (let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
       let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
       let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
       let _ : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
       let _ : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
       riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M) (X.obj (subseq k)).metric
           (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint s) ≤
         ENNReal.ofReal (Real.sqrt ((1 + delta) ^ Module.finrank ℝ E)) *
           riemannianVolumeMeasure (I := I) (M := L.M) L.metric
             (riemannianBallOf L.metric L.basepoint r)) := by
  obtain ⟨hKcompact, kcap, hkcap⟩ :=
    DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.exists_pointed_inverse_distance_control
      C hreference hcomplete s hs.le epsilon hepsilon
  let K := riemannianClosedBallOf L.metric L.basepoint ((1 + epsilon) * s)
  obtain ⟨kmetric, hkmetric⟩ :=
    DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.exists_pointed_full_ambient_quadratic_control
      C hreference K hKcompact delta hdelta
  refine ⟨max kcap kmetric, ?_⟩
  intro k hk
  let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  let _ : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  let _ : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
  let _ : MeasurableSpace (X.obj (subseq k)).M := borel (X.obj (subseq k)).M
  let _ : BorelSpace (X.obj (subseq k)).M := ⟨rfl⟩
  let F := Phi.partialDiffeomorph k
  let B := riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint s
  let A : Set L.M := F.source ∩ (F : L.M → (X.obj (subseq k)).M) ⁻¹' B
  have hcap := (hkcap k ((Nat.le_max_left _ _).trans hk)).1
  have hmetric := (hkmetric k ((Nat.le_max_right _ _).trans hk)).2
  have hBopen : IsOpen B :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (I := I) (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint) continuous_const
  have hA : MeasurableSet A :=
    (F.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage F.open_source hBopen).measurableSet
  have hAsource : A ⊆ F.source := inter_subset_left
  have hAK : A ⊆ K := by
    intro x hx
    have hopen : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint (F x) < ENNReal.ofReal s := hx.2
    have hclosed : F x ∈ riemannianClosedBallOf (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint s := by
      change riemannianEDistOf (I := I) (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint (F x) ≤ ENNReal.ofReal s
      exact hopen.le
    have hc := (hcap (F x) hclosed).2
    have hi : F.symm (F x) = x := F.left_inv' hx.1
    rwa [hi] at hc
  have hr : 0 < r := (mul_pos (by linarith : 0 < 1 + epsilon) hs).trans hbuffer
  have hAr : A ⊆ riemannianBallOf L.metric L.basepoint r := by
    intro x hx
    exact (hAK hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hbuffer)
  have himage : (F : L.M → (X.obj (subseq k)).M) '' A = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      have hopen : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint y < ENNReal.ofReal s := hy
      have hclosed : y ∈ riemannianClosedBallOf (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint s := by
        change riemannianEDistOf (I := I) (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint y ≤ ENNReal.ofReal s
        exact hopen.le
      have hyt : y ∈ F.target := (hcap y hclosed).1
      have hright : F (F.symm y) = y := F.right_inv' hyt
      refine ⟨F.symm y, ⟨F.toPartialEquiv.map_target hyt, ?_⟩, hright⟩
      change F (F.symm y) ∈ B
      rw [hright]
      exact hy
  have hquad : ∀ x ∈ A, ∀ v : TangentSpace I x,
      (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
        (1 + delta) * L.metric.inner x v v := by
    intro x hx v
    have herr := (abs_le.mp (hmetric x (hAK hx) v)).2
    change (X.obj (subseq k)).metric.inner (F x)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) -
      L.metric.inner x v v ≤ delta * L.metric.inner x v v at herr
    linarith
  have hv := pointedAvr_image_volume_le L.metric (X.obj (subseq k)).metric F
    hA hAsource (by linarith : 0 < 1 + delta) hquad
  rw [himage] at hv
  exact hv.trans (mul_le_mul_right (measure_mono hAr) _)

theorem asymptoticVolumeRatio_lower_of_pointed_metric_convergence
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (v : ℝ≥0∞)
    (hsource : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
      let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      let _ : T2Space (X.obj i).M := (X.obj i).t2
      let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
      v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (X.obj i).metric (X.obj i).basepoint) :
    v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric L.basepoint := by
  let n := Module.finrank ℝ E
  let omega := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n
  have hden0 (r : ℝ) (hr : 0 < r) : omega * ENNReal.ofReal (r ^ n) ≠ 0 :=
    mul_ne_zero (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  have hdentop (r : ℝ) : omega * ENNReal.ofReal (r ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n) ENNReal.ofReal_ne_top
  change v ≤ ⨅ (r : ℝ) (_ : 0 < r), DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio L.metric L.basepoint r
  refine le_iInf fun r => le_iInf fun hr => ?_
  change v ≤ riemannianVolumeMeasure (I := I) (M := L.M) L.metric
    (riemannianBallOf L.metric L.basepoint r) / (omega * ENNReal.ofReal (r ^ n))
  apply (ENNReal.le_div_iff_mul_le (Or.inl (hden0 r hr)) (Or.inl (hdentop r))).2
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Tendsto (fun j => 1 + epsilon j) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hepsilon
  have hs : Tendsto s atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hpow : Tendsto (fun j => ENNReal.ofReal ((s j) ^ n)) atTop
      (𝓝 (ENNReal.ofReal (r ^ n))) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hs.pow n)
  have hden := ENNReal.Tendsto.const_mul (a := omega) hpow
    (Or.inr (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n))
  have hleft := ENNReal.Tendsto.const_mul (a := v) hden (Or.inl (hden0 r hr))
  have hsqrt : Tendsto (fun j => Real.sqrt ((1 + epsilon j) ^ n)) atTop
      (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hone.pow n)
  have hcoef : Tendsto (fun j => ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [_root_.ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hright : Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) *
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric
          (riemannianBallOf L.metric L.basepoint r))
      atTop (𝓝 (riemannianVolumeMeasure (I := I) (M := L.M) L.metric
        (riemannianBallOf L.metric L.basepoint r))) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  apply le_of_tendsto_of_tendsto' hleft hright
  intro j
  have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have h1 : 0 < 1 + epsilon j := by linarith
  have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
  have hbuffer : (1 + epsilon j) * s j < r := by
    calc
      (1 + epsilon j) * s j = r / (1 + epsilon j) := by
        dsimp only [s]
        field_simp [ne_of_gt h1]
      _ < r := (div_lt_iff₀ h1).2 (by nlinarith)
  obtain ⟨k0, hk0⟩ := exists_pointed_buffered_ball_volume_le C hreference hcomplete
    hsj he hbuffer he
  let _ : TopologicalSpace (X.obj (subseq k0)).M := (X.obj (subseq k0)).topology
  let _ : ChartedSpace H (X.obj (subseq k0)).M := (X.obj (subseq k0)).charted
  let _ : IsManifold I ∞ (X.obj (subseq k0)).M := (X.obj (subseq k0)).smooth
  let _ : T2Space (X.obj (subseq k0)).M := (X.obj (subseq k0)).t2
  let _ : SigmaCompactSpace (X.obj (subseq k0)).M := (X.obj (subseq k0)).sigmaCompact
  have hratio : v ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio (X.obj (subseq k0)).metric
      (X.obj (subseq k0)).basepoint (s j) :=
    (hsource (subseq k0)).trans
      (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_ratio (X.obj (subseq k0)).metric
        (X.obj (subseq k0)).basepoint hsj)
  have hraw : v * (omega * ENNReal.ofReal ((s j) ^ n)) ≤
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k0)).M) (X.obj (subseq k0)).metric
        (riemannianBallOf (X.obj (subseq k0)).metric (X.obj (subseq k0)).basepoint (s j)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (hden0 (s j) hsj))
      (Or.inl (hdentop (s j)))).1 hratio
  exact hraw.trans (hk0 k0 le_rfl)

end Pointed

end DifferentialGeometry.Geometry.Comparison.Volume

end
