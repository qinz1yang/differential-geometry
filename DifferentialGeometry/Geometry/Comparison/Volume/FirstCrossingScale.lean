module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order.AtTopBotIxx
public import DifferentialGeometry.Analysis.Calculus.FirstPositiveCrossing
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure
public import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtypeBall
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Comparison.Volume.SmallBall
public import DifferentialGeometry.Geometry.Comparison.Volume.SmallRadius
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace MeasureTheory

theorem measure_lt_ofReal_monotone {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : X → ℝ≥0∞) :
    Monotone (fun r : ℝ => μ {x | D x < ENNReal.ofReal r}) := by
  intro r s hrs
  exact measure_mono (fun x hx => hx.trans_le (ENNReal.ofReal_le_ofReal hrs))

theorem measure_lt_ofReal_continuousWithinAt_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : X → ℝ≥0∞) (r : ℝ) :
    ContinuousWithinAt (fun s : ℝ => μ {x | D x < ENNReal.ofReal s}) (Iio r) r := by
  let A : Iio r → Set X := fun s => {x | D x < ENNReal.ofReal s.val}
  have hmono : Monotone A := by
    intro s t hst x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hst)
  have hunion : (⋃ s, A s) = {x | D x < ENNReal.ofReal r} := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact hs.trans_le (ENNReal.ofReal_le_ofReal s.property.le)
    · intro hx
      have hevent : ∀ᶠ s in 𝓝[<] r, D x < ENNReal.ofReal s :=
        ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
          (Ioi_mem_nhds hx)
      have hleft : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
      obtain ⟨s, hs, hDs⟩ := (hleft.and hevent).exists
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, hDs⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at h
  exact (tendsto_comp_coe_Iio_atTop (a := r)).mp h

theorem normalizedHausdorffMeasure_eball_monotone {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) (p : X) :
    Monotone (fun r : ℝ => normalizedHausdorffMeasure n
      (Metric.eball p (ENNReal.ofReal r))) :=
  measure_lt_ofReal_monotone (normalizedHausdorffMeasure n) (fun x => edist x p)

theorem normalizedHausdorffMeasure_eball_continuousWithinAt_left {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) (p : X) (r : ℝ) :
    ContinuousWithinAt (fun s : ℝ => normalizedHausdorffMeasure n
      (Metric.eball p (ENNReal.ofReal s))) (Iio r) r :=
  measure_lt_ofReal_continuousWithinAt_left
    (normalizedHausdorffMeasure n) (fun x => edist x p) r

end MeasureTheory

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem ballVolume_monotone (g : SmoothRiemannianMetric I M) (p : M) :
    Monotone (DifferentialGeometry.Geometry.Measure.ballVolume g p) :=
  measure_lt_ofReal_monotone (riemannianVolumeMeasure (I := I) (M := M) g)
    (riemannianEDistOf (I := I) g p)

theorem ballVolume_continuousWithinAt_left
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    ContinuousWithinAt (DifferentialGeometry.Geometry.Measure.ballVolume g p) (Iio r) r :=
  measure_lt_ofReal_continuousWithinAt_left
    (riemannianVolumeMeasure (I := I) (M := M) g) (riemannianEDistOf (I := I) g p) r

variable [CompactSpace M]

theorem ballVolume_ne_top (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p r ≠ ⊤ := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact measure_ne_top (riemannianVolumeMeasure (I := I) (M := M) g) _

theorem ballVolume_toReal_monotone (g : SmoothRiemannianMetric I M) (p : M) :
    Monotone (fun r => (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal) := by
  intro r s hrs
  exact ENNReal.toReal_mono (ballVolume_ne_top g p s) (ballVolume_monotone g p hrs)

theorem ballVolume_toReal_continuousWithinAt_left
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    ContinuousWithinAt (fun s => (DifferentialGeometry.Geometry.Measure.ballVolume g p s).toReal) (Iio r) r :=
  (ENNReal.tendsto_toReal (ballVolume_ne_top g p r)).comp
    (ballVolume_continuousWithinAt_left g p r)

theorem ballVolume_toReal_pos
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    0 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal :=
  edist_vol_pos (I := I) g p hr

theorem ballVolume_toReal_le_total
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal ≤
      (riemannianVolumeMeasure (I := I) (M := M) g univ).toReal := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

def firstVolumeScale (g : SmoothRiemannianMetric I M) (p : M) (w : ℝ) : ℝ :=
  Real.firstPositiveCrossing (fun r => (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal) (fun r => w * r ^ 3)

omit [CompactSpace M] in
theorem firstVolumeScale_nonneg (g : SmoothRiemannianMetric I M) (p : M) (w : ℝ) :
    0 ≤ firstVolumeScale g p w :=
  Real.sInf_nonneg fun _ hr => hr.1.le

omit [CompactSpace M] in
theorem firstVolumeScale_le_of_ballVolume_toReal_le (g : SmoothRiemannianMetric I M)
    (p : M) {w s : ℝ} (hs : 0 < s) (hvol : (DifferentialGeometry.Geometry.Measure.ballVolume g p s).toReal ≤ w * s ^ 3) :
    firstVolumeScale g p w ≤ s :=
  csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨hs, hvol⟩

omit [CompactSpace M] in
theorem lt_ballVolume_toReal_of_lt_firstVolumeScale (g : SmoothRiemannianMetric I M)
    (p : M) {w r : ℝ} (hr : 0 < r) (hlt : r < firstVolumeScale g p w) :
    w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  by_contra! hle
  exact (firstVolumeScale_le_of_ballVolume_toReal_le g p hr hle).not_gt hlt

theorem le_ballVolume_toReal_firstVolumeScale_of_pos (g : SmoothRiemannianMetric I M)
    (p : M) {w : ℝ} (hpos : 0 < firstVolumeScale g p w) :
    w * firstVolumeScale g p w ^ 3 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p (firstVolumeScale g p w)).toReal := by
  have hF : ContinuousWithinAt (fun r : ℝ => w * r ^ 3) (Iio (firstVolumeScale g p w))
      (firstVolumeScale g p w) := by
    fun_prop
  apply le_of_tendsto_of_tendsto hF
    (ballVolume_toReal_continuousWithinAt_left g p (firstVolumeScale g p w))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with r hrs hr
  exact (lt_ballVolume_toReal_of_lt_firstVolumeScale g p hr hrs).le

theorem exists_ballVolume_toReal_le_cube (g : SmoothRiemannianMetric I M) (p : M) {w : ℝ}
    (hw : 0 < w) : ∃ s > 0, (DifferentialGeometry.Geometry.Measure.ballVolume g p s).toReal ≤ w * s ^ 3 := by
  set C := (riemannianVolumeMeasure (I := I) (M := M) g univ).toReal
  set R := max 1 (C / w + 1) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hCR : C / w < R := by
    have h := le_max_right 1 (C / w + 1)
    linarith
  have hCw : C < w * R := by
    simpa only [mul_comm] using (div_lt_iff₀ hw).mp hCR
  refine ⟨R, zero_lt_one.trans_le hR1, (ballVolume_toReal_le_total g p R).trans ?_⟩
  exact hCw.le.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by norm_num)) hw.le)

theorem firstVolumeScale_anti_of_le (g : SmoothRiemannianMetric I M) (p : M) {w w' : ℝ}
    (hw : 0 < w) (hww' : w ≤ w') :
    firstVolumeScale g p w' ≤ firstVolumeScale g p w := by
  obtain ⟨s, hs, hvol⟩ := exists_ballVolume_toReal_le_cube g p hw
  refine csInf_le_csInf ⟨0, fun _ hr => hr.1.le⟩ ⟨s, hs, hvol⟩ ?_
  intro r hr
  exact ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hww' (pow_pos hr.1 3).le)⟩

theorem div_cube_ge_of_le_two_mul_firstVolumeScale (g : SmoothRiemannianMetric I M) (p : M)
    {w' ρ : ℝ} (hw' : 0 < w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * firstVolumeScale g p w') :
    w' / 8 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p ρ).toReal / ρ ^ 3 := by
  have hbefore : ∀ r, 0 < r → r < firstVolumeScale g p w' →
      w' * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
    intro r hr hlt
    by_contra! hle
    have hscale : firstVolumeScale g p w' ≤ r := csInf_le ⟨0, fun _ hs => hs.1.le⟩ ⟨hr, hle⟩
    exact hscale.not_gt hlt
  have hρ3 : 0 < ρ ^ 3 := pow_pos hρ 3
  rw [le_div_iff₀ hρ3]
  rcases lt_or_ge ρ (firstVolumeScale g p w') with hlt | hge
  · have h := hbefore ρ hρ hlt
    nlinarith
  · have hu : 0 < firstVolumeScale g p w' := by linarith
    have hF : ContinuousWithinAt (fun r : ℝ => w' * r ^ 3) (Iio (firstVolumeScale g p w'))
        (firstVolumeScale g p w') := by
      fun_prop
    have hatt : w' * firstVolumeScale g p w' ^ 3 ≤
        (DifferentialGeometry.Geometry.Measure.ballVolume g p (firstVolumeScale g p w')).toReal := by
      apply le_of_tendsto_of_tendsto hF
        (ballVolume_toReal_continuousWithinAt_left g p (firstVolumeScale g p w'))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with r hrs hr
      exact (hbefore r hr hrs).le
    have hmono := ballVolume_toReal_monotone g p hge
    have hcube : ρ ^ 3 ≤ 8 * firstVolumeScale g p w' ^ 3 := by
      have h2 : ρ ^ 3 ≤ (2 * firstVolumeScale g p w') ^ 3 :=
        pow_le_pow_left₀ hρ.le hρu 3
      linarith [show (2 * firstVolumeScale g p w') ^ 3 = 8 * firstVolumeScale g p w' ^ 3 by ring]
    nlinarith

theorem volume_lower_at_modified_scale_of_pos (g : SmoothRiemannianMetric I M) (p : M)
    {w' ρ : ℝ} (hw' : 0 < w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * firstVolumeScale g p w') :
    0 < w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p ρ).toReal / ρ ^ 3 := by
  have h8 := Analysis.Calculus.eight_le_twentyFour_mul_integral_sinh_sq
  have hI : 0 < 24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by linarith
  refine ⟨div_pos hw' hI, ?_⟩
  exact (div_le_div_of_nonneg_left hw'.le (by norm_num) h8).trans
    (div_cube_ge_of_le_two_mul_firstVolumeScale g p hw' hρ hρu)

theorem firstVolumeScale_lt_of_ballVolume_le_linear
    (g : SmoothRiemannianMetric I M) (p : M) {a c w' : ℝ} (ha : 0 < a) (hw' : 0 < w')
    (hvol : DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (c * a)) (hc : c < w' * a ^ 2) :
    firstVolumeScale g p w' < a := by
  have hV : (DifferentialGeometry.Geometry.Measure.ballVolume g p a).toReal < w' * a ^ 3 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_ofReal'] at h1
    refine h1.trans_lt (max_lt ?_ (by positivity))
    have : c * a < w' * a ^ 2 * a := mul_lt_mul_of_pos_right hc ha
    linarith [show w' * a ^ 2 * a = w' * a ^ 3 by ring]
  have hev : ∀ᶠ t in 𝓝 a, (DifferentialGeometry.Geometry.Measure.ballVolume g p a).toReal < w' * t ^ 3 :=
    continuousAt_const.eventually_lt (by fun_prop) hV
  obtain ⟨t, hlt, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha)).exists
  have hvt : (DifferentialGeometry.Geometry.Measure.ballVolume g p t).toReal ≤ w' * t ^ 3 :=
    (ballVolume_toReal_monotone g p ht.2.le).trans hlt.le
  have hscale : firstVolumeScale g p w' ≤ t := csInf_le ⟨0, fun _ hs => hs.1.le⟩ ⟨ht.1, hvt⟩
  exact hscale.trans_lt ht.2

theorem euclideanUnitBallVolume_three_eq :
    Volume.Model.euclideanUnitBallVolume 3 = 4 * Real.pi / 3 := by
  rw [← euclidean_volume_unitBall 3 (by norm_num), EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

variable [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem exists_ballVolume_gt_cube_connected [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    refine ⟨g.inner, g.contMDiff.continuous, ?_⟩
    intro x v z
    rfl
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hvolume (r : ℝ) : AsymptoticVolumeRatio.ballVolume g p r = DifferentialGeometry.Geometry.Measure.ballVolume g p r := rfl
  let c := Volume.Model.euclideanUnitBallVolume 3
  have hc : 0 < c := Volume.Model.euclideanUnitBallVolume_pos 3
  have hwc' : w < c := by simpa only [c, euclideanUnitBallVolume_three_eq] using hwc
  let b := (c + w) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hwb : w < b := by dsimp only [b]; linarith
  have hbc : b < c := by dsimp only [b]; linarith
  let ε := 1 - b / c
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hc).mpr hbc)
  have hε1 : ε < 1 := by dsimp only [ε]; linarith [div_pos hb hc]
  obtain ⟨ρ, hρ, hsmall⟩ := exists_ballVolume_euclidean_ratio (I := I) g hEnorm p ε hε hε1
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro r hr hra
  have hrρ : r < ρ := hra.trans_lt (half_lt_self hρ)
  have hlow := (hsmall hr hrρ).1
  rw [hvolume] at hlow
  have hreal := ENNReal.toReal_mono (ballVolume_ne_top g p r) hlow
  rw [volume_unitBall_eq_ofReal_euclideanUnitBallVolume (E := E), hdim] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
    ENNReal.toReal_ofReal (pow_nonneg hr.le 3),
    ENNReal.toReal_ofReal (Volume.Model.euclideanUnitBallVolume_pos 3).le] at hreal
  have hcoeff : (1 - ε) * c = b := by
    dsimp only [ε]
    rw [sub_sub_cancel, div_mul_cancel₀ b hc.ne']
  have hlower : b * r ^ 3 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
    calc
      b * r ^ 3 = (1 - ε) * (r ^ 3 * c) := by rw [← hcoeff]; ring
      _ ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := hreal
  exact (mul_lt_mul_of_pos_right hwb (pow_pos hr 3)).trans_le hlower

theorem exists_ballVolume_gt_cube
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  let U := connectedComponentOpen (I := I) p
  let q : U := connectedComponentPoint (I := I) p
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := I) p
  let : CompactSpace U := connectedComponentOpen_compactSpace (I := I) p
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hU : IsClosed (U : Set M) := isClosed_connectedComponent
  have hvolume (r : ℝ) : DifferentialGeometry.Geometry.Measure.ballVolume (g.restrictOpen U) q r = DifferentialGeometry.Geometry.Measure.ballVolume g p r :=
    Analysis.Integration.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g U hU q r
  obtain ⟨a, ha, hsmall⟩ :=
    exists_ballVolume_gt_cube_connected (g.restrictOpen U) hdim q hw hwc
  refine ⟨a, ha, ?_⟩
  intro r hr hra
  simpa only [hvolume] using hsmall r hr hra

theorem firstVolumeScale_spec
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    0 < firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (firstVolumeScale g p w)).toReal =
        w * firstVolumeScale g p w ^ 3 ∧
      ∀ r, 0 < r → r < firstVolumeScale g p w →
        w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  apply Real.firstPositiveCrossing_cube_spec_of_bounded
    ((ballVolume_toReal_monotone g p).monotoneOn (Ioi 0))
  · intro r hr
    exact ballVolume_toReal_continuousWithinAt_left g p r
  · exact hw
  · exact exists_ballVolume_gt_cube g hdim p hw hwc
  · refine ⟨(riemannianVolumeMeasure (I := I) (M := M) g univ).toReal, ?_⟩
    intro r hr
    exact ballVolume_toReal_le_total g p r

theorem ballVolume_firstVolumeScale
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p (firstVolumeScale g p w) =
      ENNReal.ofReal (w * firstVolumeScale g p w ^ 3) := by
  rw [← (firstVolumeScale_spec g hdim p hw hwc).2.1]
  exact (ENNReal.ofReal_toReal (ballVolume_ne_top g p (firstVolumeScale g p w))).symm

theorem firstVolumeScale_eq_firstPositiveLevel
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    firstVolumeScale g p w =
      Real.firstPositiveLevel (fun r => (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal / r ^ 3) w := by
  apply Real.firstPositiveCrossing_cube_eq_firstPositiveLevel
    ((ballVolume_toReal_monotone g p).monotoneOn (Ioi 0))
  · intro r hr
    exact ballVolume_toReal_continuousWithinAt_left g p r
  · exact exists_ballVolume_gt_cube g hdim p hw hwc
  · obtain ⟨hpos, heq, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
    exact ⟨firstVolumeScale g p w, hpos, heq.le⟩

theorem firstVolumeScale_strictAntiOn
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (p : M) :
    StrictAntiOn (firstVolumeScale g p) (Ioo 0 (4 * Real.pi / 3)) := by
  intro u hu v hv huv
  obtain ⟨hru, heu, hbu⟩ := firstVolumeScale_spec g hdim p hu.1 hu.2
  obtain ⟨hrv, hev, hbv⟩ := firstVolumeScale_spec g hdim p hv.1 hv.2
  by_contra! h
  rcases h.eq_or_lt with h | h
  · rw [← h, heu] at hev
    exact (mul_lt_mul_of_pos_right huv (pow_pos hru 3)).ne hev
  · have hh := hbv (firstVolumeScale g p u) hru h
    rw [heu] at hh
    linarith [mul_lt_mul_of_pos_right huv (pow_pos hru 3)]

theorem firstVolumeScale_lt_iff {g : SmoothRiemannianMetric I M}
    (hdim : Module.finrank ℝ E = 3) {p : M} {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    {c : ℝ} :
    firstVolumeScale g p w < c ↔
      ∃ r, 0 < r ∧ r < c ∧ (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal ≤ w * r ^ 3 := by
  obtain ⟨hpos, heq, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
  constructor
  · intro h
    exact ⟨_, hpos, h, heq.le⟩
  · rintro ⟨r, hr, hrc, hV⟩
    by_contra hcon
    have hcs : c ≤ firstVolumeScale g p w := not_lt.mp hcon
    exact absurd (hbefore r hr (hrc.trans_le hcs)) (not_lt.mpr hV)

theorem lt_firstVolumeScale_iff {g : SmoothRiemannianMetric I M}
    (hdim : Module.finrank ℝ E = 3) {p : M} {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    {c : ℝ} :
    c < firstVolumeScale g p w ↔
      ∀ r, 0 < r → r ≤ c → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  obtain ⟨hpos, heq, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
  constructor
  · intro h r hr hrc
    exact hbefore r hr (hrc.trans_lt h)
  · intro h
    by_contra hcon
    have hsc : firstVolumeScale g p w ≤ c := not_lt.mp hcon
    have h2 := h _ hpos hsc
    rw [heq] at h2
    exact lt_irrefl _ h2

theorem firstVolumeScale_window_iff {g : SmoothRiemannianMetric I M} (hdim : Module.finrank ℝ E = 3)
    {p : M} {w w' : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) (hw' : 0 < w')
    (hw'c : w' < 4 * Real.pi / 3) {ρ : ℝ} :
    (firstVolumeScale g p w / 2 < ρ ∧ ρ < 2 * firstVolumeScale g p w') ↔
      ((∃ r, 0 < r ∧ r < 2 * ρ ∧ (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal ≤ w * r ^ 3) ∧
        ∀ r, 0 < r → r ≤ ρ / 2 → w' * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal) := by
  rw [← firstVolumeScale_lt_iff (g := g) (p := p) (c := 2 * ρ) hdim hw hwc,
    ← lt_firstVolumeScale_iff (g := g) (p := p) (c := ρ / 2) hdim hw' hw'c]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem firstVolumeScale_window_one_iff {g : SmoothRiemannianMetric I M} (hdim : Module.finrank ℝ E = 3)
    {p : M} {w w' : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) (hw' : 0 < w')
    (hw'c : w' < 4 * Real.pi / 3) :
    (firstVolumeScale g p w / 2 < 1 ∧ 1 < 2 * firstVolumeScale g p w') ↔
      ((∃ r, 0 < r ∧ r < 2 ∧ (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal ≤ w * r ^ 3) ∧
        ∀ r, 0 < r → r ≤ 1 / 2 → w' * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal) := by
  have h := firstVolumeScale_window_iff (g := g) (p := p) (ρ := 1) hdim hw hwc hw' hw'c
  rwa [mul_one] at h

theorem firstVolumeScale_mem_window (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (p : M) {w w' : ℝ} (hw' : 0 < w') (hw'w : w' < w)
    (hwc : w < 4 * Real.pi / 3) :
    firstVolumeScale g p w / 2 < firstVolumeScale g p w' ∧
      firstVolumeScale g p w' < 2 * firstVolumeScale g p w' := by
  have hw : 0 < w := hw'.trans hw'w
  have hanti := firstVolumeScale_strictAntiOn g hdim p ⟨hw', hw'w.trans hwc⟩ ⟨hw, hwc⟩ hw'w
  have hpos := (firstVolumeScale_spec g hdim p hw hwc).1
  have hpos' := (firstVolumeScale_spec g hdim p hw' (hw'w.trans hwc)).1
  exact ⟨by linarith, by linarith⟩

end DifferentialGeometry.Geometry.Comparison.Volume

namespace DifferentialGeometry.Geometry.Comparison.Volume

section MovedInstances

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Volume.Model (modelVolume euclideanUnitBallVolume euclideanUnitBallVolume_pos)
open DifferentialGeometry.Geometry.Comparison.Volume (sectionalThree_euclidean_le_model)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem modelVolume_neg_sq_three_le_aux {q R : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) :
    modelVolume (-(q ^ 2)) 3 R ≤ euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (2 * q * R) := by
  exact DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
    (n := 3) (by norm_num) hq hR

private theorem exp_half_lt_two_aux : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

section CurvatureAux

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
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

end CurvatureAux

section HausdorffMove

omit [I.Boundaryless]

variable {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M'']
  [IsManifold I ∞ M''] [T3Space M''] [SigmaCompactSpace M''] [ConnectedSpace M'']

theorem firstVolumeScale_eq_firstPositiveCrossing_normalizedHausdorffMeasure
    (g : SmoothRiemannianMetric I M'') (hdim : Module.finrank ℝ E = 3) (p : M'') (w : ℝ) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M'' := borel M''
    haveI : BorelSpace M'' := ⟨rfl⟩
    firstVolumeScale g p w = Real.firstPositiveCrossing
      (fun r => (normalizedHausdorffMeasure 3 (Metric.ball p r)).toReal) (fun r => w * r ^ 3) := by
  let := inducedMetricSpace g
  let : MeasurableSpace M'' := borel M''
  have : BorelSpace M'' := ⟨rfl⟩
  simp only [normalizedHausdorffMeasure_ball_eq_ballVolume g hdim p]
  rfl

theorem firstVolumeScale_spec_normalizedHausdorffMeasure [I.Boundaryless] [CompactSpace M'']
    (g : SmoothRiemannianMetric I M'') (hdim : Module.finrank ℝ E = 3) (p : M'') {w : ℝ}
    (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M'' := borel M''
    haveI : BorelSpace M'' := ⟨rfl⟩
    0 < firstVolumeScale g p w ∧
      normalizedHausdorffMeasure 3 (Metric.ball p (firstVolumeScale g p w)) =
        ENNReal.ofReal (w * firstVolumeScale g p w ^ 3) ∧
      ∀ r : ℝ, 0 < r → r < firstVolumeScale g p w →
        ENNReal.ofReal (w * r ^ 3) < normalizedHausdorffMeasure 3 (Metric.ball p r) := by
  let := inducedMetricSpace g
  let : MeasurableSpace M'' := borel M''
  have : BorelSpace M'' := ⟨rfl⟩
  obtain ⟨hpos, -, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
  simp only [normalizedHausdorffMeasure_ball_eq_ballVolume g hdim p]
  refine ⟨hpos, ballVolume_firstVolumeScale g hdim p hw hwc, fun r hr hrr => ?_⟩
  rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_pos hw (pow_pos hr 3)).le (ballVolume_ne_top g p r)]
  exact hbefore r hr hrr

end HausdorffMove

section SingleMove

variable {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [CompactSpace M']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M'] in
private theorem riemannianBallOf_eq_ball_of_riemannian_aux (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M') (r : ℝ) :
    riemannianBallOf g p r = Metric.ball p r := by
  refine Set.ext fun y => ?_
  change riemannianEDistOf g p y < ENNReal.ofReal r ↔ _
  rw [hmetric, Metric.mem_ball, dist_comm]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M'] in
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

theorem firstVolumeScale_sub_le_of_sectional_lower_bound
    (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) (p q : M')
    (hsec : ∀ y ∈ riemannianBallOf g p (4 * (1 + 2 * Λ⁻¹) * firstVolumeScale g p w),
      SectionalBoundedBelowAt g y
        (-((4 * (1 + 2 * Λ⁻¹) * firstVolumeScale g p w) ^ 2)⁻¹)) :
    firstVolumeScale g p w - Λ / 2 * dist p q ≤
      firstVolumeScale g q (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
  set S := 1 + 2 * Λ⁻¹ with hSdef
  set l := firstVolumeScale g p w with hldef
  set w' := w / (2 * S ^ 3) with hw'def
  set u := firstVolumeScale g q w' with hudef
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hΛ
  have hS1 : 1 < S := by linarith
  have hS3 : 1 < 2 * S ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hS1.le]
  have hw' : 0 < w' := div_pos hw (by linarith)
  have hw'c : w' < 4 * Real.pi / 3 := (div_lt_self hw hS3).trans hwc
  have hl : 0 < l := (firstVolumeScale_spec g hdim p hw hwc).1
  have hu : 0 < u := (firstVolumeScale_spec g hdim q hw' hw'c).1
  by_contra hfail
  push Not at hfail
  have hd0 := dist_nonneg (x := p) (y := q)
  have hul : u < l := by nlinarith
  have hd : dist p q < 2 * Λ⁻¹ * l := by
    have h1 : Λ / 2 * dist p q < l := by nlinarith
    have h2 : dist p q = (Λ / 2 * dist p q) * (2 * Λ⁻¹) := by field_simp
    rw [h2]
    nlinarith
  have hball := riemannianBallOf_eq_ball_of_riemannian_aux g hmetric
  have hincl1 : riemannianBallOf g p l ⊆ riemannianBallOf g q (S * l) := by
    rw [hball, hball]
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have := dist_triangle y p q
    rw [hSdef]
    linarith
  have hincl2 : riemannianBallOf g q (S * l) ⊆ riemannianBallOf g p (4 * S * l) := by
    rw [hball, hball]
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have := dist_triangle y q p
    rw [dist_comm q p] at this
    nlinarith
  set κ := ((4 * S * l) ^ 2)⁻¹ with hκdef
  have hκ : 0 ≤ κ := inv_nonneg.mpr (sq_nonneg _)
  have hsecq : ∀ y ∈ riemannianBallOf g q (S * l), SectionalBoundedBelowAt g y (-κ) :=
    fun y hy => hsec y (hincl2 hy)
  have : ConnectedSpace M' := connectedSpace_of_aligned_metric_aux g hmetric p
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have huSl : u ≤ S * l := hul.le.trans (le_mul_of_one_le_left hl.le hS1.le)
  have hBG := DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_cross_endpoint_of_sectional_three g hg hdim q hκ hu huSl hsecq
  have hmono : DifferentialGeometry.Geometry.Measure.ballVolume g p l ≤ DifferentialGeometry.Geometry.Measure.ballVolume g q (S * l) := measure_mono hincl1
  rw [hldef, ballVolume_firstVolumeScale g hdim p hw hwc, ← hldef] at hmono
  rw [hudef, ballVolume_firstVolumeScale g hdim q hw' hw'c, ← hudef] at hBG
  have hVu : euclideanUnitBallVolume 3 * u ^ 3 ≤ modelVolume (-κ) 3 u :=
    sectionalThree_euclidean_le_model hκ hu.le
  have hVSl : modelVolume (-κ) 3 (S * l) ≤
      euclideanUnitBallVolume 3 * (S * l) ^ 3 * Real.exp (1 / 2) := by
    have hq : 0 ≤ (4 * S * l)⁻¹ := inv_nonneg.mpr (by positivity)
    have h := modelVolume_neg_sq_three_le_aux hq (by positivity : 0 ≤ S * l)
    have hκq : κ = (4 * S * l)⁻¹ ^ 2 := by rw [hκdef, inv_pow]
    have hexp : 2 * (4 * S * l)⁻¹ * (S * l) = 1 / 2 := by
      field_simp
      ring
    rwa [hκq, ← hexp]
  have hc := euclideanUnitBallVolume_pos 3
  have hVSl0 : 0 ≤ modelVolume (-κ) 3 (S * l) :=
    (mul_nonneg hc.le (by positivity)).trans
      (sectionalThree_euclidean_le_model hκ (by positivity : 0 ≤ S * l))
  have hcomb := (mul_le_mul_left hmono (ENNReal.ofReal (modelVolume (-κ) 3 u))).trans hBG
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hVSl0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hVSl0 (by positivity))] at hcomb
  have hw2 : w = 2 * S ^ 3 * w' := by
    rw [hw'def]
    field_simp
  have hE := exp_half_lt_two_aux
  have hP : 0 < euclideanUnitBallVolume 3 * S ^ 3 * l ^ 3 * u ^ 3 * w' := by positivity
  have key : 2 * (euclideanUnitBallVolume 3 * S ^ 3 * l ^ 3 * u ^ 3 * w') ≤
      Real.exp (1 / 2) * (euclideanUnitBallVolume 3 * S ^ 3 * l ^ 3 * u ^ 3 * w') := by
    calc 2 * (euclideanUnitBallVolume 3 * S ^ 3 * l ^ 3 * u ^ 3 * w')
        = (w * l ^ 3) * (euclideanUnitBallVolume 3 * u ^ 3) := by rw [hw2]; ring
      _ ≤ (w * l ^ 3) * modelVolume (-κ) 3 u :=
          mul_le_mul_of_nonneg_left hVu (by positivity)
      _ ≤ modelVolume (-κ) 3 (S * l) * (w' * u ^ 3) := hcomb
      _ ≤ (euclideanUnitBallVolume 3 * (S * l) ^ 3 * Real.exp (1 / 2)) * (w' * u ^ 3) :=
          mul_le_mul_of_nonneg_right hVSl (by positivity)
      _ = Real.exp (1 / 2) * (euclideanUnitBallVolume 3 * S ^ 3 * l ^ 3 * u ^ 3 * w') := by
          ring
  have := le_of_mul_le_mul_right key hP
  linarith

end SingleMove

section SequenceMove

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem eventually_modifiedScale_envelope (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
      curvatureRadius (g i) p)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∀ᶠ i in atTop, ∀ p q : X i,
      firstVolumeScale (g i) p w - Λ / 2 * dist p q ≤
        firstVolumeScale (g i) q (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
  filter_upwards [hα.eventually (eventually_ge_atTop (4 * (1 + 2 * Λ⁻¹))),
    hα.eventually (eventually_ge_atTop w⁻¹)] with i h1 h2 p q
  have hαpos : 0 < α i := (inv_pos.mpr hw).trans_le h2
  have hαinv : (α i)⁻¹ ≤ w := by
    rw [inv_le_comm₀ hαpos hw]
    exact h2
  have hl := (firstVolumeScale_spec (g i) hdim p hw hwc).1
  have hanti : firstVolumeScale (g i) p w ≤ firstVolumeScale (g i) p (α i)⁻¹ :=
    (firstVolumeScale_strictAntiOn (g i) hdim p).antitoneOn
      ⟨inv_pos.mpr hαpos, hαinv.trans_lt hwc⟩ ⟨hw, hwc⟩ hαinv
  have hA : 0 < 4 * (1 + 2 * Λ⁻¹) := by have := inv_pos.mpr hΛ; positivity
  have hle : 4 * (1 + 2 * Λ⁻¹) * firstVolumeScale (g i) p w ≤
      α i * firstVolumeScale (g i) p (α i)⁻¹ :=
    mul_le_mul h1 hanti hl.le hαpos.le
  exact firstVolumeScale_sub_le_of_sectional_lower_bound
    hdim (g i) (hmetric i) hΛ hw hwc p q
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius_aux (g i) (mul_pos hA hl)
      ((ENNReal.ofReal_le_ofReal hle).trans (hstand i p)))

end SequenceMove

end MovedInstances

end DifferentialGeometry.Geometry.Comparison.Volume

section

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem ofReal_two_mul_firstVolumeScale_lt_of_collapsed (g : SmoothRiemannianMetric I M)
    (p : M) {n δ : ℝ} (hn : 1 ≤ n) (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hcol : Curvature.CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale g δ p) :
    ENNReal.ofReal (2 * n * firstVolumeScale g p n⁻¹) < Curvature.CurvatureRadius.curvatureRadius g p := by
  by_cases htop : Curvature.CurvatureRadius.curvatureRadius g p = ⊤
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  set R := (Curvature.CurvatureRadius.curvatureRadius g p).toReal with hRdef
  have hRpos : 0 < R := ENNReal.toReal_pos (Curvature.CurvatureRadius.curvatureRadius_pos g p).ne' htop
  have hReq : Curvature.CurvatureRadius.curvatureRadius g p = ENNReal.ofReal R := (ENNReal.ofReal_toReal htop).symm
  have hvolR := hcol R hRpos hReq
  set s := 2 * R / (5 * n) with hsdef
  have hs : 0 < s := by positivity
  have hsR : s ≤ R := by
    rw [hsdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hn4 : 0 < n ^ 4 := by positivity
  have hkey : δ * R ^ 3 ≤ n⁻¹ * s ^ 3 := by
    have hs3 : n⁻¹ * s ^ 3 = 8 / 125 * R ^ 3 * (n ^ 4)⁻¹ := by
      rw [hsdef]
      field_simp
      ring
    have hδ' : δ * n ^ 4 ≤ 1 / 16 := by linarith
    rw [hs3]
    calc δ * R ^ 3 = (δ * n ^ 4) * R ^ 3 * (n ^ 4)⁻¹ := by field_simp
      _ ≤ 1 / 16 * R ^ 3 * (n ^ 4)⁻¹ := by gcongr
      _ ≤ 8 / 125 * R ^ 3 * (n ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (by positivity)
  have hvol_s : (DifferentialGeometry.Geometry.Measure.ballVolume g p s).toReal ≤ n⁻¹ * s ^ 3 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((ballVolume_monotone g p hsR).trans hvolR)
    rw [ENNReal.toReal_ofReal'] at h1
    exact h1.trans (max_le hkey (by positivity))
  have hle : firstVolumeScale g p n⁻¹ ≤ s := csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨hs, hvol_s⟩
  rw [hReq]
  apply (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr
  have h2s : 2 * n * s = 4 / 5 * R := by
    rw [hsdef]
    field_simp
    ring
  nlinarith

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
