module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTransferLocal
public import DifferentialGeometry.Geometry.Measure.VolumeComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem abs_pullback_inner_sub_inner_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (p : (B.model i).Carrier)
    (hp : p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
      (2 * (B.accuracy t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    |(scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).inner
        (B.map i t ht p) (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v) - (B.model i).metric.inner p v v| ≤
      B.accuracy t * (B.model i).metric.inner p v v := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (B.model i).metric p
  have herr := B.buffer_error i t ht 0 (Nat.zero_le _) p hp
  set E : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 (𝓡 3) p :=
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
          ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (B.map i t ht) p -
            (B.model i).metric.inner p)).uncurryLeft with hE
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.model i).metric p 2 E) < _ at herr
  have hbound := abs_apply_le_sqrt_normSq0S (B.model i).metric p 2 basis hON E (fun _ => v)
  have heval : E (fun _ => v) =
      (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).inner
        (B.map i t ht p) (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v) - (B.model i).metric.inner p v v := rfl
  have hprod : (∏ _a : Fin 2, Real.sqrt ((B.model i).metric.inner p v v)) =
      (B.model i).metric.inner p v v := by
    rw [Fin.prod_univ_two, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)]
  rw [heval, hprod] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right herr.le (metric_inner_self_nonneg _ _ _))

theorem inner_le_pullback_inner {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (p : (B.model i).Carrier)
    (hp : p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
      (2 * (B.accuracy t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    (1 - B.accuracy t) * (B.model i).metric.inner p v v ≤
      (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).inner
        (B.map i t ht p) (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v) := by
  have h := (abs_le.mp (abs_pullback_inner_sub_inner_le B i t ht p hp v)).1
  linarith

theorem pullback_inner_le_inner {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (p : (B.model i).Carrier)
    (hp : p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
      (2 * (B.accuracy t)⁻¹))
    (v : TangentSpace (𝓡 3) p) :
    (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).inner
        (B.map i t ht p) (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v)
        (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) p v) ≤
      (1 + B.accuracy t) * (B.model i).metric.inner p v v := by
  have h := (abs_le.mp (abs_pullback_inner_sub_inner_le B i t ht p hp v)).2
  linarith

theorem closedBall_subset_riemannianBallOf_of_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (y : (B.model i).Carrier)
    (hy : y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    {R : ℝ} (hRn : R ≤ (B.accuracy t)⁻¹) :
    riemannianClosedBallOf (B.model i).metric y R ⊆
      riemannianBallOf (B.model i).metric (B.model i).basepoint (2 * (B.accuracy t)⁻¹) := by
  intro x hx
  have hnpos : 0 < (B.accuracy t)⁻¹ := inv_pos.mpr (B.accuracy_pos t ht)
  have h1 : riemannianEDistOf (B.model i).metric (B.model i).basepoint y <
      ENNReal.ofReal (B.accuracy t)⁻¹ := hy
  have h2 : riemannianEDistOf (B.model i).metric y x ≤ ENNReal.ofReal R := hx
  have h3 := (riemannianEDistOf_triangle (B.model i).metric (B.model i).basepoint y x).trans_lt
    (ENNReal.add_lt_add_of_lt_of_le (h2.trans_lt ENNReal.ofReal_lt_top).ne h1 (h2.trans (ENNReal.ofReal_le_ofReal hRn)))
  rw [← ENNReal.ofReal_add hnpos.le hnpos.le] at h3
  have : (B.accuracy t)⁻¹ + (B.accuracy t)⁻¹ = 2 * (B.accuracy t)⁻¹ := by ring
  rwa [this] at h3

theorem riemannianBallOf_subset_image_closedBall {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (y : (B.model i).Carrier)
    (hy : y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    {R : ℝ} (hR : 0 < R) (hRn : R ≤ (B.accuracy t)⁻¹) (hδ : B.accuracy t < 1) :
    riemannianBallOf
        (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
        (B.map i t ht y) (R * Real.sqrt (1 - B.accuracy t)) ⊆
      B.map i t ht '' riemannianClosedBallOf (B.model i).metric y R := by
  have hsub := closedBall_subset_riemannianBallOf_of_le B i t ht y hy hRn
  have hpos : 0 < 1 - B.accuracy t := sub_pos.mpr hδ
  have hsq : 0 < Real.sqrt (1 - B.accuracy t) := Real.sqrt_pos.mpr hpos
  have hnpos : 0 < (B.accuracy t)⁻¹ := inv_pos.mpr (B.accuracy_pos t ht)
  have hy2 : y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
      (2 * (B.accuracy t)⁻¹) := by
    refine riemannianBallOf_mono _ _ ?_ hy
    linarith
  have hcap := riemannianBallOf_subset_image_closedBall_of_inner_le B i t ht
    (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)) y
    (B.buffer_domain i t ht hy2) hR (inv_pos.mpr hsq : 0 < (Real.sqrt (1 - B.accuracy t))⁻¹)
    (fun x hx => B.buffer_domain i t ht (hsub hx))
    (fun x hx v => by
      have hlow := inner_le_pullback_inner B i t ht x (hsub hx) v
      have hnn := metric_inner_self_nonneg (B.model i).metric x v
      have hL : ((Real.sqrt (1 - B.accuracy t))⁻¹) ^ 2 = (1 - B.accuracy t)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hpos.le]
      rw [hL]
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      linarith)
  have hRL : R / (Real.sqrt (1 - B.accuracy t))⁻¹ = R * Real.sqrt (1 - B.accuracy t) := by
    rw [div_inv_eq_mul]
  rwa [hRL] at hcap

theorem riemannianVolumeMeasure_image_le_of_inner_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (y : (B.model i).Carrier)
    (hy : y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    {R : ℝ} (hRn : R ≤ (B.accuracy t)⁻¹) (hδ : B.accuracy t ≤ 1 / 4) :
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (postStage F.observation t).Carrier
        (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
        (B.map i t ht '' riemannianClosedBallOf (B.model i).metric y R) ≤
      ENNReal.ofReal 2 *
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (B.model i).Carrier
          (B.model i).metric (riemannianClosedBallOf (B.model i).metric y R) := by
  classical
  let : MeasurableSpace (B.model i).Carrier := borel _
  have : BorelSpace (B.model i).Carrier := ⟨rfl⟩
  let : MeasurableSpace (postStage F.observation t).Carrier := borel _
  have : BorelSpace (postStage F.observation t).Carrier := ⟨rfl⟩
  let : MeasurableSpace (B.domain i t) := borel _
  have : BorelSpace (B.domain i t) := ⟨rfl⟩
  let : SigmaCompactSpace (B.domain i t) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (B.domain i t).isOpen)
  obtain ⟨hf, hinj⟩ := isLocalDiffeomorph_and_injective B i t ht
  have hsub := closedBall_subset_riemannianBallOf_of_le B i t ht y hy hRn
  have hAU : riemannianClosedBallOf (B.model i).metric y R ⊆ (B.domain i t : Set _) :=
    fun x hx => B.buffer_domain i t ht (hsub hx)
  have hAclosed : IsClosed (riemannianClosedBallOf (B.model i).metric y R) :=
    isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (B.model i).metric y) continuous_const
  have hSclosed : IsClosed ((Subtype.val : B.domain i t → _) ⁻¹'
      riemannianClosedBallOf (B.model i).metric y R) :=
    hAclosed.preimage continuous_subtype_val
  let f : B.domain i t → (postStage F.observation t).Carrier := fun x => B.map i t ht x
  set gb := scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)
    with hgb
  let gdom := (B.model i).metric.restrictOpen (B.domain i t)
  have hmf : ∀ (x : B.domain i t) (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) f x v =
        mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x.val v := by
    intro x v
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (B.map i t ht) x.val :=
      ((B.smooth i t ht).mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt
        ((B.domain i t).isOpen.mem_nhds x.2)
    have hcomp : mfderiv (𝓡 3) (𝓡 3) f x =
        (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x.val).comp
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : B.domain i t → _) x) :=
      mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := 𝓡 3) (B.domain i t) x).mdifferentiableAt
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hcomp : ∀ x ∈ (Subtype.val ⁻¹' riemannianClosedBallOf (B.model i).metric y R :
      Set (B.domain i t)), ∀ v : TangentSpace (𝓡 3) x,
      gb.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        (5 / 4 : ℝ) * gdom.inner x v v := by
    intro x hx v
    rw [hmf]
    change gb.inner (B.map i t ht x.val)
      (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x.val v)
      (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x.val v) ≤
        (5 / 4 : ℝ) * (B.model i).metric.inner x.val v v
    have hup := pullback_inner_le_inner B i t ht x.val (hsub hx) v
    have hnn := metric_inner_self_nonneg (B.model i).metric x.val v
    have hδ' : (1 + B.accuracy t) ≤ 5 / 4 := by linarith
    calc _ ≤ (1 + B.accuracy t) * (B.model i).metric.inner x.val v v := hup
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ' hnn
  have hle := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_le_of_metric_upper
    (g := gdom) (h := gb) (f := f) hf hinj hSclosed.measurableSet
    (C := (5 / 4 : ℝ)) (by norm_num) hcomp
  have himg : f '' (Subtype.val ⁻¹' riemannianClosedBallOf (B.model i).metric y R) =
      B.map i t ht '' riemannianClosedBallOf (B.model i).metric y R := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
  have hS2 := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (B.model i).metric (B.domain i t) hAclosed.measurableSet hAU
  rw [himg, hS2] at hle
  refine hle.trans (mul_le_mul' ?_ le_rfl)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [this]
  norm_num

theorem ballVolume_le_of_ball_subset_image {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (y : (B.model i).Carrier)
    (hy : y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    (hδ : B.accuracy t ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (hr8 : r ^ 2 ≤ 8) :
    DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
        (B.map i t ht y) r ≤ ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (B.model i).metric y 4 := by
  have hδpos := B.accuracy_pos t ht
  have hpos : 0 < 1 - B.accuracy t := by linarith
  have hsq : 0 < Real.sqrt (1 - B.accuracy t) := Real.sqrt_pos.mpr hpos
  have hn4 : 4 ≤ (B.accuracy t)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδpos]
    norm_num
    exact hδ
  set R : ℝ := r / Real.sqrt (1 - B.accuracy t) with hR
  have hRr : R * Real.sqrt (1 - B.accuracy t) = r := by
    rw [hR]; field_simp
  have hRpos : 0 < R := div_pos hr hsq
  have hR2 : R ^ 2 * (1 - B.accuracy t) = r ^ 2 := by
    rw [← hRr, mul_pow, Real.sq_sqrt hpos.le]
  have hR4 : R < 4 := by
    have : R ^ 2 < 4 ^ 2 := by nlinarith [sq_nonneg R]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hcap := riemannianBallOf_subset_image_closedBall B i t ht y hy hRpos (hR4.le.trans hn4)
    (by linarith)
  rw [hRr] at hcap
  have hvol := riemannianVolumeMeasure_image_le_of_inner_le B i t ht y hy (hR4.le.trans hn4) hδ
  have hclosed : riemannianClosedBallOf (B.model i).metric y R ⊆
      riemannianBallOf (B.model i).metric y 4 := by
    intro x hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hR4)
  unfold DifferentialGeometry.Geometry.Measure.ballVolume
  calc _ ≤ _ := MeasureTheory.measure_mono hcap
    _ ≤ _ := hvol
    _ ≤ _ := mul_le_mul' le_rfl (MeasureTheory.measure_mono hclosed)

end DifferentialGeometry.RicciFlow.LongTime
