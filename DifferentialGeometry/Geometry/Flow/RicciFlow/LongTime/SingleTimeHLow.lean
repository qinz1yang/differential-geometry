module

public import DifferentialGeometry.Geometry.Curvature.OuterTransferRadius
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Component
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackErrorCore
public import DifferentialGeometry.Geometry.Metric.Volume.UniformBallVolume
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SingleTimeCurv
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Measure.VolumeComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Single

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hm : FiniteVolumeHyperbolicModel.{u}} {s δ : ℝ} {U : TopologicalSpace.Opens Hm.Carrier}
  {φ : Hm.Carrier → (postStage F.observation s).Carrier}

theorem image_volume_lower_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ0 : 0 < δ) (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹)
    {R : ℝ} (hRn : R ≤ δ⁻¹) (hδ : δ ≤ 1 / 8)
    {S : Set Hm.Carrier} (hS : IsOpen S) (hSR : S ⊆ riemannianClosedBallOf Hm.metric y R) :
    ENNReal.ofReal (2 / 3) *
        DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3) Hm.Carrier Hm.metric S ≤
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3)
        (postStage F.observation s).Carrier
        (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ '' S) := by
  classical
  let : MeasurableSpace Hm.Carrier := borel _
  have : BorelSpace Hm.Carrier := ⟨rfl⟩
  let : MeasurableSpace (postStage F.observation s).Carrier := borel _
  have : BorelSpace (postStage F.observation s).Carrier := ⟨rfl⟩
  let : MeasurableSpace U := borel _
  have : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)
  obtain ⟨hf, hinj⟩ := hf
  have hsub := closedBall_subset_buffer_single hδ0 y hy hRn
  have hAU : S ⊆ (U : Set _) := fun x hx => hU (hsub (hSR hx))
  have hSopen : IsOpen ((Subtype.val : U → _) ⁻¹' S) := hS.preimage continuous_subtype_val
  let f : U → (postStage F.observation s).Carrier := fun x => φ x
  set gb := scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s) with hgb
  let gdom := Hm.metric.restrictOpen U
  have hmf : ∀ (x : U) (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) f x v = mfderiv (𝓡 3) (𝓡 3) φ x.val v := by
    intro x v
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) φ x.val :=
      (hsm.mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt (U.isOpen.mem_nhds x.2)
    have hcomp : mfderiv (𝓡 3) (𝓡 3) f x =
        (mfderiv (𝓡 3) (𝓡 3) φ x.val).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → _) x) :=
      mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := 𝓡 3) U x).mdifferentiableAt
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hcomp : ∀ x ∈ (Subtype.val ⁻¹' S : Set U), ∀ v : TangentSpace (𝓡 3) x,
      (7 / 8 : ℝ) * gdom.inner x v v ≤
        gb.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x v) := by
    intro x hx v
    rw [hmf]
    change (7 / 8 : ℝ) * Hm.metric.inner x.val v v ≤
      gb.inner (φ x.val) (mfderiv (𝓡 3) (𝓡 3) φ x.val v)
        (mfderiv (𝓡 3) (𝓡 3) φ x.val v)
    have hlo := metric_lower_single hs hck x.val (hsub (hSR hx)) v
    have hnn := metric_inner_self_nonneg Hm.metric x.val v
    have hδ' : (7 / 8 : ℝ) ≤ 1 - δ := by linarith
    calc (7 / 8 : ℝ) * Hm.metric.inner x.val v v
        ≤ (1 - δ) * Hm.metric.inner x.val v v := mul_le_mul_of_nonneg_right hδ' hnn
      _ ≤ _ := hlo
  have hle := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_le_image_of_metric_lower
    (g := gdom) (h := gb) (f := f) hf hinj hSopen.measurableSet
    (c := (7 / 8 : ℝ)) (by norm_num) hcomp
  have himg : f '' (Subtype.val ⁻¹' S) = φ '' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
  have hS2 := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    Hm.metric U hS.measurableSet hAU
  rw [himg, hS2] at hle
  have hfactor : ENNReal.ofReal (2 / 3) ≤ ENNReal.ofReal
      (Real.sqrt ((7 / 8 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.le_sqrt_of_sq_le
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    rw [this]
    norm_num
  refine (mul_le_mul' hfactor le_rfl).trans hle

theorem ball_image_volume_lower_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ0 : 0 < δ) (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹)
    (hδ : δ ≤ 1 / 8) {r : ℝ} (hr : 0 < r) (hrn : r ≤ δ⁻¹) :
    ENNReal.ofReal (2 / 3) *
        DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3) Hm.Carrier Hm.metric
          (riemannianBallOf Hm.metric y (r / 2)) ≤
      ballVolume (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) r := by
  have hnpos : 0 < δ⁻¹ := inv_pos.mpr hδ0
  have hS : IsOpen (riemannianBallOf Hm.metric y (r / 2)) := Geometry.Metric.isOpen_riemannianBallOf Hm.metric y (r / 2)
  have hSR : riemannianBallOf Hm.metric y (r / 2) ⊆ riemannianClosedBallOf Hm.metric y (r / 2) :=
    fun z hz => (show riemannianEDistOf Hm.metric y z < ENNReal.ofReal (r / 2) from hz).le
  have h1 := image_volume_lower_single hs hsm hf hU hck hδ0 y hy (R := r / 2) (by linarith)
    hδ hS hSR
  obtain ⟨hf', hinj⟩ := hf
  have hsub := closedBall_subset_buffer_single hδ0 y hy hrn
  have hy2 : y ∈ (U : Set Hm.Carrier) := hU (riemannianBallOf_mono _ _ (by linarith) hy)
  set gb := scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s) with hgb
  have hupper : ∀ x : U, x.val ∈ riemannianClosedBallOf Hm.metric y r → ∀ v : TangentSpace (𝓡 3) x,
      gb.inner (φ x.val) (mfderiv (𝓡 3) (𝓡 3) (fun x : U => φ x) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun x : U => φ x) x v) ≤
        (3 / 2 : ℝ) ^ 2 * Hm.metric.inner x.val v v := by
    intro x hx v
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) φ x.val :=
      (hsm.mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt (U.isOpen.mem_nhds x.2)
    have hcomp : mfderiv (𝓡 3) (𝓡 3) (fun x : U => φ x) x =
        (mfderiv (𝓡 3) (𝓡 3) φ x.val).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → _) x) :=
      mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := 𝓡 3) U x).mdifferentiableAt
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
    have hup := metric_upper_single hs hck x.val (hsub hx) v
    have hnn := metric_inner_self_nonneg Hm.metric x.val v
    change gb.inner _ _ _ ≤ _ at hup
    nlinarith
  have hcap := DifferentialGeometry.Geometry.Metric.image_closedBall_subset_ball_of_metric_upper_on_opens
    gb Hm.metric U (fun x : U => φ x) hf' hinj ⟨y, hy2⟩ (r := r / 2) (R := r) (L := 3 / 2) (c := 2)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
    (fun x hx => hU (hsub hx)) hupper
  have hcont : φ '' riemannianBallOf Hm.metric y (r / 2) ⊆ riemannianBallOf gb (φ y) r := by
    rintro _ ⟨z, hz, rfl⟩
    have hzd : z ∈ (U : Set Hm.Carrier) :=
      hU (hsub (riemannianClosedBallOf_mono _ _ (by linarith) (hSR hz)))
    have := hcap ⟨⟨z, hzd⟩, hSR hz, rfl⟩
    have e : (2 : ℝ) * (r / 2) = r := by ring
    rwa [e] at this
  exact h1.trans (MeasureTheory.measure_mono hcont)

end Single

theorem hlow_single {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10000 → R ≤ δ⁻¹ →
      ∀ (s : ℝ) (hs : 0 < s) (q : H.Carrier → (postStage F.observation s).Carrier),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (2 * δ⁻¹)) →
        Set.InjOn q (riemannianBallOf H.metric H.basepoint (2 * δ⁻¹)) →
        (∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * δ⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ q k p < δ) →
        ∀ y ∈ riemannianBallOf H.metric H.basepoint R, ∃ r : ℝ, 0 < r ∧
          curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (q y) =
            ENNReal.ofReal r ∧
          ENNReal.ofReal (w * r ^ 3) ≤
            ballVolume (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (q y) r := by
  obtain ⟨c₀, hc₀, hLow⟩ := hLow_single H
  obtain ⟨v, hv, hvol⟩ := FiniteVolumeHyperbolicModel.exists_uniform_ball_volume H R (ρ := c₀ / 2) (by positivity)
  refine ⟨2 / 3 * v / 27, by positivity, fun δ hδ hδ1 hRδ s hs q hsm hinj hck y hy => ?_⟩
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint (2 * δ⁻¹), Geometry.Metric.isOpen_riemannianBallOf _ _ _⟩
  have hU : riemannianBallOf H.metric H.basepoint (2 * δ⁻¹) ⊆ U := subset_rfl
  have hδ1' : δ ≤ 1 := by linarith
  have hf := localDiffeo_single (U := U) hsm hinj
    (fun p hp => (hck 0 (Nat.zero_le _) p hp).trans_le hδ1')
  have hn : (10000 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    simpa using hδ1
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hyB : y ∈ riemannianBallOf H.metric H.basepoint δ⁻¹ := riemannianBallOf_mono _ _ hRδ hy
  have hlow := hLow F s hs δ U q hsm hf hU hck hδ hδ1 y hyB
  have hup := hUp_single hs hsm hf hU hck hδ hδ1 y hyB
  obtain ⟨r, hr, hcr, hcr1, hr8⟩ := exists_curvatureRadius_real _ _ hc₀ hlow hup
  refine ⟨r, hr, hcr, ?_⟩
  have hr3 : r ≤ 3 := by nlinarith
  have hr27 : r ^ 3 ≤ 27 := by
    calc r ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ hr.le hr3 3
      _ = 27 := by norm_num
  have hB := ball_image_volume_lower_single hs hsm hf hU hck hδ y hyB hδ8 hr (by linarith)
  have hmono : riemannianBallOf H.metric y (c₀ / 2) ⊆ riemannianBallOf H.metric y (r / 2) :=
    riemannianBallOf_mono _ _ (by linarith)
  refine le_trans ?_ hB
  calc ENNReal.ofReal (2 / 3 * v / 27 * r ^ 3)
      ≤ ENNReal.ofReal (2 / 3) * ENNReal.ofReal v := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 2 / 3 * v / 27 * r ^ 3 ≤ 2 / 3 * v / 27 * 27 :=
          mul_le_mul_of_nonneg_left hr27 (by positivity)
        linarith
    _ ≤ ENNReal.ofReal (2 / 3) * _ :=
        mul_le_mul' le_rfl ((hvol y hy).trans (MeasureTheory.measure_mono hmono))

end DifferentialGeometry.RicciFlow.LongTime
