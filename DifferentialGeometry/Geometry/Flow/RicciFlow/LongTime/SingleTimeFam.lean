module

public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalPerturbationUpper
public import DifferentialGeometry.Geometry.Curvature.OuterTransferRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SingleTimeHLow
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter
open Manifold
open scoped Manifold ContDiff ENNReal Topology

universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Single

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hm : FiniteVolumeHyperbolicModel.{u}} {s δ : ℝ} {U : TopologicalSpace.Opens Hm.Carrier}
  {φ : Hm.Carrier → (postStage F.observation s).Carrier}

theorem hLow1_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ : 0 < δ) (hacc1 : δ ≤ 1 / 10000)
    (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹) :
    ∀ q ∈ riemannianBallOf (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) 1,
      SectionalBoundedBelowAt (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s))
        q (-((1 : ℝ) ^ 2)⁻¹) := by
  intro q hq
  have hnpos : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hn : (10000 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    simpa using hacc1
  have hyd : y ∈ U := hU (riemannianBallOf_mono _ _ (by linarith) hy)
  have hsource : riemannianClosedBallOf Hm.metric y 4 ⊆ (U : Set _) :=
    fun z hz => hU (closedBall_subset_buffer_single hδ y hy (by linarith) hz)
  have hlow4 : ∀ x ∈ riemannianClosedBallOf Hm.metric y 4, ∀ v : TangentSpace (𝓡 3) x,
      Hm.metric.inner x v v ≤ (2 : ℝ) ^ 2 *
        (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)).inner (φ x)
          (mfderiv (𝓡 3) (𝓡 3) φ x v) (mfderiv (𝓡 3) (𝓡 3) φ x v) := by
    intro x hx v
    have hlo := metric_lower_single hs hck x
      (closedBall_subset_buffer_single hδ y hy (by linarith) hx) v
    have hnn := metric_inner_self_nonneg Hm.metric x v
    have hacc : δ ≤ 1 / 2 := by linarith
    nlinarith
  have hcap := ambient_ball_subset_image_single hsm hf
    (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s))
    y hyd (R := 4) (L := 2) (by norm_num) (by norm_num) hsource hlow4
  obtain ⟨z, hz4, rfl⟩ := hcap (riemannianBallOf_mono _ _ (by norm_num) hq)
  have hz2 : z ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) :=
    closedBall_subset_buffer_single hδ y hy (by linarith) hz4
  obtain ⟨q', hq', hiff⟩ := curvature_bridge_single hsm hf hU hck
    (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s))
    (fun w => by
      ext a b
      simp only [localPullInner_apply, scaleMetric_inner, smul_apply, smul_eq_mul])
    z hz2
  have hsec : ∀ a b : TangentSpace (𝓡 3) z,
      metricRm04StandardAt Hm.metric z a b b a =
        -(1 / 4 : ℝ) * (Hm.metric.inner z a a * Hm.metric.inner z b b -
          Hm.metric.inner z a b ^ 2) := fun a b => by
    rw [metricRm_eq_neg_quarter Hm z a b]; ring
  have hnorm := normSq0S_metricRm04At_eq_of_constant_sectional_numerator
    Hm.metric z (-(1 / 4 : ℝ)) hsec
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [hrank] at hnorm
  have hRm1 : Real.sqrt (normSq0S Hm.metric z 4 (metricRm04At Hm.metric z)) ≤ 1 :=
    Real.sqrt_le_one.mpr (by rw [hnorm]; norm_num)
  have hmodel : ∀ u v w : TangentSpace (𝓡 3) z,
      let r := riemannOp (cov := leviCivitaConnection Hm.metric) (hcov := leviCivitaConnection_contMDiffCovariantDerivative Hm.metric) z u v w
      Real.sqrt (Hm.metric.inner z r r) ≤
        1 * Real.sqrt (Hm.metric.inner z u u) * Real.sqrt (Hm.metric.inner z v v) *
          Real.sqrt (Hm.metric.inner z w w) := by
    intro u v w
    have h := sqrt_inner_riemannOp_le Hm.metric z u v w
    have hu := Real.sqrt_nonneg (Hm.metric.inner z u u)
    have hv := Real.sqrt_nonneg (Hm.metric.inner z v v)
    have hw := Real.sqrt_nonneg (Hm.metric.inner z w w)
    have huvw : 0 ≤ Real.sqrt (Hm.metric.inner z u u) * Real.sqrt (Hm.metric.inner z v v) *
        Real.sqrt (Hm.metric.inner z w w) := by positivity
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hRm1 huvw
    simpa only [mul_assoc] using this
  have hpin := (cusp_sectional_pinching_of_small_metric_derivatives q' Hm.metric z
    (ε := δ) (K := 1) (by linarith) (by norm_num) (fun k hk => (hq' k hk).le) hmodel
    (fun a b => by rw [metricRm_eq_neg_quarter Hm z a b]; ring)).1
  exact ((hiff _).mp hpin).mono (by norm_num)

theorem ball_subset_image_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ0 : 0 < δ) (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹)
    {R : ℝ} (hR : 0 < R) (hRn : R ≤ δ⁻¹) (hδ : δ < 1) :
    riemannianBallOf (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s))
        (φ y) (R * Real.sqrt (1 - δ)) ⊆ φ '' riemannianClosedBallOf Hm.metric y R := by
  have hsub := closedBall_subset_buffer_single hδ0 y hy hRn
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  have hsq : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr hpos
  have hnpos : 0 < δ⁻¹ := inv_pos.mpr hδ0
  have hy2 : y ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) :=
    riemannianBallOf_mono _ _ (by linarith) hy
  have hcap := ambient_ball_subset_image_single hsm hf
    (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) y
    (hU hy2) hR (inv_pos.mpr hsq : 0 < (Real.sqrt (1 - δ))⁻¹)
    (fun x hx => hU (hsub hx))
    (fun x hx v => by
      have hlow := metric_lower_single hs hck x (hsub hx) v
      have hnn := metric_inner_self_nonneg Hm.metric x v
      have hL : ((Real.sqrt (1 - δ))⁻¹) ^ 2 = (1 - δ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hpos.le]
      rw [hL, inv_mul_eq_div, le_div_iff₀ hpos]
      linarith)
  have hRL : R / (Real.sqrt (1 - δ))⁻¹ = R * Real.sqrt (1 - δ) := by
    rw [div_inv_eq_mul]
  rwa [hRL] at hcap

theorem image_volume_upper_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ0 : 0 < δ) (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹)
    {R : ℝ} (hRn : R ≤ δ⁻¹) (hδ : δ ≤ 1 / 4) :
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
        (postStage F.observation s).Carrier
        (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s))
        (φ '' riemannianClosedBallOf Hm.metric y R) ≤
      ENNReal.ofReal 2 *
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) Hm.Carrier
          Hm.metric (riemannianClosedBallOf Hm.metric y R) := by
  classical
  let : MeasurableSpace Hm.Carrier := borel _
  have : BorelSpace Hm.Carrier := ⟨rfl⟩
  let : MeasurableSpace (postStage F.observation s).Carrier := borel _
  have : BorelSpace (postStage F.observation s).Carrier := ⟨rfl⟩
  let : MeasurableSpace U := borel _
  have : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)
  obtain ⟨hf, hinj⟩ := hf
  have hsub := closedBall_subset_buffer_single hδ0 y hy hRn
  have hAU : riemannianClosedBallOf Hm.metric y R ⊆ (U : Set _) := fun x hx => hU (hsub hx)
  have hAclosed : IsClosed (riemannianClosedBallOf Hm.metric y R) :=
    isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist Hm.metric y) continuous_const
  have hSclosed : IsClosed ((Subtype.val : U → _) ⁻¹' riemannianClosedBallOf Hm.metric y R) :=
    hAclosed.preimage continuous_subtype_val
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
  have hcomp : ∀ x ∈ (Subtype.val ⁻¹' riemannianClosedBallOf Hm.metric y R : Set U),
      ∀ v : TangentSpace (𝓡 3) x,
      gb.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        (5 / 4 : ℝ) * gdom.inner x v v := by
    intro x hx v
    rw [hmf]
    change gb.inner (φ x.val) (mfderiv (𝓡 3) (𝓡 3) φ x.val v)
      (mfderiv (𝓡 3) (𝓡 3) φ x.val v) ≤
        (5 / 4 : ℝ) * Hm.metric.inner x.val v v
    have hup := metric_upper_single hs hck x.val (hsub hx) v
    have hnn := metric_inner_self_nonneg Hm.metric x.val v
    have hδ' : (1 + δ) ≤ 5 / 4 := by linarith
    calc _ ≤ (1 + δ) * Hm.metric.inner x.val v v := hup
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ' hnn
  have hle := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_le_of_metric_upper
    (g := gdom) (h := gb) (f := f) hf hinj hSclosed.measurableSet
    (C := (5 / 4 : ℝ)) (by norm_num) hcomp
  have himg : f '' (Subtype.val ⁻¹' riemannianClosedBallOf Hm.metric y R) =
      φ '' riemannianClosedBallOf Hm.metric y R := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
  have hS2 := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    Hm.metric U hAclosed.measurableSet hAU
  rw [himg, hS2] at hle
  refine hle.trans (mul_le_mul' ?_ le_rfl)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [this]
  norm_num

theorem ballVolume_upper_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ0 : 0 < δ) (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹)
    (hδ : δ ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (hr8 : r ^ 2 ≤ 8) :
    DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) r ≤
      ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume Hm.metric y 4 := by
  have hpos : 0 < 1 - δ := by linarith
  have hsq : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr hpos
  have hn4 : 4 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ0]
    norm_num
    exact hδ
  set R : ℝ := r / Real.sqrt (1 - δ) with hR
  have hRr : R * Real.sqrt (1 - δ) = r := by
    rw [hR]; field_simp
  have hRpos : 0 < R := div_pos hr hsq
  have hR2 : R ^ 2 * (1 - δ) = r ^ 2 := by
    rw [← hRr, mul_pow, Real.sq_sqrt hpos.le]
  have hR4 : R < 4 := by
    have : R ^ 2 < 4 ^ 2 := by nlinarith [sq_nonneg R]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hcap := ball_subset_image_single hs hsm hf hU hck hδ0 y hy hRpos (hR4.le.trans hn4)
    (by linarith)
  rw [hRr] at hcap
  have hvol := image_volume_upper_single hs hsm hf hU hck hδ0 y hy (hR4.le.trans hn4) hδ
  have hclosed : riemannianClosedBallOf Hm.metric y R ⊆ riemannianBallOf Hm.metric y 4 := by
    intro x hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hR4)
  unfold DifferentialGeometry.Geometry.Measure.ballVolume
  calc _ ≤ _ := MeasureTheory.measure_mono hcap
    _ ≤ _ := hvol
    _ ≤ _ := mul_le_mul' le_rfl (MeasureTheory.measure_mono hclosed)

theorem thick_core_single (hs : 0 < s) (hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) ∧
      Function.Injective (fun x : U => φ x))
    (hU : riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹) ⊆ U)
    (hck : ∀ k : ℕ, k ≤ 2 → ∀ p ∈ riemannianBallOf Hm.metric Hm.basepoint (2 * δ⁻¹),
      Geometry.Hyperbolic.ckErr Hm (postMetric F.observation s) s⁻¹ φ k p < δ)
    (hδ : 0 < δ) (hacc1 : δ ≤ 1 / 10000)
    (y : Hm.Carrier) (hy : y ∈ riemannianBallOf Hm.metric Hm.basepoint δ⁻¹) :
    ∃ r : ℝ, 0 < r ∧
      CurvatureRadius.curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) =
        ENNReal.ofReal r ∧ 1 ≤ r ∧ r ^ 2 ≤ 8 ∧
      ENNReal.ofReal (2 / 3) * DifferentialGeometry.Geometry.Measure.ballVolume Hm.metric y (1 / 2) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) r ∧
      DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹ (inv_pos.mpr hs) (postMetric F.observation s)) (φ y) r ≤
        ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume Hm.metric y 4 := by
  have hn : (10000 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    simpa using hacc1
  obtain ⟨r, hr, hcr, hr1, hr8⟩ := exists_curvatureRadius_real _ _ one_pos
    (hLow1_single hs hsm hf hU hck hδ hacc1 y hy)
    (hUp_single hs hsm hf hU hck hδ hacc1 y hy)
  have hr3 : r ≤ 3 := by nlinarith
  refine ⟨r, hr, hcr, hr1, hr8, ?_, ballVolume_upper_single hs hsm hf hU hck hδ y hy
    (by linarith) hr hr8⟩
  have hB := ball_image_volume_lower_single hs hsm hf hU hck hδ y hy (by linarith) hr
    (by linarith)
  refine le_trans (mul_le_mul' le_rfl (MeasureTheory.measure_mono ?_)) hB
  exact riemannianBallOf_mono _ _ (by linarith)

end Single

end DifferentialGeometry.RicciFlow.LongTime
