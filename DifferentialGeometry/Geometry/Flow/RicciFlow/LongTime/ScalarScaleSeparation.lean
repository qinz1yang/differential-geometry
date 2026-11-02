import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QcanThreshold
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaVolumeRescaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem mul_lt_iff_lt_div {c Q R : ℝ} (hc : 0 < c) : c * Q < R ↔ Q < R / c := by
  rw [lt_div_iff₀ hc, mul_comm]

theorem scalar_congr (H : ObservedHistory.{u}) {v w : Icc (0 : ℝ) H.horizon} (h : v = w)
    {z : (H.stageAt v).Carrier} {z' : (H.stageAt w).Carrier} (hz : HEq z z') :
    metricScalarAt (H.stageMetric (H.activeStage v) v) z =
      metricScalarAt (H.stageMetric (H.activeStage w) w) z' := by
  subst h
  rw [eq_of_heq hz]

namespace RetainedCoreHistory

theorem eventSlabsDerivative_mono (H : RetainedCoreHistory.{u}) {Ctime : ℝ≥0} {Θ Θ' : ℝ}
    (h : Θ ≤ Θ') {k : Fin (H.eventCount + 1)} (hd : H.EventSlabsDerivative Ctime Θ k) :
    H.EventSlabsDerivative Ctime Θ' k :=
  fun j hj y t ht hR => hd j hj y t ht (h.trans_lt hR)

theorem scalar_uncastRescale (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)
    (v : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (y : ((K.rescale c hc).toHistory.stageAt v).Carrier) :
    metricScalarAt ((K.rescale c hc).toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage v) v) y =
      c * metricScalarAt (K.toHistory.stageMetric
        (K.toHistory.activeStage (K.unscaleTime hc v)) (K.unscaleTime hc v))
        (K.uncastRescale hc v y) := by
  obtain ⟨w, rfl⟩ : ∃ w, K.rescaleTime hc w = v := ⟨_, K.rescale_unscaleTime hc v⟩
  obtain ⟨x, rfl⟩ := K.castRescale_surj hc w y
  have h2 := scalar_congr K.toHistory (K.unscale_rescaleTime hc w)
    ((K.heq_uncastRescale hc _ _).trans (K.heq_castRescale hc w x))
  rw [h2]
  exact K.scalar_castRescale hc w x

end RetainedCoreHistory

def origScalar (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)
    (σ : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (y : ((K.rescale c hc).toHistory.stageAt σ).Carrier) : ℝ :=
  metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage (K.unscaleTime hc σ))
    (K.unscaleTime hc σ)) (K.uncastRescale hc σ y)

theorem div_eq_origScalar (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)
    (σ : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (y : ((K.rescale c hc).toHistory.stageAt σ).Carrier) {R : ℝ}
    (hR : R = metricScalarAt ((K.rescale c hc).toHistory.stageMetric
      ((K.rescale c hc).toHistory.activeStage σ) σ) y) :
    R / c = origScalar K hc σ y := by
  rw [hR, K.scalar_uncastRescale hc σ y, mul_div_cancel_left₀ _ hc.ne']
  rfl

theorem rescaled_scalar_lt_iff_original_scalar_lt (Ho : ℕ → RetainedCoreHistory.{u}) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) {Θ : ℕ → ℝ}
    (σ : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ)
    (hRdef : ∀ n, R n = metricScalarAt (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
      (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n)) (y n)) :
    (∀ n, c n * Θ n < R n) ↔ ∀ n, Θ n < origScalar (Ho n) (hc n) (σ n) (y n) := by
  refine forall_congr' fun n => ?_
  rw [mul_lt_iff_lt_div (hc n), div_eq_origScalar (Ho n) (hc n) (σ n) (y n) (hRdef n)]

theorem rescaled_qcanSup_lt_scalar_of_qcanSup_lt_original_scalar {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    (Ho : ℕ → RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (σ : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ)
    (hRdef : ∀ n, R n = metricScalarAt (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
      (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n)) (y n))
    (hsep : ∀ n, DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon <
      origScalar (Ho n) (hc n) (σ n) (y n)) :
    ∀ n, c n * DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon < R n :=
  (rescaled_scalar_lt_iff_original_scalar_lt Ho hc σ y R hRdef).2 hsep

theorem mul_lt_of_le_max {c Θ R Qt : ℕ → ℝ} (hQt : ∀ n, Qt n < R n)
    (hR1 : ∀ n : ℕ, (n : ℝ) + 1 < R n) (henv : ∀ n, c n * Θ n ≤ max (Qt n) ((n : ℝ) + 1)) :
    ∀ n, c n * Θ n < R n :=
  fun n => (henv n).trans_lt (max_lt (hQt n) (hR1 n))

theorem eventually_mul_lt_of_tendsto_atTop_of_bounded {c Θ R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {B : ℝ}
    (hB : ∀ᶠ n in atTop, c n * Θ n ≤ B) : ∀ᶠ n in atTop, c n * Θ n < R n :=
  (hB.and (hR.eventually_gt_atTop B)).mono fun _ h => h.1.trans_lt h.2

theorem exists_Qs_slab (Ho : ℕ → RetainedCoreHistory.{u}) (Ctime₀ : ℝ≥0)
    (c Θ R Q Cb : ℕ → ℝ) {ι : ℕ → Type*} (scale : ∀ n, ι n → ℝ)
    (hslab : ∀ n, (Ho n).EventSlabsDerivative Ctime₀ (Θ n) (Fin.last (Ho n).eventCount))
    (hJ : ∀ n, c n * Θ n < R n) (hΘQ : ∀ n, Θ n ≤ Q n)
    (hQa : ∀ (n : ℕ) b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤ scale n b)
    (hQb : ∀ n b, max (Q n) 1 ≤ Cb n * scale n b) :
    ∃ Qs : ℕ → ℝ, (∀ n, Qs n ≤ Q n) ∧
      (∀ n, (Ho n).EventSlabsDerivative Ctime₀ (Qs n) (Fin.last (Ho n).eventCount)) ∧
      (∀ n, c n * Qs n < R n) ∧
      (∀ (n : ℕ) b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤ scale n b) ∧
      (∀ n b, max (Qs n) 1 ≤ Cb n * scale n b) := by
  refine ⟨Θ, hΘQ, hslab, hJ, fun n b => ?_, fun n b => ?_⟩
  · have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left (max_le_max le_rfl (hΘQ n)) h0).trans (hQa n b)
  · exact (max_le_max (hΘQ n) le_rfl).trans (hQb n b)

end DifferentialGeometry.RicciFlow.Surgery.Topology
