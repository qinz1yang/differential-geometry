module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BallContainmentSameSlab

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hscal_sameSlab_of_isTracedRegion {Hs : ℕ → ObservedHistory.{u}}
    {s : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {y : ∀ n, ((Hs n).stageAt (s n)).Carrier} {R : ℕ → ℝ}
    {l : Filter ℕ} (hR : ∀ᶠ n in l, 0 < R n) {D T K ℓ₀ : ℝ} (hK : 0 ≤ K) (hℓ₀ : 0 < ℓ₀)
    (hℓD : ℓ₀ * Real.exp (9 * K * T) ≤ D)
    (htr : ∀ᶠ n in l, (Hs n).isTracedRegion (s n) (y n) (2 * D / Real.sqrt (R n)) (T / R n)
      (K * R n)) :
    ∀ᶠ n in l,
    ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
        (D / Real.sqrt (R n)),
      ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
        τ < s n →
      ∀ z : ((Hs n).stageAt (s n)).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
          ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ 9 * K * R n := by
  filter_upwards [hR, htr] with n hRn hn
  intro x hx τ h1 h2 h3 z hz
  have hsq : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hexp : Real.exp (9 * (K * R n) * (T / R n)) = Real.exp (9 * K * T) := by
    congr 1
    field_simp
  have hrad : D / Real.sqrt (R n) + Real.exp (9 * (K * R n) * (T / R n)) *
      (ℓ₀ / Real.sqrt (R n)) ≤ 2 * D / Real.sqrt (R n) := by
    rw [hexp, show Real.exp (9 * K * T) * (ℓ₀ / Real.sqrt (R n)) =
      ℓ₀ * Real.exp (9 * K * T) / Real.sqrt (R n) by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hsq.le
  have h := scalar_le_on_ball_of_isTracedRegion_sameSlab (Hs n) (s n) (y n) hn
    (mul_nonneg hK hRn.le) (div_pos hℓ₀ hsq) hrad x hx τ h1 h2 h3 z hz
  linarith

theorem exists_hscal_of_isTracedRegion_of_crossEvent {Hs : ℕ → ObservedHistory.{u}}
    {s : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {y : ∀ n, ((Hs n).stageAt (s n)).Carrier}
    {aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {R : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 < R n)
    {D T K ℓ₀ C₂ : ℝ} (hK : 0 ≤ K) (hℓ₀ : 0 < ℓ₀) (hℓD : ℓ₀ * Real.exp (9 * K * T) ≤ D)
    (htr : ∀ᶠ n in atTop, (Hs n).isTracedRegion (s n) (y n) (2 * D / Real.sqrt (R n)) (T / R n)
      (K * R n))
    (hcross : ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C₂ * R n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n)) := by
  refine ⟨max (9 * K) C₂, (by positivity : (0 : ℝ) ≤ 9 * K).trans (le_max_left _ _), ?_⟩
  filter_upwards [hscal_sameSlab_of_isTracedRegion hR hK hℓ₀ hℓD htr, hcross, hR]
    with n h1 h2 hRn
  refine ⟨fun x hx τ a1 a2 a3 z hz => (h1 x hx τ a1 a2 a3 z hz).trans ?_,
    fun x hx v hav hvs hvT tr e h3 h4 t' b1 b2 b3 z hz =>
      (h2 x hx v hav hvs hvT tr e h3 h4 t' b1 b2 b3 z hz).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hRn.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hRn.le



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
