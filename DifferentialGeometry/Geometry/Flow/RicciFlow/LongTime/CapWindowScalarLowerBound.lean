module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.UniformCapWindowScalarLowerBound

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem cap_window_scalar_lower_bound_of_diagonal_choice :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ≥0, ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
      (∀ {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ},
      (∀ n, (K n).time (j n).castSucc < t n) → (∀ n, t n < (K n).time (j n).succ) →
      ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
        {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
          GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) →
      (∀ n, (K n).EventSlabsDerivative C (Q n) (Fin.last (K n).eventCount)) →
      (∀ n i hi b, max (Q n) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
      ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc) (z : ((K n).stage (j n).castSucc).Carrier)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl z)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x →
        ‖x.val‖ < ((n : ℝ) + 1) + 1 →
        t n - (K n).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        c * ((recordsK n i hi).static b).neck.scale ≤
          ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z) ∧
      (∀ {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
        (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n)
        (htK : ∀ n, t n < (K n).horizon)
        {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
          ((K n).time (Fin.last (K n).eventCount)) (K n).horizon},
        (∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl) →
      ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
        {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
          GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) →
      (∀ n, (K n).EventSlabsDerivative C (Q n) (Fin.last (K n).eventCount)) →
      (∀ n, (G n).DerivativeBoundBefore C (Q n) (K n).horizon) →
      (∀ n i hi b, max (Q n) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
      ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (z : ((K n).stage (Fin.last (K n).eventCount)).Carrier)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl z)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x →
        ‖x.val‖ < ((n : ℝ) + 1) + 1 →
        t n - (K n).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        c * ((recordsK n i hi).static b).neck.scale ≤ (G n).flow.scalar (t n) z) := by
  obtain ⟨c, hc, hB⟩ :=
    RetainedCoreHistory.exists_scalar_lower_bound_of_cap_window_trace_late.{u}
  refine ⟨c, hc, fun C => ?_⟩
  have hθ0 : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2) := fun n => by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hθ1 : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  choose Cb hCb h2 using fun n : ℕ => hB (1 - 1 / ((n : ℝ) + 2)) (hθ0 n) (hθ1 n) C
  choose Rn hRn m₀ hm₀ ζ δ₀ hζ hζh hδ h4 using fun n : ℕ => h2 n ((n : ℝ) + 1) (by positivity)
  have hqage_of : ∀ (n : ℕ) {q age : ℝ}, 0 < q →
      age ≤ (1 - 1 / ((n : ℝ) + 2)) * q⁻¹ →
      q * age ≤ 1 - 1 / ((n : ℝ) + 2) := by
    intro n q age hq hage
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm (1 - 1 / ((n : ℝ) + 2)) q⁻¹, ← mul_assoc, mul_inv_cancel₀ hq.ne',
      one_mul] at h1
  refine ⟨fun n => min (Cb n) (1 / ((n : ℝ) + 1) ^ 2), fun n => max (Rn n) ((n : ℝ) + 1),
    fun n => min (ζ n) (1 / ((n : ℝ) + 1)), fun n => min (δ₀ n) (1 / ((n : ℝ) + 1)),
    fun n => max (m₀ n) (n + 2), fun n => ⟨lt_min (hCb n) (by positivity), min_le_right _ _⟩,
    fun n => ⟨lt_min (hζ n) (by positivity), min_le_right _ _⟩,
    fun n => ⟨lt_min (hδ n) (by positivity), min_le_right _ _⟩,
    fun n => le_max_right _ _, fun n => le_max_right _ _, ?_, ?_⟩
  · intro K j t hjt htj Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδF hacc hrad hord hslabK hbirth
      hbirthA n i hi hl z A b x hx hxn hage
    set q := ((recordsK n i hi).static b).neck.scale with hqdef
    have hq : 0 < q := ((recordsK n i hi).static b).neck.scale_pos
    have hjc : (K n).time i.succ ≤ (K n).time (j n).castSucc := (K n).time_strictMono.monotone hl
    have hage0 : 0 ≤ t n - (K n).time i.succ := sub_nonneg.mpr (hjc.trans (hjt n).le)
    have hqage : q * (t n - (K n).time i.succ) ≤ 1 - 1 / ((n : ℝ) + 2) :=
      hqage_of n hq hage
    have hqcan : 0 < max (Q n) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hder : (K n).EventSlabsDerivative C (max (Q n) 1) (j n).castSucc :=
      fun j' hj' => OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_left _ _)
        (hslabK n j' (hj'.trans_le (Fin.le_last _)))
    have hcur : ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore C (max (Q n) 1)
        (t n) :=
      ((K n).toHistory.event (j n)).incoming.derivativeBoundBefore_mono (htj n).le
        (OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_left _ _)
          (hslabK n (j n) (Fin.castSucc_lt_last (j n))))
    have hbirth' : max (Q n) 1 ≤ Cb n * q :=
      (hbirth n i hi b).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
    have hmain := h4 n (K n) (recordsK n) (hcanK n) ((le_max_left _ _).trans (hrad n))
      (le_trans (le_max_left _ _) (hord n)) ((hacc n).trans (min_le_left _ _)) (recordsF n)
      (δ₀ n) (fun i' hi' => (hδF n i' hi').trans (min_le_left _ _)) le_rfl (max (Q n) 1) a₀
      (1 - 1 / ((n : ℝ) + 2)) hqcan le_rfl (fun x => (hHI n x).1) (fun x => (hHI n x).2)
      (j n).castSucc ((K n).time (j n).succ) ((K n).toHistory.event (j n)).incoming
      ((K n).event_initial (j n)) hder (t n) (hjt n) (htj n) hcur i hi hl z A b x hx hage hxn
      hbirth' (hbirthA n i hi b)
    exact scalar_ge_of_age_factor hc hq hage0
      (lt_of_le_of_lt hqage (hθ1 n)) hmain
  · intro K t htl htK G hG Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδF hacc hrad hord hslabK hderF
      hbirth hbirthA n i hi hl z A b x hx hxn hage
    set q := ((recordsK n i hi).static b).neck.scale with hqdef
    have hq : 0 < q := ((recordsK n i hi).static b).neck.scale_pos
    have hjc : (K n).time i.succ ≤ (K n).time (Fin.last (K n).eventCount) :=
      (K n).time_strictMono.monotone hl
    have hage0 : 0 ≤ t n - (K n).time i.succ := sub_nonneg.mpr (hjc.trans (htl n).le)
    have hqage : q * (t n - (K n).time i.succ) ≤ 1 - 1 / ((n : ℝ) + 2) :=
      hqage_of n hq hage
    have hqcan : 0 < max (Q n) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hder : (K n).EventSlabsDerivative C (max (Q n) 1) (Fin.last (K n).eventCount) :=
      fun j' hj' => OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_left _ _) (hslabK n j' hj')
    have hcur : (G n).DerivativeBoundBefore C (max (Q n) 1) (t n) :=
      (G n).derivativeBoundBefore_mono (htK n).le
        (OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_left _ _) (hderF n))
    have hGi : (G n).flow.base.metric ((K n).time (Fin.last (K n).eventCount)) =
        (K n).initialMetric (Fin.last (K n).eventCount) := by
      rw [hG n]
      exact (K n).horizon_slab_initial_metric ((htl n).trans (htK n))
    have hbirth' : max (Q n) 1 ≤ Cb n * q :=
      (hbirth n i hi b).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
    have hmain := h4 n (K n) (recordsK n) (hcanK n) ((le_max_left _ _).trans (hrad n))
      (le_trans (le_max_left _ _) (hord n)) ((hacc n).trans (min_le_left _ _)) (recordsF n)
      (δ₀ n) (fun i' hi' => (hδF n i' hi').trans (min_le_left _ _)) le_rfl (max (Q n) 1) a₀
      (1 - 1 / ((n : ℝ) + 2)) hqcan le_rfl (fun x => (hHI n x).1) (fun x => (hHI n x).2)
      (Fin.last (K n).eventCount) (K n).horizon (G n) hGi hder (t n) (htl n) (htK n) hcur i hi hl
      z A b x hx hage hxn hbirth' (hbirthA n i hi b)
    exact scalar_ge_of_age_factor hc hq hage0
      (lt_of_le_of_lt hqage (hθ1 n)) hmain

theorem hnotK_of_capWindowScalar {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    {T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier} {R : ℕ → ℝ}
    (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n)) {η : ℝ}
    (hcws : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (hl : i.succ ≤ Fin.last (K n).eventCount)
      (z : ((K n).stage (Fin.last (K n).eventCount)).Carrier)
      (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl z)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
      (x : standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x →
      ‖x.val‖ < ((n : ℝ) + 1) + 1 →
      t n - (K n).time i.succ ≤
        (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
      η * ((recordsK n i hi).static b).neck.scale ≤ (G n).flow.scalar (t n) z)
    (hsepF : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
      i.succ ≤ Fin.last (K n).eventCount →
      t n - (K n).time i.succ ≤ (((recordsK n i hi).static b).neck.scale)⁻¹ →
      R n < η * ((recordsK n i hi).static b).neck.scale) :
    ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  rintro n ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩
  have h1 := hcws n i hi hl (yG n) A b x hx hxn hage
  have hs : 0 < ((recordsK n i hi).static b).neck.scale :=
    ((recordsK n i hi).static b).neck.scale_pos
  have hsinv : 0 < (((recordsK n i hi).static b).neck.scale)⁻¹ := inv_pos.mpr hs
  have hn2 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
  have hone : (1 : ℝ) - 1 / ((n : ℝ) + 2) ≤ 1 := by linarith only [hn2]
  have hage' : t n - (K n).time i.succ ≤ (((recordsK n i hi).static b).neck.scale)⁻¹ := by
    calc t n - (K n).time i.succ
        ≤ (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := hage
      _ ≤ 1 * (((recordsK n i hi).static b).neck.scale)⁻¹ :=
          mul_le_mul_of_nonneg_right hone hsinv.le
      _ = (((recordsK n i hi).static b).neck.scale)⁻¹ := one_mul _
  have h2 := hsepF n i hi b hl hage'
  rw [hRn n] at h2
  exact absurd h1 (not_le.mpr h2)

theorem no_cap_window_bad_point_of_diagonal_scalar_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ≥0, ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
      ∀ {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
        (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n)
        (htK : ∀ n, t n < (K n).horizon)
        {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
          ((K n).time (Fin.last (K n).eventCount)) (K n).horizon},
        (∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl) →
      ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
        {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
          GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) →
      (∀ n, (K n).EventSlabsDerivative C (Q n) (Fin.last (K n).eventCount)) →
      (∀ n, (G n).DerivativeBoundBefore C (Q n) (K n).horizon) →
      (∀ n i hi b, max (Q n) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
      ∀ {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier} {R : ℕ → ℝ},
      (∀ n, R n = (G n).flow.scalar (t n) (yG n)) →
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ Fin.last (K n).eventCount →
        t n - (K n).time i.succ ≤ (((recordsK n i hi).static b).neck.scale)⁻¹ →
        R n < c * ((recordsK n i hi).static b).neck.scale) →
      ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
          (hl : i.succ ≤ Fin.last (K n).eventCount)
          (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl (yG n))
          (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
          (x : standardCapWindow (p n).modelRadius),
          A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
            ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
            t n - (K n).time i.succ ≤
              (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨c, hc, hall⟩ := cap_window_scalar_lower_bound_of_diagonal_choice.{u}
  refine ⟨c, hc, fun C => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, hCb, hζ, hδ, hRn, hm₀, -, hdiagF⟩ := hall C
  refine ⟨Cb, Rn, ζ, δ₀, m₀, hCb, hζ, hδ, hRn, hm₀, ?_⟩
  intro K t htl htK G hG Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδF hacc hrad hord hslabK hderF
    hbirth hbirthA yG R hRn' hsepF
  exact hnotK_of_capWindowScalar recordsK hRn'
    (hdiagF htl htK hG recordsF hHI hcanK hδF hacc hrad hord hslabK hderF hbirth hbirthA) hsepF

end DifferentialGeometry.RicciFlow.Surgery.Topology
