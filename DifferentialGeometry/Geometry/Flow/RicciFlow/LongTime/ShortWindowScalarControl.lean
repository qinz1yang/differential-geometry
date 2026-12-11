module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LongDepthCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_le_of_reciprocal_window
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ} (G : P.IncomingSlab a b) {C : ℝ≥0} {q A B' s v : ℝ}
    (hq : 0 < q) (z : P.Carrier)
    (hbound : ∀ t ∈ Ioo a b, q < G.flow.scalar t z →
      |derivWithin (fun w => G.flow.scalar w z) (Iic t) t| ≤ C * G.flow.scalar t z ^ 2)
    (hqA : q ≤ A) (hB' : 0 < B') (hs : s ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (hend : G.flow.scalar v z ≤ A) (htime : (C : ℝ) * |v - s| ≤ A⁻¹ - B'⁻¹) :
    G.flow.scalar s z ≤ B' := by
  have hlip := (G.lipschitzOnWith_inv_max_scalar_at hq z hbound).mono Ioo_subset_Ico_self
  have hd := hlip.dist_le_mul s hs v hv
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hmv : 0 < max q (G.flow.scalar v z) := hq.trans_le (le_max_left _ _)
  have hms : 0 < max q (G.flow.scalar s z) := hq.trans_le (le_max_left _ _)
  have hinv : A⁻¹ ≤ (max q (G.flow.scalar v z))⁻¹ := inv_anti₀ hmv (max_le hqA hend)
  have habs : |s - v| = |v - s| := abs_sub_comm s v
  have hlow : B'⁻¹ ≤ (max q (G.flow.scalar s z))⁻¹ := by
    have h1 := (abs_le.mp hd).1
    rw [habs] at h1
    linarith
  exact (le_max_right _ _).trans ((inv_le_inv₀ hB' hms).mp hlow)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_le_two_mul_window
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ} (G : P.IncomingSlab a b) {C : ℝ≥0}
    {q C₀ Q B s v : ℝ} (hq : 0 < q) (z : P.Carrier)
    (hbound : ∀ t ∈ Ioo a b, q < G.flow.scalar t z →
      |derivWithin (fun w => G.flow.scalar w z) (Iic t) t| ≤ C * G.flow.scalar t z ^ 2)
    (hQ : 0 < Q) (hC₀ : 0 < C₀) (hqA : q ≤ C₀ * Q) (hbud : 2 * C * C₀ * B ≤ 1)
    (hs : s ∈ Ioo a b) (hv : v ∈ Ioo a b) (hsv : s ≤ v) (hsB : v - B / Q ≤ s)
    (hend : G.flow.scalar v z ≤ C₀ * Q) : G.flow.scalar s z ≤ 2 * (C₀ * Q) := by
  have hCQ : 0 < C₀ * Q := mul_pos hC₀ hQ
  refine G.scalar_le_of_reciprocal_window hq z hbound hqA (by positivity) hs hv hend ?_
  have h1 : (C : ℝ) * |v - s| ≤ C * (B / Q) := by
    apply mul_le_mul_of_nonneg_left _ C.2
    rw [abs_of_nonneg (sub_nonneg.mpr hsv)]
    linarith
  have h2 : (C₀ * Q)⁻¹ - (2 * (C₀ * Q))⁻¹ = 1 / (2 * C₀ * Q) := by
    field_simp
    ring
  have h3 : (C : ℝ) * (B / Q) ≤ 1 / (2 * C₀ * Q) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hQ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hbud hQ.le]
  rw [h2]
  exact h1.trans h3

theorem RetainedCoreHistory.hder_of_eventSlabsDerivative (K : RetainedCoreHistory.{u})
    {Ctime : ℝ≥0} {q : ℝ} (h : K.EventSlabsDerivative Ctime q (Fin.last K.eventCount))
    (j' : Fin K.eventCount) :
    (K.toHistory.event j').incoming.DerivativeBoundBefore Ctime q (K.toHistory.time j'.succ) :=
  h j' (Fin.castSucc_lt_last j')

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HUshort (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (Ctime : ℝ≥0) (C₀ B : ℝ) : Prop :=
  0 ≤ B → 0 < C₀ → 2 * Ctime * C₀ * B ≤ 1 →
  ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
      v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
      (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
    ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) w ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
      R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
      ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
          (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ((Kh n).event j').incoming.flow.scalar v x ≤
          C₀ * ((Kh n).event j').incoming.flow.scalar v w →
      ∀ s : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ s → s ≤ v →
        (Kh n).time j'.castSucc < s →
        EventData.ObservedHistory.longDepthExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n j' h1 h2 s x →
        ∀ z : ((Kh n).stage j'.castSucc).Carrier,
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric s) x z <
              ENNReal.ofReal
                (1 / Real.sqrt (C * ((Kh n).event j').incoming.flow.scalar v w)) →
            ((Kh n).event j').incoming.flow.scalar s z ≤
              C * ((Kh n).event j').incoming.flow.scalar v w

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.has_short_scalar_control_of_has_scalar_control (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (Ctime : ℝ≥0) (C₀ B : ℝ)
    (h : EventData.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
    EventData.ObservedHistory.HUshort Kh Tn aSeed σ haT hsT has pT seedTrace y R L Ctime C₀ B := by
  intro _ _ _ Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨C, hC, hev⟩ := h Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, hev.mono ?_⟩
  intro n hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx _ s hs1 hsv hs3 hg z hz
  exact hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx s hs1 hsv hs3 hg z hz

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.has_scalar_control_of_has_short_scalar_control_and_top (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (Ctime : ℝ≥0) (C₀ B : ℝ) (hB : 0 ≤ B) (hC₀ : 0 < C₀) (hbud : 2 * Ctime * C₀ * B ≤ 1)
    (hshort : EventData.ObservedHistory.HUshort Kh Tn aSeed σ haT hsT has pT seedTrace y R L Ctime C₀ B)
    (htop : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∀ᶠ n in atTop,
    ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
      v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
      (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
    ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) w ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
      R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
      ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
          (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ((Kh n).event j').incoming.flow.scalar v x ≤
          C₀ * ((Kh n).event j').incoming.flow.scalar v w) :
    EventData.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B := by
  intro Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨C, hC, hev⟩ := hshort hB hC₀ hbud Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, htop Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd] with n hn ht
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx s hs1 hsv hs3 hg z hz
  exact hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx (ht j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx) s hs1 hsv hs3 hg z hz

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HUshort_of_time_space (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (Ctime : ℝ≥0) (qthr : ℕ → ℝ) (hqpos : ∀ n, 0 < qthr n)
    (hder : ∀ n (j' : Fin (Kh n).eventCount),
      ((Kh n).event j').incoming.DerivativeBoundBefore Ctime (qthr n) ((Kh n).time j'.succ))
    (C₀ B : ℝ) (hq : ∀ᶠ n in atTop, qthr n ≤ 5 / 4 * C₀ * R n)
    (hspace : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ᶠ n in atTop,
    ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
      v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
      (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
    ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) w ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
      R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
      ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
          (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ((Kh n).event j').incoming.flow.scalar v x ≤
          C₀ * ((Kh n).event j').incoming.flow.scalar v w →
      ∀ s : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ s → s ≤ v →
        (Kh n).time j'.castSucc < s →
        EventData.ObservedHistory.longDepthExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n j' h1 h2 s x →
        ∀ z : ((Kh n).stage j'.castSucc).Carrier,
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric s) x z <
              ENNReal.ofReal
                (1 / Real.sqrt (Cb * ((Kh n).event j').incoming.flow.scalar v w)) →
            ((Kh n).event j').incoming.flow.scalar v z ≤
              5 / 4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w)) :
    EventData.ObservedHistory.HUshort Kh Tn aSeed σ haT hsT has pT seedTrace y R L Ctime C₀ B := by
  intro _ hC₀ hbud Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨Cb, hCb, hev⟩ := hspace Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨max Cb (4 * C₀), le_max_of_le_left hCb, ?_⟩
  filter_upwards [hev, hq] with n hn hqn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx htopx s hs1 hsv hs3 hg z hz
  have hRn := hR n
  have hQ : 0 < ((Kh n).event j').incoming.flow.scalar v w := hRn.trans_le hRw
  have hCb0 : 0 < Cb := lt_of_lt_of_le one_pos hCb
  have hrad : 1 / Real.sqrt (max Cb (4 * C₀) * ((Kh n).event j').incoming.flow.scalar v w) ≤
      1 / Real.sqrt (Cb * ((Kh n).event j').incoming.flow.scalar v w) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hCb0 hQ))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le))
  have hz' := hz.trans_le (ENNReal.ofReal_le_ofReal hrad)
  have hend := hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2
      w hwseed hwnear hRw x hx htopx s hs1 hsv hs3 hg z hz'
  have hqA : qthr n ≤ 5 / 4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w) := by
    simpa only [mul_assoc] using
      hqn.trans (mul_le_mul_of_nonneg_left hRw (by positivity : 0 ≤ 5 / 4 * C₀))
  have hsb : s ∈ Ioo ((Kh n).time j'.castSucc) ((Kh n).time j'.succ) := ⟨hs3, hsv.trans_lt hv2⟩
  have hvb : v ∈ Ioo ((Kh n).time j'.castSucc) ((Kh n).time j'.succ) := ⟨hv1, hv2⟩
  have hCQ : 0 < C₀ * ((Kh n).event j').incoming.flow.scalar v w := mul_pos hC₀ hQ
  have hC₀' := hC₀.ne'
  have hQ' := hQ.ne'
  have h1 : (Ctime : ℝ) * |v - s| ≤ Ctime * (B / ((Kh n).event j').incoming.flow.scalar v w) := by
    apply mul_le_mul_of_nonneg_left _ Ctime.2
    rw [abs_of_nonneg (sub_nonneg.mpr hsv)]
    linarith only [hs1]
  have h2 : (5 / 4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w))⁻¹ -
      (4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w))⁻¹ =
      11 / (20 * C₀ * ((Kh n).event j').incoming.flow.scalar v w) := by
    field_simp
    ring
  have h3 : (Ctime : ℝ) * (B / ((Kh n).event j').incoming.flow.scalar v w) ≤
      11 / (20 * C₀ * ((Kh n).event j').incoming.flow.scalar v w) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hQ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hbud hQ.le, hQ.le]
  have hlt : (Ctime : ℝ) * |v - s| ≤
      (5 / 4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w))⁻¹ -
        (4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w))⁻¹ := by
    rw [h2]
    exact h1.trans h3
  have htime := ((Kh n).event j').incoming.scalar_le_of_reciprocal_window (hqpos n) z
    (fun t ht hqt => hder n j' z t ht hqt) hqA
    (by positivity : 0 < 4 * (C₀ * ((Kh n).event j').incoming.flow.scalar v w)) hsb hvb hend hlt
  have hmax := mul_le_mul_of_nonneg_right (le_max_right Cb (4 * C₀)) hQ.le
  exact htime.trans (by simpa only [mul_assoc] using hmax)

end DifferentialGeometry.RicciFlow.Surgery.Topology
