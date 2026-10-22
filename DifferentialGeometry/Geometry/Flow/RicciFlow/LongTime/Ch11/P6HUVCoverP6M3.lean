import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HUVCondP6M3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.HUVSurvivalClosure_P6L3

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

theorem ObservedHistory.hclosC_of_cover_P6M3
    (Kh : ℕ → ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hdistC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hcover : ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) →
      ∃ ρb θb Kb : ℝ, 0 < ρb ∧ 0 < θb ∧ 0 ≤ Kb ∧ max B 0 - σ₁ ≤ θb ∧
        Dw + Real.exp (9 * Kb * θb) * (Dd + max Rad 0) ≤ ρb ∧
        ∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * ρb / Real.sqrt (R n))
          (θb / R n) (Kb * R n)) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
        v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
        ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.base.metric v) w
            (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ∀ τ : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ τ → τ ≤ v →
          (Kh n).time j'.castSucc < τ →
          riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric τ)
              ((seedTrace n).point j'.castSucc h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Rad B σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr
  obtain ⟨ρb, θb, Kb, hρb, hθb, hKb, hθσ, hcov, htrb⟩ :=
    hcover Rad B σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  filter_upwards [htrb, hdistC φ hφ ρb θb Kb hρb hθb hKb htrb,
    Filter.Eventually.filter_mono hφt (hwin θb hθb)] with n htrn hdn hwn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx τ hτ hτv hτ1
  have hRn := hR n
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hRw0 : 0 < ((Kh n).event j').incoming.flow.scalar v w := hRn.trans_le hRw
  have hM : 0 ≤ max Rad 0 := le_max_right _ _
  have hℓ : 0 < (Dd + max Rad 0) / Real.sqrt (R n) := div_pos (by linarith) hsR
  have hrad' : Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w) ≤
      max Rad 0 / Real.sqrt (R n) :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hM hsR (Real.sqrt_le_sqrt hRw))
  have hzx : riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) :=
    calc riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) x
        ≤ riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w +
          riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v) w x :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (Dd / Real.sqrt (R n)) + ENNReal.ofReal (max Rad 0 / Real.sqrt (R n)) :=
          ENNReal.add_lt_add hwnear (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrad'))
      _ = ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) := by
          rw [← ENNReal.ofReal_add (div_nonneg hDd.le hsR.le) (div_nonneg hM hsR.le), ← add_div]
  have hB : B / ((Kh n).event j').incoming.flow.scalar v w ≤ max B 0 / R n :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hRw0.le).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) hRn hRw)
  have hθR : max B 0 / R n - σ₁ / R n ≤ θb / R n := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hθσ hRn.le
  have hB0 : 0 ≤ max B 0 / R n := div_nonneg (le_max_right _ _) hRn.le
  have hvθ : (σ n : ℝ) - θb / R n ≤ v := by linarith
  have hτθ : (σ n : ℝ) - θb / R n ≤ τ := by linarith
  have hvσ : v ≤ (σ n : ℝ) := by
    have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
    linarith
  have hexp : 9 * (Kb * R n) * (θb / R n) = 9 * Kb * θb := by
    field_simp
  have hrad : Dw / Real.sqrt (R n) +
      Real.exp (9 * (Kb * R n) * (θb / R n)) * ((Dd + max Rad 0) / Real.sqrt (R n)) ≤
      ρb / Real.sqrt (R n) := by
    rw [hexp]
    have : Dw / Real.sqrt (R n) +
        Real.exp (9 * Kb * θb) * ((Dd + max Rad 0) / Real.sqrt (R n)) =
        (Dw + Real.exp (9 * Kb * θb) * (Dd + max Rad 0)) / Real.sqrt (R n) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hcov hsR.le
  have htrρ : (Kh n).isTracedRegion (σ n) (y n) (ρb / Real.sqrt (R n)) (θb / R n) (Kb * R n) :=
    htrn.mono_radius (div_pos hρb hsR)
      (div_le_div_of_nonneg_right (by linarith) hsR.le)
  exact seed_closure_of_survival_P6L3 (Kh n) (haT n) (hsT n) (has n) (seedTrace n) (y n) htrρ
    (mul_nonneg hKb hRn.le) hℓ hrad hdn x₁ hx₁ j' hjσ tr v hvθ hvσ hv1.le hv2 x hzx τ hτθ
    (hτv.trans hvσ) hτ1 (lt_of_le_of_lt hτv hv2) (hwn.trans hτθ) h1 h2

end DifferentialGeometry.RicciFlow.Surgery.Topology
