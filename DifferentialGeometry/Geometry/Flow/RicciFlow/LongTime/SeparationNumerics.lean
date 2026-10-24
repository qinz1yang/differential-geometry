import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConditionalScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HclosGFirstExitP6M4
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LongDepthCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastSlabClosure

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sepT_sep4_of_sepRho_ceiling {N Q R S θ₀ Cg Ct : ℝ} (hR : 0 < R) (hRQ : R ≤ Q)
    (hS : N * max N Q ≤ S) (hN4 : 4 * max (max 1 Cg) 1 < N)
    (hNθ : θ₀ * (max (max 1 Cg) 1 * (2 * max Ct 1)) ≤ N) :
    θ₀ * R ≤ 1 / (2 * max Ct 1) / max (max 1 Cg) 1 * S ∧
      2 * (2 * (max (max 1 Cg) 1 * R)) < S := by
  have hM1 : (1 : ℝ) ≤ max (max 1 Cg) 1 := le_max_right _ _
  have hCt : (0 : ℝ) < max Ct 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hN0 : 0 < N := by linarith
  have hNR : N * R ≤ S := by
    have h1 : N * R ≤ N * max N Q :=
      mul_le_mul_of_nonneg_left (hRQ.trans (le_max_right _ _)) hN0.le
    linarith
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 2 * max Ct 1 * max (max 1 Cg) 1 := by positivity
    rw [div_div, one_div_mul_eq_div, le_div_iff₀ hpos]
    have h2 : θ₀ * (max (max 1 Cg) 1 * (2 * max Ct 1)) * R ≤ N * R :=
      mul_le_mul_of_nonneg_right hNθ hR.le
    nlinarith
  · have h3 : 4 * max (max 1 Cg) 1 * R < N * R := mul_lt_mul_of_pos_right hN4 hR
    linarith

theorem hsepT_hsep4_ev_of_sepRho {Ctime' : ℝ≥0} {Cg θ₀ : ℝ}
    {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    {T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n) (ρs : ℕ → ℝ → ℝ)
    (hceil : ∀ n, R n ≤ (ρs n (t n) ^ 2)⁻¹)
    (hsepρ : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        (t n - B / R n ≤ (K n).time i.succ ∨
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ((n : ℝ) + 1) * max ((n : ℝ) + 1) (ρs n (t n) ^ 2)⁻¹ ≤
          ((recordsK n i hi).static b).neck.scale) :
    ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
      θ₀ * R n ≤ 1 / (2 * max (Ctime' : ℝ) 1) / max (max 1 Cg) 1 *
          ((recordsK n i hi).static b).neck.scale ∧
        2 * (2 * (max (max 1 Cg) 1 * R n)) < ((recordsK n i hi).static b).neck.scale := by
  set X : ℝ := max (4 * max (max 1 Cg) 1)
    (θ₀ * (max (max 1 Cg) 1 * (2 * max (Ctime' : ℝ) 1))) with hX
  filter_upwards [hsepρ 1 one_pos,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop X] with n hs hn
  intro i hi b hij hy
  have hX1 : 4 * max (max 1 Cg) 1 ≤ X := le_max_left _ _
  have hX2 : θ₀ * (max (max 1 Cg) 1 * (2 * max (Ctime' : ℝ) 1)) ≤ X := le_max_right _ _
  exact sepT_sep4_of_sepRho_ceiling (hRpos n) (hceil n) (hs i hi b hij (Or.inr hy))
    (by linarith) (by linarith)

theorem hRa_of_hPN (R a : ℕ → ℝ) (hR : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (ha : ∀ n, 1 ≤ a n) : ∀ n, 1 ≤ R n * a n := fun n => by
  have h1 := hR n
  have h2 := ha n
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem hT₀X_of_hPN (T₀ c a : ℕ → ℝ) (hc : ∀ n, 0 < c n) (h : ∀ n, T₀ n ≤ c n * a n) :
    ∀ n, T₀ n / c n ≤ a n := fun n => by
  rw [div_le_iff₀ (hc n)]
  linarith [h n]

theorem hRr_of_hRn1 (R : ℕ → ℝ) (hR1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) {rX : ℝ}
    (hrX : 0 < rX) : Tendsto (fun n => R n * rX ^ 2) atTop atTop := by
  have hT : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hR1 n))
      tendsto_natCast_atTop_atTop
  exact hT.atTop_mul_const (pow_pos hrX 2)

theorem hlate_of_hwin_hRa (R a s : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, a n ≤ s n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * a n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * (s n - T / R n) := by
  intro T hT
  filter_upwards [hwin T hT] with n hn
  exact (hRa n).trans (mul_le_mul_of_nonneg_left hn (hR n).le)

theorem ObservedHistory.hclosC_of_HU_kernel (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hL : Tendsto L atTop atTop)
    {rX : ℝ} (hrX : 0 < rX)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) rX)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt s).Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s) (a₀ + s) x)
    (hU : ∀ B : ℝ, Topology.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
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
              ENNReal.ofReal (L n / Real.sqrt (R n)) :=
  Topology.ObservedHistory.hclosC_of_hclosG Kh Tn aSeed σ haT hsT has pT seedTrace y R L
    (Topology.ObservedHistory.hclosG_of_firstExit Kh Tn aSeed σ haT hsT has pT seedTrace y R L hRpos
      (fun _ => rX) hL hsmall hclock (hRr_of_hRn1 R hRn1 hrX) hwin
      (hlate_of_hwin_hRa R (fun n => (aSeed n : ℝ)) (fun n => (σ n : ℝ)) hRpos hwin hRa)
      ha₀ hpin
      (Topology.ObservedHistory.scalar_bound_first_exit_of_long_depth_admission Kh Tn aSeed σ haT hsT has pT seedTrace y R L hU))

theorem ObservedHistory.hclosCF_of_HU_kernel (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hL : Tendsto L atTop atTop)
    {rX : ℝ} (hrX : 0 < rX)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) rX)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt s).Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s) (a₀ + s) x)
    (hUF : ∀ B : ℝ,
      Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
      v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : (Fin.last (Kh n).eventCount) ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
          hjσ x₁),
      ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ (Fin.last (Kh n).eventCount))
        (h2 : (Fin.last (Kh n).eventCount) ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage
          (Fin.last (Kh n).eventCount)).Carrier),
        riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
            ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) w ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
            (tr.point (Fin.last (Kh n).eventCount) le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt
              (R n)) →
        R n ≤ metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w →
        ∀ x ∈ riemannianBallOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w
            (Rad / Real.sqrt (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
              w)),
        ∀ τ : ℝ, v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ τ
          → τ ≤ v →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ →
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) τ)
              ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) :=
  Topology.ObservedHistory.hclosCF_of_hclosGF Kh Tn aSeed σ haT hsT has pT seedTrace y R L
    (Topology.ObservedHistory.last_slab_closure_of_long_depth_admission Kh Tn aSeed σ haT hsT has pT seedTrace y R L hRpos
      (fun _ => rX) hL hsmall hclock (hRr_of_hRn1 R hRn1 hrX) hwin
      (hlate_of_hwin_hRa R (fun n => (aSeed n : ℝ)) (fun n => (σ n : ℝ)) hRpos hwin hRa)
      ha₀ hpin hUF)

end DifferentialGeometry.RicciFlow.Surgery.Topology
