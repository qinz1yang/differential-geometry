module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaDiagonalExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

namespace NoncollapsedCanonicalHypotheses

variable {H : ℕ → EventData.ObservedHistory.{u}} {t : ∀ n, Icc (0 : ℝ) (H n).horizon}
  {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ} {hR : ∀ n, 0 < R n}

theorem exists_tracedKappa (d : NoncollapsedCanonicalHypotheses H t y R hR) :
    ∃ ρnc : ℕ → ℝ, Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (H n).isParabolicallyRmControlledBall v
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
        ENNReal.ofReal (d.kappa * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' := by
  obtain ⟨Ls, hLs, hev⟩ := Filter.exists_tendsto_atTop_eventually_diagonal
    (fun k : ℕ => d.volume_ge ((k : ℝ) + 1) ((k : ℝ) + 1) ((k : ℝ) + 1)
      (by positivity) (by positivity) (by positivity))
  have hsR : ∀ n, 0 < Real.sqrt (R n) := fun n => Real.sqrt_pos.mpr (hR n)
  refine ⟨fun n => ((Ls n : ℝ) + 1) / Real.sqrt (R n), ?_, ?_⟩
  · have hfun : (fun n => ((Ls n : ℝ) + 1) / Real.sqrt (R n) * Real.sqrt (R n)) =
        fun n => (Ls n : ℝ) + 1 := funext fun n => div_mul_cancel₀ _ (hsR n).ne'
    rw [hfun]
    exact (tendsto_natCast_atTop_atTop.comp hLs).atTop_add tendsto_const_nhds
  · intro D T hD hT
    filter_upwards [hev, hLs.eventually_ge_atTop ⌈max D T⌉₊] with n hn hL
    intro x hx v hvt hv tr r'' hr0 hr hball
    have hDT : max D T ≤ (Ls n : ℝ) + 1 :=
      calc max D T ≤ (⌈max D T⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (Ls n : ℝ) := by exact_mod_cast hL
        _ ≤ (Ls n : ℝ) + 1 := by linarith
    have hx' := riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right (le_trans (le_max_left D T) hDT) (Real.sqrt_nonneg _)) hx
    have hv' : (t n : ℝ) - ((Ls n : ℝ) + 1) / R n ≤ v := by
      linarith [div_le_div_of_nonneg_right (le_trans (le_max_right D T) hDT) (hR n).le]
    have hϱ : Real.sqrt (R n) * r'' ≤ (Ls n : ℝ) + 1 := by
      have := (le_div_iff₀ (hsR n)).1 hr
      linarith
    have hball' : (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (Real.sqrt (R n) * r'' / Real.sqrt (R n)) := by
      rw [mul_div_cancel_left₀ _ (hsR n).ne']
      exact hball
    have h := hn x hx' v hvt hv' tr (Real.sqrt (R n) * r'') (mul_pos (hsR n) hr0) hϱ hball'
    have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
    exact (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hfin (R n) (hR n)).1 h

theorem eventually_localKappa_base (d : NoncollapsedCanonicalHypotheses H t y R hR) (A : ℝ) :
    ∀ᶠ n in atTop,
    ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
        (A / Real.sqrt (R n)),
    ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ 1 / Real.sqrt (R n) →
      (H n).isParabolicallyRmControlledBall (t n) x ρ' →
      ENNReal.ofReal (d.kappa * ρ' ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage (t n)) (t n)) x ρ' := by
  filter_upwards [d.volume_ge (max A 1) 1 1 (lt_max_of_lt_right one_pos) one_pos one_pos] with n hn
  intro x hx ρ' hρ0 hρr hball
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
  have hx' := riemannianBallOf_mono _ _
    (div_le_div_of_nonneg_right (le_max_left A 1) (Real.sqrt_nonneg _)) hx
  have hϱ : Real.sqrt (R n) * ρ' ≤ 1 := by
    have := (le_div_iff₀ hsR).1 hρr
    linarith
  let tr := BackwardPointTrace.singleton (H n) ((H n).activeStage (t n)) x
  have hpt : tr.point ((H n).activeStage (t n)) le_rfl ((H n).activeStage_mono le_rfl) = x :=
    tr.endpoint_eq
  have hball' : (H n).isParabolicallyRmControlledBall (t n)
      (tr.point ((H n).activeStage (t n)) le_rfl ((H n).activeStage_mono le_rfl))
      (Real.sqrt (R n) * ρ' / Real.sqrt (R n)) := by
    rw [hpt, mul_div_cancel_left₀ _ hsR.ne']
    exact hball
  have h := hn x hx' (t n) le_rfl (by linarith [div_pos one_pos (hR n)]) tr
    (Real.sqrt (R n) * ρ') (mul_pos hsR hρ0) hϱ hball'
  rw [hpt] at h
  have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  exact (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hfin (R n) (hR n)).1 h

end NoncollapsedCanonicalHypotheses

theorem nonempty_nativeDataWithTracedKappa_iff {H : ℕ → EventData.ObservedHistory.{u}}
    {t : ∀ n, Icc (0 : ℝ) (H n).horizon} {y : ∀ n, ((H n).stageAt (t n)).Carrier}
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) :
    Nonempty (NoncollapsedCanonicalHypotheses H t y R hR) ↔
      Nonempty (CanonicalCurvatureHypotheses H) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ ρnc : ℕ → ℝ,
        Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
        ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' := by
  constructor
  · rintro ⟨d⟩
    obtain ⟨ρnc, hradii, hkappa⟩ := d.exists_tracedKappa
    exact ⟨⟨d.native⟩, d.kappa, d.kappa_pos, ρnc, hradii, hkappa⟩
  · rintro ⟨⟨N⟩, κ, hκ, ρnc, hradii, hkappa⟩
    exact ⟨NoncollapsedCanonicalHypotheses.ofTracedKappa N hκ hradii hkappa⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_traced_volume_lower_bound_of_profile_data {H : ℕ → ObservedHistory.{u}}
    {t : ∀ n, Icc (0 : ℝ) (H n).horizon} {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ}
    {hR : ∀ n, 0 < R n} (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses H t y R hR) (σ : ℕ → ℝ)
    (hσ : Tendsto (fun n => σ n * Real.sqrt (R n)) atTop atTop) :
    ∃ ρnc : ℕ → ℝ, (∀ n, ρnc n ≤ σ n) ∧
      Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (d.kappa * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' :=
  exists_tracedKappa_le d.volume_ge σ hσ



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
