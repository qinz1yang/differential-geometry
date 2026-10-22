import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterAgeRecord_P6M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HIPropagationP6HP

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem rescaledHIParam_pos_P6HP2 {a₀ c : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c) : 0 < a₀ / c :=
  div_pos ha₀ hc

theorem RetainedCoreHistory.rescale_initialHI_P6HP2 (H : RetainedCoreHistory.{u}) {c : ℝ}
    (hc : 0 < c) (j : Fin (H.eventCount + 1)) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric j) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt (H.initialMetric j) x) (x : (H.stage j).Carrier) :
    InFixedHamiltonIveyRegion ((H.rescale_P6N c hc).initialMetric j) (a₀ / c) x ∧
      -3 / (a₀ / c) ≤ metricScalarAt ((H.rescale_P6N c hc).initialMetric j) x := by
  have hca : c * (a₀ / c) = a₀ := mul_div_cancel₀ a₀ hc.ne'
  refine ⟨?_, ?_⟩
  · change InFixedHamiltonIveyRegion (scaleMetric c⁻¹ (inv_pos.mpr hc) (H.initialMetric j))
      (a₀ / c) x
    rw [inFixedHamiltonIveyRegion_scaleMetric_inv_iff_P6M hc, hca]
    exact (hHI x).1
  · change -3 / (a₀ / c) ≤ metricScalarAt (scaleMetric c⁻¹ (inv_pos.mpr hc) (H.initialMetric j)) x
    rw [metricScalarAt_scaleMetric, inv_inv]
    have h2 := (hHI x).2
    have he : -3 / (a₀ / c) = c * (-3 / a₀) := by
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left h2 hc.le

def records_raise_P6HP2 {H : ObservedHistory.{u}} {p : CutoffParameters} {T₀ : ℝ} (T₁ : ℝ)
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → GeometricCutoffRecord H i p) :
    ∀ i : Fin H.eventCount, max T₀ T₁ ≤ H.time i.succ → GeometricCutoffRecord H i p :=
  fun i h => records i ((le_max_left T₀ T₁).trans h)

theorem le_max_threshold_P6HP2 (T₀ T₁ : ℝ) : T₁ ≤ max T₀ T₁ := le_max_right T₀ T₁

theorem eventually_threshold_le_P6HP2 {T₁ B : ℝ} (hT₁ : T₁ < 1)
    {σ R T₀ : ℕ → ℝ} (hσ : ∀ k, 1 ≤ σ k) (hR : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k)
    (hT₀ : ∀ k, T₀ k ≤ σ k - B / R k) :
    ∀ᶠ k in atTop, max (T₀ k) T₁ ≤ σ k - B / R k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (1 - T₁))
  refine eventually_atTop.mpr ⟨N, fun k hk => max_le (hT₀ k) ?_⟩
  have h1T : 0 < 1 - T₁ := sub_pos.mpr hT₁
  have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hRk : (N : ℝ) + 1 ≤ R k := by linarith [hR k]
  have hRpos : 0 < R k := lt_of_lt_of_le (by positivity) hRk
  have hBR : B / R k ≤ 1 - T₁ := by
    rw [div_le_iff₀ hRpos]
    have h := (div_lt_iff₀ h1T).mp hN
    nlinarith
  linarith [hσ k]

theorem hpinch_rescaled_late_P6HP2 {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
    ∀ (H : ℕ → RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
      (pF : ℕ → CutoffParameters)
      (_recordsF : ∀ n i, GeometricCutoffRecord (H n).toHistory i (pF n)) (a₀ : ℕ → ℝ),
      (∀ n, 0 < a₀ n) →
      (∀ n x, InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x) →
      ∀ T₀ : ℕ → ℝ, (∀ n, T₁ ≤ T₀ n) →
      (∀ n (i : Fin ((H n).rescale_P6N (c n) (hc n)).eventCount), Perelman.PhiAlmostNonnegative
        (((H n).rescale_P6N (c n) (hc n)).toHistory.event i).incoming.flow
        (Ico (((H n).rescale_P6N (c n) (hc n)).time i.castSucc)
          (((H n).rescale_P6N (c n) (hc n)).time i.succ) ∩ Ici (T₀ n)) Phi) ∧
      ∀ (s : ℕ → ℝ) (G : ∀ n, (((H n).rescale_P6N (c n) (hc n)).stage
          (Fin.last ((H n).rescale_P6N (c n) (hc n)).eventCount)).IncomingSlab
          (((H n).rescale_P6N (c n) (hc n)).time
            (Fin.last ((H n).rescale_P6N (c n) (hc n)).eventCount)) (s n)),
        (∀ n, (G n).flow.base.metric (((H n).rescale_P6N (c n) (hc n)).time
            (Fin.last ((H n).rescale_P6N (c n) (hc n)).eventCount)) =
          ((H n).rescale_P6N (c n) (hc n)).initialMetric
            (Fin.last ((H n).rescale_P6N (c n) (hc n)).eventCount)) →
        ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
          (Ico (((H n).rescale_P6N (c n) (hc n)).time
            (Fin.last ((H n).rescale_P6N (c n) (hc n)).eventCount)) (s n) ∩ Ici (T₀ n)) Phi := by
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_of_initial_P6HP.{u} hT₁
  refine ⟨Phi, hPhi, ?_⟩
  intro H c hc pF recordsF a₀ ha₀ hHI T₀ hT
  exact hP (fun n => (H n).rescale_P6N (c n) (hc n))
    (fun n => (pF n).rescale_P6N (c n) (hc n))
    (fun n i => (recordsF n i).rescale_P6M (c n) (hc n))
    (fun n => a₀ n / c n) T₀ (fun n => rescaledHIParam_pos_P6HP2 (ha₀ n) (hc n))
    (fun n => (hT n).trans (le_add_of_nonneg_left (rescaledHIParam_pos_P6HP2 (ha₀ n) (hc n)).le))
    (fun n x => (H n).rescale_initialHI_P6HP2 (hc n) 0 (ha₀ n) (hHI n) x)

theorem hpinch_rescaled_const_P6HP2 {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
    ∀ (H : ℕ → RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
      (pF : ℕ → CutoffParameters)
      (_recordsF : ∀ n i, GeometricCutoffRecord (H n).toHistory i (pF n)) (a₀ : ℕ → ℝ),
      (∀ n, 0 < a₀ n) →
      (∀ n x, InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x) →
      ∀ n (i : Fin ((H n).rescale_P6N (c n) (hc n)).eventCount), Perelman.PhiAlmostNonnegative
        (((H n).rescale_P6N (c n) (hc n)).toHistory.event i).incoming.flow
        (Ico (((H n).rescale_P6N (c n) (hc n)).time i.castSucc)
          (((H n).rescale_P6N (c n) (hc n)).time i.succ) ∩ Ici T₁) Phi := by
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_rescaled_late_P6HP2.{u} hT₁
  exact ⟨Phi, hPhi, fun H c hc pF recordsF a₀ ha₀ hHI =>
    (hP H c hc pF recordsF a₀ ha₀ hHI (fun _ => T₁) (fun _ => le_rfl)).1⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
