module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable {H : RetainedCoreHistory.{u}} {p : CutoffParameters}

theorem IsCanonicalCutoffRecordFamily.rescale {p₀ : CutoffParameters} {δ₀ ρ₀ : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (hrec : H.IsCanonicalCutoffRecordFamily p₀ δ₀ ρ₀ records) (μ : ℝ) (hμ : 0 < μ) :
    (H.rescale μ hμ).IsCanonicalCutoffRecordFamily p₀ δ₀ (ρ₀ / Real.sqrt μ)
      (fun i => (records i).rescale μ hμ) := by
  have h := hrec
  obtain ⟨hf, hD, hm, hε, hc, hcan, hδ, hρ⟩ := h
  refine ⟨hf, hD, hm, hε, hc,
    fun i b => ((records i).static b).hasCanonicalWindow_rescale (hcan i b) μ hμ,
    fun i => ?_, fun i => ?_⟩
  · exact (p.rescale_eval μ hμ (H.time i.succ)).1.trans_le (hδ i)
  · exact (p.rescale_eval μ hμ (H.time i.succ)).2.1.trans_le
      (div_le_div_of_nonneg_right (hρ i) (Real.sqrt_nonneg μ))

theorem hasCanonicalCutoffRecords_rescale {p₀ : CutoffParameters} {δ₀ ρ₀ : ℝ}
    (h : H.hasCanonicalCutoffRecords p₀ δ₀ ρ₀) (μ : ℝ) (hμ : 0 < μ) :
    (H.rescale μ hμ).hasCanonicalCutoffRecords p₀ δ₀ (ρ₀ / Real.sqrt μ) := by
  have h' := (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δ₀ ρ₀).mp h
  obtain ⟨q, records, hrec⟩ := h'
  exact ((H.rescale μ hμ).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily
    p₀ δ₀ _).mpr ⟨q.rescale μ hμ, fun i => (records i).rescale μ hμ,
      hrec.rescale μ hμ⟩

private theorem cap_time_iff {μ t T θ s s' : ℝ} (hμ : 0 < μ) (hs : s' = μ * s) :
    t / μ - T / μ ≤ θ * s'⁻¹ ↔ t - T ≤ θ * s⁻¹ := by
  rw [hs, ← sub_div, mul_inv, show θ * (μ⁻¹ * s⁻¹) = θ * s⁻¹ / μ by ring]
  exact div_le_div_iff_of_pos_right hμ

theorem capWindowPoint_rescale_iff
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (μ : ℝ) (hμ : 0 < μ) {k : Fin (H.eventCount + 1)} {y : (H.stage k).Carrier}
    {t Dcap θcap : ℝ} :
    (H.rescale μ hμ).CapWindowPoint (fun i => (records i).rescale μ hμ) k y (t / μ)
        Dcap θcap ↔ H.CapWindowPoint records k y t Dcap θcap := by
  constructor
  · rintro ⟨j, hl, A, b, x, hpt, hx, ht⟩
    refine ⟨j, hl, H.traceOfRescale μ hμ A, b, x, ?_, hx, ?_⟩
    · exact hpt.trans
        (DFunLike.congr_fun (((records j).static b).rescale_window μ hμ) x)
    · exact (cap_time_iff hμ (((records j).static b).rescale_scale μ hμ)).mp ht
  · rintro ⟨j, hl, A, b, x, hpt, hx, ht⟩
    refine ⟨j, hl, H.traceToRescale μ hμ A, b, x, ?_, hx, ?_⟩
    · exact hpt.trans
        (DFunLike.congr_fun (((records j).static b).rescale_window μ hμ) x).symm
    · exact (cap_time_iff hμ (((records j).static b).rescale_scale μ hμ)).mpr ht

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
