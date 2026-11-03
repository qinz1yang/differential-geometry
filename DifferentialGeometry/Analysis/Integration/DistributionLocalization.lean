module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem integral_mul_cutoff_eq_of_eq_zero_off_compact
    {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKs : K ⊆ Ω)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {S : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : ∀ᵐ p ∂ν, p.2 ∉ K → S p = 0)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x ∈ K, χ x = 1) ∧ (∀ x ∈ K, fderiv ℝ χ x = 0) ∧
      (∫ p, S p * ψ p.2 ∂ν) = ∫ p, S p * (χ p.2 * ψ p.2) ∂ν := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKs
  have hδhalf : 0 < δ / 2 := by linarith
  have hδhalfδ : δ / 2 < δ := by linarith
  have hcth : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ hδhalfδ K
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (s := Metric.thickening δ K)
      (t := Metric.cthickening (δ / 2) K) Metric.isOpen_thickening
      Metric.isClosed_cthickening hcth
  have hχc : HasCompactSupport χ := by
    refine HasCompactSupport.intro' (K := Metric.cthickening δ K)
      (hK.cthickening (r := δ)) Metric.isClosed_cthickening ?_
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun hxt =>
      hx ((Metric.closure_thickening_subset_cthickening δ K)
        (by simpa only [tsupport, hχsupp] using hxt))
  have hχderiv : ∀ x ∈ K, fderiv ℝ χ x = 0 := by
    intro x hx
    have hxthick : x ∈ Metric.thickening (δ / 2) K :=
      Metric.self_subset_thickening hδhalf K hx
    have hnhds : Metric.thickening (δ / 2) K ∈ 𝓝 x :=
      Metric.isOpen_thickening.mem_nhds hxthick
    have heq : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hnhds] with y hy
      exact (hχone y).1 (Metric.thickening_subset_cthickening (δ / 2) K hy)
    rw [heq.fderiv_eq]
    simp
  refine ⟨χ, hχ, hχc, ?_, ?_, hχderiv, ?_⟩
  · rw [tsupport, hχsupp]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ
  · intro x hx
    exact (hχone x).1
      (Metric.thickening_subset_cthickening (δ / 2) K
        (Metric.self_subset_thickening hδhalf K hx))
  · apply integral_congr_ae
    filter_upwards [hS] with p hp
    by_cases hpK : p.2 ∈ K
    · rw [(hχone p.2).1
        (Metric.thickening_subset_cthickening (δ / 2) K
          (Metric.self_subset_thickening hδhalf K hpK)), one_mul]
    · rw [hp hpK]
      ring

end DifferentialGeometry.Analysis
