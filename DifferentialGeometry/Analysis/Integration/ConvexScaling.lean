module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Pointwise

namespace DifferentialGeometry.Analysis

theorem integral_affine_le_of_convex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h)
    (hpos : ∀ z ∈ Ω, 0 ≤ h z) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (∫ y in Ω, h ((1 - t) • x + t • y)) ≤ (t ^ d)⁻¹ * ∫ y in Ω, h y := by
  have ht0 : 0 < t := ht.1
  let S : Set (EuclideanSpace ℝ (Fin d)) := (fun y => (1 - t) • x + t • y) '' Ω
  have hS : S ⊆ Ω := by
    rintro z ⟨y, hy, rfl⟩
    exact hcΩ hx hy (sub_nonneg.mpr ht.2) ht0.le (by ring)
  have hi : IntegrableOn h Ω volume := hh.continuousOn.integrableOn_of_subset_isCompact
    hbΩ.isCompact_closure hΩ subset_closure hbΩ.measure_lt_top.ne
  have heq : (∫ y in Ω, h ((1 - t) • x + t • y)) =
      (t ^ d)⁻¹ * ∫ z in S, h z := by
    rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => h ((1 - t) • x + y)) Ω ht0]
    rw [finrank_euclideanSpace_fin, smul_eq_mul]
    congr 1
    have himage : S = ((1 - t) • x + ·) '' (t • Ω) := by
      ext z
      simp only [S, mem_image, mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [himage]
    exact ((measurePreserving_add_left volume ((1 - t) • x)).setIntegral_image_emb
      (MeasurableEquiv.addLeft ((1 - t) • x)).measurableEmbedding h (t • Ω)).symm
  have hsmall : (∫ z in S, h z) ≤ ∫ z in Ω, h z :=
    setIntegral_mono_set hi ((ae_restrict_iff' hΩ).mpr (Eventually.of_forall hpos)) hS.eventuallyLE
  rw [heq]
  exact mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (pow_nonneg ht0.le d))

end DifferentialGeometry.Analysis
