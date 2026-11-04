module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

def perturbedInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  g + h

@[simp] theorem perturbedInner_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    perturbedInner g h v w = g v w + h v w := by
  rfl

theorem perturbedInner_self_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) {δ : ℝ}
    (hg_nonneg : ∀ v : E, 0 ≤ g v v)
    (hδ : ∀ v w : E, |h v w| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g w w))
    (v : E) :
    (1 - δ) * g v v ≤ perturbedInner g h v v := by
  have hsq : Real.sqrt (g v v) * Real.sqrt (g v v) = g v v :=
    Real.mul_self_sqrt (hg_nonneg v)
  have hdiag : |h v v| ≤ δ * g v v := by
    calc
      |h v v| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g v v) := hδ v v
      _ = δ * (Real.sqrt (g v v) * Real.sqrt (g v v)) := by ring
      _ = δ * g v v := by rw [hsq]
  have hge : -(δ * g v v) ≤ h v v := neg_le_of_abs_le hdiag
  rw [perturbedInner_apply]
  nlinarith

theorem perturbedInner_pos_of_metricCauchySchwarzBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g h : E →L[ℝ] E →L[ℝ] ℝ) {δ : ℝ}
    (hg_pos : ∀ v : E, v ≠ 0 → 0 < g v v) (hδ_lt : δ < 1)
    (hδ : ∀ v w : E, |h v w| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g w w))
    (v : E) (hv : v ≠ 0) :
    0 < perturbedInner g h v v ∧ (1 - δ) * g v v ≤ perturbedInner g h v v := by
  have hg_nonneg : ∀ u : E, 0 ≤ g u u := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp
    · exact (hg_pos u hu).le
  have hcoeff : 0 < 1 - δ := by linarith
  have hlower := perturbedInner_self_lower_bound g h hg_nonneg hδ v
  have hgv : 0 < g v v := hg_pos v hv
  exact ⟨lt_of_lt_of_le (mul_pos hcoeff hgv) hlower, hlower⟩

theorem isVonNBounded_sublevel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (hg : Bornology.IsVonNBounded ℝ {v : E | g v v < 1}) :
    Bornology.IsVonNBounded ℝ {v : E | g v v < r} := by
  set sr := Real.sqrt r with hsr_def
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hr
  have hsr_sq : sr * sr = r := by
    rw [hsr_def, ← Real.sqrt_mul hr.le, Real.sqrt_mul_self hr.le]
  set L : E →L[ℝ] E := sr • ContinuousLinearMap.id ℝ E with hL_def
  have hL_apply : ∀ w : E, L w = sr • w := by
    intro w; rw [hL_def]; simp
  have himg := hg.image L
  have hset_eq :
      {v : E | g v v < r}
        = (L : E → E) '' {w : E | g w w < 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hv
      refine ⟨sr⁻¹ • v, ?_, ?_⟩
      · have hscale : g (sr⁻¹ • v) (sr⁻¹ • v) = sr⁻¹ * (sr⁻¹ * g v v) := by
          simp only [map_smul, smul_apply, smul_eq_mul]
        rw [hscale]
        have hsr_ne : sr ≠ 0 := ne_of_gt hsr_pos
        have : sr⁻¹ * (sr⁻¹ * g v v) = g v v / r := by
          field_simp
          rw [← hsr_sq]; ring
        rw [this, div_lt_one hr]; exact hv
      · rw [hL_apply]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsr_pos), one_smul]
    · rintro ⟨w, hw, rfl⟩
      rw [hL_apply]
      have hscale : g (sr • w) (sr • w) = sr * (sr * g w w) := by
        simp only [map_smul, smul_apply, smul_eq_mul]
      rw [hscale]
      have hrw : sr * (sr * g w w) = r * g w w := by
        rw [← mul_assoc, hsr_sq]
      rw [hrw]
      calc r * g w w < r * 1 := by
              apply mul_lt_mul_of_pos_left hw hr
        _ = r := mul_one r
  rw [hset_eq]
  exact himg

theorem perturbedInner_isVonNBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) {δ : ℝ}
    (hg_nonneg : ∀ v : E, 0 ≤ g v v)
    (hδ_lt : δ < 1)
    (hδ : ∀ v w : E, |h v w| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g w w))
    (hg : Bornology.IsVonNBounded ℝ {v : E | g v v < 1}) :
    Bornology.IsVonNBounded ℝ {v : E | perturbedInner g h v v < 1} := by
  have hcoeff : 0 < 1 - δ := by linarith
  set r := (1 - δ)⁻¹ with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; exact inv_pos.mpr hcoeff
  have hsub : {v : E | perturbedInner g h v v < 1} ⊆ {v : E | g v v < r} := by
    intro v hv
    rw [Set.mem_ofPred_eq] at hv ⊢
    have hlb := perturbedInner_self_lower_bound g h hg_nonneg hδ v
    have h1 : (1 - δ) * g v v < 1 := lt_of_le_of_lt hlb hv
    rw [hr_def, ← one_div]
    rw [lt_div_iff₀ hcoeff, mul_comm]
    exact h1
  exact (isVonNBounded_sublevel_smul g hr_pos hg).subset hsub

theorem metricCauchySchwarzBound_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) {δ δ' : ℝ} (hle : δ ≤ δ')
    (hb : ∀ v w : E, |h v w| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g w w)) :
    ∀ v w : E, |h v w| ≤ δ' * Real.sqrt (g v v) * Real.sqrt (g w w) := by
  intro v w
  refine (hb v w).trans ?_
  have hnonneg : 0 ≤ Real.sqrt (g v v) * Real.sqrt (g w w) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc δ * Real.sqrt (g v v) * Real.sqrt (g w w)
      = δ * (Real.sqrt (g v v) * Real.sqrt (g w w)) := by ring
    _ ≤ δ' * (Real.sqrt (g v v) * Real.sqrt (g w w)) :=
      mul_le_mul_of_nonneg_right hle hnonneg
    _ = δ' * Real.sqrt (g v v) * Real.sqrt (g w w) := by ring

theorem metricCauchySchwarzBound_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ) {δ δ' : ℝ}
    (hδ : ∀ v w : E, |h v w| ≤ δ * Real.sqrt (g v v) * Real.sqrt (g w w))
    (hδ' : ∀ v w : E, |h v w| ≤ δ' * Real.sqrt (g v v) * Real.sqrt (g w w)) :
    ∀ v w : E, |h v w| ≤ min δ δ' * Real.sqrt (g v v) * Real.sqrt (g w w) := by
  rcases le_total δ δ' with hle | hle
  · simpa [min_eq_left hle] using hδ
  · simpa [min_eq_right hle] using hδ'

end DifferentialGeometry.Analysis.InnerProductSpace
