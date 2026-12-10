module

public import DifferentialGeometry.Analysis.Calculus.Derivative.VariableEndpointIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

attribute [local instance] Measure.Subtype.measureSpace

namespace DifferentialGeometry.Analysis

theorem contDiffOn_integral_of_contDiffOn {rho : ℝ → ℂ → ℝ} {V : Set ℝ} {W K : Set ℂ}
    (hV : IsOpen V) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hrho : ContDiffOn ℝ ∞ (Function.uncurry rho) (V ×ˢ W)) :
    ContDiffOn ℝ ∞ (fun t => ∫ z in K, rho t z) V := by
  have hfin : IsFiniteMeasure (volume : Measure K) :=
    ⟨by
      rw [Measure.Subtype.volume_univ hK.measurableSet.nullMeasurableSet]
      exact hK.measure_lt_top⟩
  rw [contDiffOn_infty]
  intro m
  have hfinrho : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry rho) (V ×ˢ W) := hrho.of_le (by simp)
  have h := @DifferentialGeometry.Analysis.Integration.Measure.Parametric.contDiffOn_integral_subtype_of_isCompact
    ℝ ℂ ℝ _ _ _ _ _ _ _ _ (m : ℕ∞) K hK (volume : Measure K) hfin V (V ×ˢ W) hV (hV.prod hW)
    (Set.prod_mono Subset.rfl hKW) (Function.uncurry rho) hfinrho
  have h' : ContDiffOn ℝ (m : ℕ∞ω) (fun v => ∫ x : K, rho v x) V := h
  simpa only [Function.uncurry_apply_pair, integral_subtype hK.measurableSet] using h' 

theorem contDiffOn_intervalIntegral {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set H} (hU : IsOpen U) {S : Set ℝ} (hS : IsOpen S) {a b : ℝ}
    (hab : Set.uIcc a b ⊆ S) {G : H × ℝ → F}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in a..b, G (y, t)) U := by
  let φ : H × ℝ → H × ℝ := fun p => (p.1, (b - a) * p.2 + a)
  let Ω : Set (H × ℝ) := φ ⁻¹' (U ×ˢ S)
  have hφ : ContDiff ℝ ∞ φ := by
    exact contDiff_fst.prodMk (((contDiff_const.sub contDiff_const).mul contDiff_snd).add contDiff_const)
  have hΩ : IsOpen Ω := (hU.prod hS).preimage hφ.continuous
  have hsub : U ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact ⟨hy, hab (mul_add_mem_uIcc ht)⟩
  have hf : ContDiffOn ℝ ∞ (fun p : H × ℝ => G (p.1, (b - a) * p.2 + a)) Ω :=
    hG.comp hφ.contDiffOn (fun p hp => hp)
  rw [contDiffOn_infty]
  intro m
  have hfm : ContDiffOn ℝ (m : ℕ∞)
      (fun p : H × ℝ => G (p.1, (b - a) * p.2 + a)) Ω := hf.of_le (by simp)
  have h := DifferentialGeometry.Analysis.Integration.Measure.Parametric.contDiffOn_integral_subtype_of_isCompact
    (n := (m : ℕ∞)) (K := Icc (0 : ℝ) 1) isCompact_Icc
    (volume : Measure (Icc (0 : ℝ) 1)) hU hΩ hsub hfm
  have hsmul : ContDiffOn ℝ (m : ℕ∞)
      (fun y => (b - a) • ∫ u : Icc (0 : ℝ) 1, G (y, (b - a) * u + a)) U :=
    h.const_smul (b - a)
  exact hsmul.congr (fun y hy =>
    intervalIntegral_eq_smul_integral_unitInterval (fun s => G (y, s)) a b)

end DifferentialGeometry.Analysis
