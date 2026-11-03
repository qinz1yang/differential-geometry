module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Analysis.Convex.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isCompact_convexHull_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) :=
  DifferentialGeometry.Analysis.Convex.isCompact_convexHull_of_isCompact hK

theorem exists_neg_pairing_of_zero_notMem_convexHull (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u w, B u w = B w u) (hpos : ∀ u, u ≠ 0 → 0 < B u u) {K : Set E}
    (hKc : IsCompact K) (hKne : K.Nonempty) (h0 : (0 : E) ∉ convexHull ℝ K) :
    ∃ v : E, B v v = 1 ∧ ∀ u ∈ K, B v u < 0 := by
  set C := convexHull ℝ K with hC
  have hCc : IsCompact C := isCompact_convexHull_of_isCompact hKc
  have hCne : C.Nonempty := hKne.mono (subset_convexHull ℝ K)
  have hcont : Continuous (fun u : E => B u u) :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  obtain ⟨z, hzC, hzmin⟩ := hCc.exists_isMinOn hCne hcont.continuousOn
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hzC)
  have hBz : 0 < B z z := hpos z hz0
  have hopt : ∀ u ∈ C, 0 ≤ B z (u - z) := by
    intro u hu
    by_contra hneg
    push Not at hneg
    set d := u - z with hd
    have hd0 : d ≠ 0 := by
      intro h
      rw [h, map_zero] at hneg
      exact lt_irrefl _ hneg
    have hdd : 0 < B d d := hpos d hd0
    set t := min 1 (-(B z d) / B d d) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hneg) hdd)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htd : t * B d d ≤ -(B z d) := by
      have := min_le_right 1 (-(B z d) / B d d)
      rw [← ht] at this
      calc t * B d d ≤ (-(B z d) / B d d) * B d d := mul_le_mul_of_nonneg_right this hdd.le
        _ = -(B z d) := div_mul_cancel₀ _ hdd.ne'
    have hmem : z + t • d ∈ C := by
      have h := (convex_convexHull ℝ K) hzC hu (sub_nonneg.2 ht1) ht0.le (by ring)
      convert h using 1
      rw [hd]
      module
    have hle := hzmin hmem
    simp only [mem_ofPred_eq] at hle
    have hexp : B (z + t • d) (z + t • d) = B z z + 2 * t * B z d + t ^ 2 * B d d := by
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsymm d z]
      ring
    rw [hexp] at hle
    nlinarith
  set c := Real.sqrt (B z z) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 hBz
  refine ⟨(-c⁻¹) • z, ?_, fun u hu => ?_⟩
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hcc : c * c = B z z := Real.mul_self_sqrt hBz.le
    field_simp
    linarith
  · have h1 := hopt u (subset_convexHull ℝ K hu)
    simp only [map_sub] at h1
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : 0 < B z u := by linarith
    have : 0 < c⁻¹ * B z u := mul_pos (inv_pos.2 hc0) h2
    linarith

end DifferentialGeometry.Geometry.FiniteSoul
