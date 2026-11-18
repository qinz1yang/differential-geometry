module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

theorem HasDerivAt.norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} {q : E} (hγ : HasDerivAt γ v t) (hq : γ t ≠ q) :
    HasDerivAt (fun s => ‖γ s - q‖) (⟪γ t - q, v⟫_ℝ / ‖γ t - q‖) t := by
  have hsub : HasDerivAt (fun s => γ s - q) v t := hγ.sub_const q
  have hsq := hsub.norm_sq
  have hnorm : ‖γ t - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)
  have hs := hsq.sqrt (by positivity)
  have hfun : (fun s => Real.sqrt (‖γ s - q‖ ^ 2)) = fun s => ‖γ s - q‖ := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hs
  refine hs.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp [hnorm]

namespace HasDerivAt

theorem norm_ray (z c : ℂ) :
    HasDerivAt (fun t : ℝ => ‖z + t * (z - c) - c‖) ‖z - c‖ 0 := by
  have hl : HasDerivAt (fun t : ℝ => (1 + t) * ‖z - c‖) ‖z - c‖ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖z - c‖
  refine hl.congr_of_eventuallyEq ?_
  have hI : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
  filter_upwards [hI] with t ht
  have ht' : 0 < 1 + t := by linarith [show -1 < t from ht]
  rw [show z + (t : ℂ) * (z - c) - c = ((1 + t : ℝ) : ℂ) * (z - c) by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']

theorem norm_comp {f : ℝ → ℂ} {V : ℂ} (hf : HasDerivAt f V 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) ((conj (f 0) * V).re / ‖f 0‖) 0 := by
  have hn : HasDerivAt (fun t => Complex.normSq (f t)) (2 * (conj (f 0) * V).re) 0 := by
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf)
    have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf)
    have h := (hr.mul hr).add (hi.mul hi)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    · simp [Complex.normSq_apply]
  have h0' : Complex.normSq (f 0) ≠ 0 := Complex.normSq_eq_zero.not.2 h0
  have hs := hn.sqrt h0'
  have e : (fun t => ‖f t‖) = fun t => Real.sqrt (Complex.normSq (f t)) := by
    funext t
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine hs.congr_deriv ?_
  rw [Complex.normSq_eq_norm_sq (f 0), Real.sqrt_sq (norm_nonneg _)]
  have : ‖f 0‖ ≠ 0 := norm_ne_zero_iff.2 h0
  field_simp

end HasDerivAt

namespace ContinuousAt

theorem norm_sub (c z : ℂ) : ContinuousAt (fun u => ‖u - c‖) z :=
  (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt

end ContinuousAt

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem ne_of_pos_le_norm_sub {z v : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖z - v‖) : z ≠ v := by
  rintro rfl
  rw [sub_self, norm_zero] at h
  linarith

end DifferentialGeometry.Analysis.InnerProductSpace
