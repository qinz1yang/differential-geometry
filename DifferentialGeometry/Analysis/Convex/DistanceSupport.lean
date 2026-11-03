module

public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Analysis.Convex.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_supporting_normal_inner_deriv_deriv_nonpos_of_local_max_infDist
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {z z' : ℝ → E} {z'' : E} {t₀ r : ℝ} (hr : 0 < r)
    (hz : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (z' t) t)
    (hz' : HasDerivAt z' z'' t₀)
    (hmax : IsLocalMax (fun t => Metric.infDist (z t) C) t₀)
    (hdist : Metric.infDist (z t₀) C = r) :
    ∃ p ∈ C, ‖z t₀ - p‖ = r ∧
      (let ν := r⁻¹ • (z t₀ - p)
       ν ∈ normalCone C p ∧ inner ℝ ν (z' t₀) = 0 ∧ inner ℝ ν z'' ≤ 0) := by
  obtain ⟨p, ⟨hp, hmin⟩, -⟩ :=
    existsUnique_norm_sub_eq_infDist hne hclosed.isComplete hconv (z t₀)
  have hnorm : ‖z t₀ - p‖ = r := hmin.trans hdist
  let ν : E := r⁻¹ • (z t₀ - p)
  have hnormal : ν ∈ normalCone C p :=
    smul_mem_normalCone (inv_nonneg.mpr hr.le) ((sub_mem_normalCone_iff hconv hp).mpr hmin)
  have hunit : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm,
      inv_mul_cancel₀ hr.ne']
  have hcontact : inner ℝ ν (z t₀ - p) = r := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  let g : ℝ → ℝ := fun t => inner ℝ ν (z t - p)
  have hgmax : IsLocalMax g t₀ := by
    filter_upwards [hmax] with t ht
    calc
      g t ≤ Metric.infDist (z t) C :=
        inner_sub_le_infDist_of_mem_normalCone hnormal hunit.le (z t)
      _ ≤ Metric.infDist (z t₀) C := ht
      _ = g t₀ := by
        rw [hdist]
        change r = inner ℝ ν (z t₀ - p)
        exact hcontact.symm
  have hz₀ : HasDerivAt z (z' t₀) t₀ := hz.self_of_nhds
  have hgderiv : HasDerivAt g (inner ℝ ν (z' t₀)) t₀ := by
    dsimp only [g]
    have hconst : HasDerivAt (fun _ : ℝ => ν) 0 t₀ := hasDerivAt_const t₀ ν
    have h := hconst.inner ℝ (hz₀.sub_const p)
    simpa only [inner_zero_left, add_zero] using h
  have hfirst : inner ℝ ν (z' t₀) = 0 := by
    rw [← hgderiv.deriv]
    exact hgmax.deriv_eq_zero
  have hgderiv_eventually : deriv g =ᶠ[𝓝 t₀] fun t => inner ℝ ν (z' t) := by
    filter_upwards [hz] with t ht
    dsimp only [g]
    have hconst : HasDerivAt (fun _ : ℝ => ν) 0 t := hasDerivAt_const t ν
    have h := hconst.inner ℝ (ht.sub_const p)
    rw [h.deriv]
    simp only [inner_zero_left, add_zero]
  have hsecond_deriv : HasDerivAt (fun t => inner ℝ ν (z' t)) (inner ℝ ν z'') t₀ := by
    have hconst : HasDerivAt (fun _ : ℝ => ν) 0 t₀ := hasDerivAt_const t₀ ν
    simpa only [inner_zero_left, add_zero] using hconst.inner ℝ hz'
  have hsecond : deriv (deriv g) t₀ = inner ℝ ν z'' := by
    rw [hgderiv_eventually.deriv_eq, hsecond_deriv.deriv]
  have hnonpos : inner ℝ ν z'' ≤ 0 := by
    rw [← hsecond]
    exact hgmax.deriv_deriv_nonpos hgderiv.continuousAt
  exact ⟨p, hp, hnorm, hnormal, hfirst, hnonpos⟩

end DifferentialGeometry.Analysis.Convex
