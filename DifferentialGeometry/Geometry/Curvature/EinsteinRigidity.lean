module

public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

theorem eq_smul_id_of_trace_div_finrank_le_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hT : IsSelfAdjoint T)
    (h : ∀ v : V, (Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V T * ⟪v, v⟫_ℝ ≤ ⟪T v, v⟫_ℝ) :
    T = ((Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V T) • (LinearMap.id : V →ₗ[ℝ] V) := by
  classical
  set c : ℝ := (Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V T with hc
  set S : V →ₗ[ℝ] V := T - c • (LinearMap.id : V →ₗ[ℝ] V) with hS
  have hTsym : ∀ u v : V, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint T).mpr hT
  have hsymm : ∀ u v : V, ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := fun u v => (real_inner_comm u v).symm
  have hSsym : ∀ u v : V, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := by
    intro u v
    simp only [hS, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hTsym u v, RCLike.conj_to_real]
  have hSnonneg : ∀ v : V, 0 ≤ ⟪S v, v⟫_ℝ := by
    intro v
    have hv := h v
    have h1 : ⟪S v, v⟫_ℝ = ⟪T v, v⟫_ℝ - c * ⟪v, v⟫_ℝ := by
      simp only [hS, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [h1, hc]
    linarith [hv]
  by_cases hfr : Module.finrank ℝ V = 0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfr
    have hT0 : T = 0 := LinearMap.ext fun v => hsub.elim _ _
    rw [hT0, hc, hfr]
    simp
  · have hfr' : (Module.finrank ℝ V : ℝ) ≠ 0 := by exact_mod_cast hfr
    have htrace : LinearMap.trace ℝ V S = 0 := by
      rw [hS, map_sub, map_smul, LinearMap.trace_id]
      rw [smul_eq_mul, hc]
      field_simp
      ring
    let b := stdOrthonormalBasis ℝ V
    have hdiag (i : Fin (Module.finrank ℝ V)) : ⟪b i, S (b i)⟫_ℝ = 0 := by
      have hsum : ∑ i, ⟪b i, S (b i)⟫_ℝ = 0 := by
        rw [← LinearMap.trace_eq_sum_inner S b, htrace]
      have hnonneg (i : Fin (Module.finrank ℝ V)) : 0 ≤ ⟪b i, S (b i)⟫_ℝ := by
        rw [← hSsym (b i) (b i)]
        exact hSnonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hsum
      exact this i (Finset.mem_univ i)
    have hzero (u : V) : S u = 0 := by
      have hcoeff (i : Fin (Module.finrank ℝ V)) : ⟪S u, b i⟫_ℝ = 0 := by
        by_contra hne
        have hD : ⟪S (b i), b i⟫_ℝ = 0 := by
          rw [hSsym (b i) (b i), hdiag i]
        have hquad : ∀ t : ℝ,
            ⟪S (u + t • b i), u + t • b i⟫_ℝ =
              ⟪S u, u⟫_ℝ + 2 * t * ⟪S u, b i⟫_ℝ + t ^ 2 * ⟪S (b i), b i⟫_ℝ := by
          intro t
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, hSsym u (b i), hsymm (S (b i)) u, RCLike.conj_to_real]
          ring
        have hq : ∀ t : ℝ, 0 ≤ ⟪S u, u⟫_ℝ + 2 * t * ⟪S u, b i⟫_ℝ := by
          intro t
          have := hSnonneg (u + t • b i)
          rw [hquad t, hD] at this
          linarith
        have ht := hq (-(⟪S u, u⟫_ℝ + 1) / (2 * ⟪S u, b i⟫_ℝ))
        have hval : ⟪S u, u⟫_ℝ + 2 * (-(⟪S u, u⟫_ℝ + 1) / (2 * ⟪S u, b i⟫_ℝ)) *
            ⟪S u, b i⟫_ℝ = -1 := by
          field_simp
          ring
        linarith [hval ▸ ht]
      have hrepr : S u = ∑ i, b.repr (S u) i • b i := (b.toBasis.sum_repr (S u)).symm
      rw [hrepr]
      apply Finset.sum_eq_zero
      intro i _
      rw [b.repr_apply_apply]
      have : ⟪b i, S u⟫_ℝ = 0 := by
        rw [hsymm]
        exact hcoeff i
      rw [this, zero_smul]
    have hS0 : S = 0 := LinearMap.ext hzero
    rw [hS, sub_eq_zero] at hS0
    rw [hS0, hc]

end DifferentialGeometry.Geometry.Curvature
