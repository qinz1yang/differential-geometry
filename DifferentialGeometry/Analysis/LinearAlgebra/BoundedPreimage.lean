module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

theorem exists_bounded_preimage_of_pairing_bound {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBpos : ∀ v, v ≠ 0 → 0 < B v v) (P : V →ₗ[ℝ] F)
    (hP : Surjective P) (N : V → ℝ)
    (hlow : ∀ v, (∀ k, P k = 0 → B v k = 0) → N v ≤ 2 * ‖P v‖) :
    ∀ y, ∃ w, P w = y ∧ N w ≤ 2 * ‖y‖ := by
  let Φ : V →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker P) :=
    { toFun := fun v => (B v).domRestrict (LinearMap.ker P)
      map_add' := fun v w => by ext k; simp
      map_smul' := fun c v => by ext k; simp }
  set W : Submodule ℝ V := LinearMap.ker Φ with hW
  have hWmem : ∀ v ∈ W, ∀ k, P k = 0 → B v k = 0 := by
    intro v hv k hk
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨k, hk⟩
    simpa [Φ] using h
  have hinj : Injective (P.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hPv : P v = 0 := hv
    have hB0 : B (v : V) v = 0 := hWmem v v.2 v hPv
    by_contra hne
    have hne' : (v : V) ≠ 0 := fun h => hne (Subtype.ext h)
    exact absurd hB0 (hBpos v hne').ne'
  have h1 := Φ.finrank_range_add_finrank_ker
  have h2 := P.finrank_range_add_finrank_ker
  have h3 : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (LinearMap.ker P) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have hrange : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr hP
  have h4 : Module.finrank ℝ (LinearMap.range P) = Module.finrank ℝ F := by
    rw [hrange, finrank_top]
  have hWdim : Module.finrank ℝ F ≤ Module.finrank ℝ W := by
    change Module.finrank ℝ F ≤ Module.finrank ℝ (LinearMap.ker Φ)
    omega
  have hrr : LinearMap.range (P.domRestrict W) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [LinearMap.finrank_range_of_inj hinj]
    exact hWdim
  intro y
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hrr y
  refine ⟨w, hw, ?_⟩
  have h := hlow w (hWmem w w.2)
  rwa [show P w = y from hw] at h

theorem exists_bounded_preimage_line_fst :
    ∀ v ∈ LinearMap.range (LinearMap.inl ℝ ℝ ℝ), ∃ w : ℝ × ℝ,
      (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w = v ∧ |w.1| + |w.2| ≤ 2 * ‖v‖ ∧
      ‖(LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w -
        (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w‖ ≤ 0 * (|w.1| + |w.2|) := by
  rintro v ⟨x, rfl⟩
  refine ⟨(x, 0), ?_, ?_, ?_⟩
  · simp
  · have hnorm : ‖((x, 0) : ℝ × ℝ)‖ = |x| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    change |x| + |(0 : ℝ)| ≤ 2 * ‖((x, 0) : ℝ × ℝ)‖
    rw [abs_zero, add_zero, hnorm]
    nlinarith [abs_nonneg x]
  · simp

theorem coframe_smul {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : H →L[ℝ] E) {R m a : ℝ} (hR : 0 < R)
    (Tm : Set H) (h : ∀ w ∈ Tm, m * ‖w‖ ≤ a * ‖u w‖) :
    ∀ w ∈ Tm, m * ‖w‖ ≤ (a * R) * ‖(R⁻¹ • u) w‖ := by
  intro w hw
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hr : a * R * (R⁻¹ * ‖u w‖) = a * ‖u w‖ := by
    field_simp
  rw [hr]
  exact h w hw

end DifferentialGeometry.Analysis
