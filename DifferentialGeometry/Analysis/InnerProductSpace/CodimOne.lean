module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem inner_self_eq_sq_of_normal {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (L : W →ₗ[ℝ] V)
    (hL : ∀ a, a ≠ 0 → 0 < ⟪L a, L a⟫_ℝ)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1) (n D : V)
    (hn : ⟪n, n⟫_ℝ = 1) (hnL : ∀ a, ⟪n, L a⟫_ℝ = 0)
    (hDL : ∀ a, ⟪D, L a⟫_ℝ = 0) : ⟪D, D⟫_ℝ = ⟪D, n⟫_ℝ ^ 2 := by
  classical
  set c : ℝ := ⟪D, n⟫_ℝ with hc
  set P : V := D - c • n with hP
  have hLn : ∀ a, ⟪L a, n⟫_ℝ = 0 := by
    intro a
    simpa only [real_inner_comm] using hnL a
  have hPn : ⟪P, n⟫_ℝ = 0 := by
    simp only [hP, inner_sub_left, real_inner_smul_left, hn, hc]
    ring
  have hPL : ∀ a, ⟪P, L a⟫_ℝ = 0 := by
    intro a
    simp only [hP, inner_sub_left, real_inner_smul_left, hDL a, hnL a]
    ring
  let Φ : W × ℝ →ₗ[ℝ] V :=
    L.coprod (LinearMap.toSpanSingleton ℝ V n)
  have hΦ : ∀ (a : W) (r : ℝ), Φ (a, r) = L a + r • n := fun _ _ => rfl
  have hpair : ∀ (a : W) (r : ℝ), ⟪L a + r • n, n⟫_ℝ = r := by
    intro a r
    rw [inner_add_left, real_inner_smul_left, hLn a, hn]
    ring
  have hzero : ∀ a : W, L a = 0 → a = 0 := by
    intro a ha
    by_contra hne
    have h := hL a hne
    rw [ha] at h
    simp at h
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, r⟩ h0
    rw [hΦ] at h0
    have hr : r = 0 := by
      have h1 := hpair a r
      rw [h0, inner_zero_left] at h1
      exact h1.symm
    subst hr
    rw [zero_smul, add_zero] at h0
    rw [hzero a h0]
    rfl
  have hfin : Module.finrank ℝ (W × ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact hdim.symm
  obtain ⟨⟨a, r⟩, har⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj P
  rw [hΦ] at har
  have hr : r = 0 := by
    have h1 := hpair a r
    rw [har, hPn] at h1
    exact h1.symm
  subst hr
  rw [zero_smul, add_zero] at har
  have hP0 : P = 0 := by
    have h2 := hPL a
    rw [← har] at h2
    have ha0 : a = 0 := by
      by_contra hne
      exact (ne_of_gt (hL a hne)) h2
    rw [← har, ha0, map_zero]
  have hD : D = c • n := sub_eq_zero.mp hP0
  rw [hD]
  simp only [real_inner_smul_left, real_inner_smul_right, hn]
  ring

end DifferentialGeometry.Analysis.InnerProductSpace
