module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem fst_mem_Ioo_of_band (Ψ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hdeck : ∀ (p : ℝ × ℝ) (m n : ℤ), Ψ (p.1 + m, p.2 + n) = ((Ψ p).1 + m, (Ψ p).2 + n))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hband : ∀ p : ℝ × ℝ, |p.1| < ε₀ → Ψ p = p) :
    (∀ t ∈ Ioo (0 : ℝ) 1, (Ψ (t, 0)).1 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t, (Ψ (t, 0)).1 ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
  have hΨc : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.mp Ψ.contMDiff
  have hline : ∀ (k : ℤ) (y : ℝ), Ψ ((k : ℝ), y) = ((k : ℝ), y) := by
    intro k y
    have := hdeck (0, y) k 0
    simp only [Int.cast_zero, add_zero, zero_add] at this
    rw [this, hband (0, y) (by simpa using hε₀)]
    simp
  have hshift : ∀ (t : ℝ) (m : ℤ), (Ψ (t + m, 0)).1 = (Ψ (t, 0)).1 + m := by
    intro t m
    have := hdeck (t, 0) m 0
    simp only [Int.cast_zero, add_zero] at this
    rw [this]
  have hL1 : ∀ t ∈ Ioo (0 : ℝ) 1, (Ψ (t, 0)).1 ∈ Ioo (0 : ℝ) 1 := by
    have hni : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, (Ψ (t, 0)).1 ≠ k := by
      intro t ht k hk
      have he : Ψ (t, 0) = Ψ (k, (Ψ (t, 0)).2) := by
        rw [hline]
        exact Prod.ext hk rfl
      have := congrArg Prod.fst (Ψ.injective he)
      simp only at this
      have h1 : (0 : ℝ) < k := this ▸ ht.1
      have h2 : (k : ℝ) < 1 := this ▸ ht.2
      have h1' : 0 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    set t₀ := min (ε₀ / 2) (1 / 2)
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have ht₀ε : |t₀| < ε₀ := by
      rw [abs_of_pos ht₀.1]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine IsPreconnected.forall_mem_Ioo_of_forall_ne (f := fun t => (Ψ (t, 0)).1)
      isPreconnected_Ioo
      (hΨc.continuous.fst.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t ht => ⟨by exact_mod_cast hni t ht 0, by exact_mod_cast hni t ht 1⟩) ht₀ ?_
    rw [hband (t₀, 0) ht₀ε]
    exact ht₀
  refine ⟨hL1, fun t ht => ?_⟩
  set m := ⌊t⌋
  set u := t - m
  have hu : u ∈ Ico (0 : ℝ) 1 := ⟨by simp only [u]; linarith [Int.floor_le t],
    by simp only [u]; linarith [Int.lt_floor_add_one t]⟩
  have htu : (Ψ (t, 0)).1 = (Ψ (u, 0)).1 + m := by
    rw [← hshift]
    simp only [u, sub_add_cancel]
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have h00 : Ψ (0, 0) = (0, 0) := hband (0, 0) (by simpa using hε₀)
    rw [← h0, h00] at htu
    rw [htu] at ht
    simp only [zero_add] at ht
    have h1 : (0 : ℝ) < m := ht.1
    have h2 : (m : ℝ) < 1 := ht.2
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  · have hu' := hL1 u ⟨h0, hu.2⟩
    rw [htu] at ht
    have h1 : (m : ℝ) < 1 := by linarith [ht.2, hu'.1]
    have h2 : (-1 : ℝ) < m := by linarith [ht.1, hu'.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    have hm : m = 0 := by omega
    have : t = u := by simp only [u, hm, Int.cast_zero, sub_zero]
    rw [this]
    exact ⟨h0, hu.2⟩

end DifferentialGeometry.Topology
