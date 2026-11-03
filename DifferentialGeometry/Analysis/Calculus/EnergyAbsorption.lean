module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

private lemma two_mul_le_sixteenth_sq_add_sixteen_sq
    (G δ w d : ℝ) :
    2 * G * δ * w * d ≤
      (1 / 16 : ℝ) * d ^ 2 + 16 * G ^ 2 * δ ^ 2 * w ^ 2 := by
  nlinarith only [sq_nonneg (d - 16 * G * δ * w)]

theorem exists_absorptive_energy_estimate_of_green_identity
    {V Y : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {c0 c1 c2 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    ∃ δ0 : ℝ,
      0 < δ0 ∧ δ0 < 1 / 2 ∧
      ∀ (δ : ℝ) (L : V → V) (A B D : V → Y) (W : V),
        0 ≤ δ → δ ≤ δ0 →
        -2 * inner ℝ W (L W) ≤ 2 * ‖A W‖ * ‖B W‖ →
        ‖A W‖ ≤ c0 * δ * ‖W‖ + c1 * δ * ‖D W‖ →
        ‖B W‖ ≤ c2 * ‖D W‖ →
        -2 * inner ℝ W (L W) ≤
          (1 / 8 : ℝ) * ‖D W‖ ^ 2 +
            16 * (c0 * c2) ^ 2 * δ ^ 2 * ‖W‖ ^ 2 := by
  let Hc : ℝ := 2 * c1 * c2
  let Gc : ℝ := c0 * c2
  let δ0 : ℝ := min (1 / (16 * (1 + Hc))) (1 / 4)
  have hHc0 : 0 ≤ Hc := by
    dsimp only [Hc]
    positivity
  have hGc0 : 0 ≤ Gc := by
    dsimp only [Gc]
    positivity
  have hden : 0 < 16 * (1 + Hc) := by
    positivity
  have hδ0 : 0 < δ0 := by
    dsimp only [δ0]
    exact lt_min (one_div_pos.mpr hden) (by norm_num)
  have hδ0half : δ0 < 1 / 2 := by
    dsimp only [δ0]
    exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ0, hδ0, hδ0half, ?_⟩
  intro δ L A B D W hδ0' hδcap hpair hA hB
  have hHdelta : Hc * δ ≤ 1 / 16 := by
    calc
      Hc * δ ≤ Hc * δ0 := mul_le_mul_of_nonneg_left hδcap hHc0
      _ ≤ Hc * (1 / (16 * (1 + Hc))) := by
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hHc0
      _ = Hc / (16 * (1 + Hc)) := by ring
      _ ≤ 1 / 16 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [hHc0]
  have hprod : ‖A W‖ * ‖B W‖ ≤
      Gc * δ * ‖W‖ * ‖D W‖ + (c1 * c2) * δ * ‖D W‖ ^ 2 := by
    calc
      ‖A W‖ * ‖B W‖ ≤
          (c0 * δ * ‖W‖ + c1 * δ * ‖D W‖) * (c2 * ‖D W‖) :=
        mul_le_mul hA hB (norm_nonneg _)
          (by positivity)
      _ = Gc * δ * ‖W‖ * ‖D W‖ + (c1 * c2) * δ * ‖D W‖ ^ 2 := by
        dsimp only [Gc]
        ring
  have hpair' : -2 * inner ℝ W (L W) ≤
      2 * Gc * δ * ‖W‖ * ‖D W‖ + Hc * δ * ‖D W‖ ^ 2 := by
    calc
      -2 * inner ℝ W (L W) ≤ 2 * ‖A W‖ * ‖B W‖ := hpair
      _ = 2 * (‖A W‖ * ‖B W‖) := by ring
      _ ≤ 2 * (Gc * δ * ‖W‖ * ‖D W‖ +
          (c1 * c2) * δ * ‖D W‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 by norm_num)
      _ = 2 * Gc * δ * ‖W‖ * ‖D W‖ + Hc * δ * ‖D W‖ ^ 2 := by
        dsimp only [Hc]
        ring
  have hcross : 2 * Gc * δ * ‖W‖ * ‖D W‖ ≤
      (1 / 16 : ℝ) * ‖D W‖ ^ 2 +
        16 * Gc ^ 2 * δ ^ 2 * ‖W‖ ^ 2 :=
    two_mul_le_sixteenth_sq_add_sixteen_sq Gc δ ‖W‖ ‖D W‖
  have hgrad : Hc * δ * ‖D W‖ ^ 2 ≤
      (1 / 16 : ℝ) * ‖D W‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hHdelta (sq_nonneg _)
  calc
    -2 * inner ℝ W (L W) ≤
        2 * Gc * δ * ‖W‖ * ‖D W‖ + Hc * δ * ‖D W‖ ^ 2 := hpair'
    _ ≤ ((1 / 16 : ℝ) * ‖D W‖ ^ 2 +
          16 * Gc ^ 2 * δ ^ 2 * ‖W‖ ^ 2) +
        (1 / 16 : ℝ) * ‖D W‖ ^ 2 := add_le_add hcross hgrad
    _ = (1 / 8 : ℝ) * ‖D W‖ ^ 2 +
        16 * (c0 * c2) ^ 2 * δ ^ 2 * ‖W‖ ^ 2 := by
      dsimp only [Gc]
      ring

end Calculus
end Analysis
end DifferentialGeometry
