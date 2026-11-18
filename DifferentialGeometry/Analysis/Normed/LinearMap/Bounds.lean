module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem abs_apply_le_of_surjective_comparison_of_weight
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (hT : Function.Surjective T) {C c : ℝ}
    {n : V → ℝ} {m : W → ℝ}
    (hC : ∀ v, n v ≤ C * m (T v)) (hc : 0 ≤ c)
    (L : W →L[ℝ] ℝ) (hL : ∀ v, |L (T v)| ≤ c * n v) (u : W) :
    |L u| ≤ c * C * m u := by
  obtain ⟨v, rfl⟩ := hT u
  calc
    |L (T v)| ≤ c * n v := hL v
    _ ≤ c * (C * m (T v)) := mul_le_mul_of_nonneg_left (hC v) hc
    _ = c * C * m (T v) := by ring

theorem abs_apply_le_of_surjective_comparison
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (hT : Function.Surjective T) {C c : ℝ}
    (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) (hc : 0 ≤ c)
    (L : W →L[ℝ] ℝ) (hL : ∀ v, |L (T v)| ≤ c * ‖v‖) (u : W) :
    |L u| ≤ c * C * ‖u‖ :=
  abs_apply_le_of_surjective_comparison_of_weight T hT hC hc L hL u

theorem abs_bilinear_le_of_surjective_comparison_of_weight
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (hT : Function.Surjective T) {C c : ℝ}
    {n : V → ℝ} {m : W → ℝ}
    (hC : ∀ v, n v ≤ C * m (T v)) (hn : ∀ v, 0 ≤ n v)
    (hc : 0 ≤ c) (B : W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ v w, |B (T v) (T w)| ≤ c * n v * n w) (u w : W) :
    |B u w| ≤ c * C ^ 2 * m u * m w := by
  obtain ⟨v, rfl⟩ := hT u
  obtain ⟨v', rfl⟩ := hT w
  have hCv : 0 ≤ C * m (T v) := le_trans (hn v) (hC v)
  have hCw : 0 ≤ C * m (T v') := le_trans (hn v') (hC v')
  have hnn : n v * n v' ≤ (C * m (T v)) * (C * m (T v')) :=
    mul_le_mul (hC v) (hC v') (hn v') hCv
  calc
    |B (T v) (T v')| ≤ c * n v * n v' := hB v v'
    _ = c * (n v * n v') := by ring
    _ ≤ c * ((C * m (T v)) * (C * m (T v'))) :=
      mul_le_mul_of_nonneg_left hnn hc
    _ = c * C ^ 2 * m (T v) * m (T v') := by ring

theorem abs_bilinear_le_of_surjective_comparison
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (hT : Function.Surjective T) {C c : ℝ}
    (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) (hc : 0 ≤ c)
    (B : W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ v w, |B (T v) (T w)| ≤ c * ‖v‖ * ‖w‖) (u w : W) :
    |B u w| ≤ c * C ^ 2 * ‖u‖ * ‖w‖ :=
  abs_bilinear_le_of_surjective_comparison_of_weight T hT hC
    (fun _ => norm_nonneg _) hc B hB u w


theorem norm_sub_sub_lt_of_affine {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) {s E : ℝ} {a a' c : G} {u u' : F}
    (h : ‖s • a - A u - c‖ < E) (h' : ‖s • a' - A u' - c‖ < E) :
    ‖s • (a - a') - A (u - u')‖ < 2 * E := by
  have heq : s • (a - a') - A (u - u') = (s • a - A u - c) - (s • a' - A u' - c) := by
    rw [smul_sub, map_sub]
    abel
  rw [heq]
  calc ‖(s • a - A u - c) - (s • a' - A u' - c)‖ ≤ ‖s • a - A u - c‖ + ‖s • a' - A u' - c‖ :=
        norm_sub_le _ _
    _ < E + E := add_lt_add h h'
    _ = 2 * E := by ring

end DifferentialGeometry.Analysis
