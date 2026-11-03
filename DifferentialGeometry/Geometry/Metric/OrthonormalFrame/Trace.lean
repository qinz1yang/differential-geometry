module

public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Metric

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem orthoFrame_expand (g : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (u : TangentSpace I x) :
    u = ∑ i : Fin (Module.finrank ℝ E), g.inner x u (B i) • B i := by
  classical
  set c : Fin (Module.finrank ℝ E) → ℝ := fun i => g.inner x u (B i) with hc
  set S : TangentSpace I x := ∑ i, c i • B i with hS
  have hsecond : ∀ w : TangentSpace I x,
      g.inner x w S = ∑ i, c i * g.inner x w (B i) := by
    intro w
    rw [hS, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hfirst : ∀ w : TangentSpace I x,
      g.inner x S w = ∑ i, c i * g.inner x (B i) w := by
    intro w
    rw [hS, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_apply, smul_eq_mul]
  have huu : g.inner x u u = ∑ i, c i * c i := by
    rw [g_inner_eq_orthonormal_parseval_sum (I := I) g x u u B hB]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; rw [g.symm x (B i) u]
  have huS : g.inner x u S = ∑ i, c i * c i := by
    rw [hsecond u]
  have hSu : g.inner x S u = ∑ i, c i * c i := by
    rw [hfirst u]
    exact Finset.sum_congr rfl fun i _ => by rw [g.symm x (B i) u]
  have hBS : ∀ i, g.inner x (B i) S = c i := by
    intro i
    rw [hsecond (B i)]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hB i j]; split_ifs <;> simp :
      ∀ j ∈ Finset.univ, c j * g.inner x (B i) (B j) =
        if i = j then c j else 0)]
    simp
  have hSS : g.inner x S S = ∑ i, c i * c i := by
    rw [hfirst S]
    exact Finset.sum_congr rfl fun i _ => by rw [hBS i]
  have hlin : ∀ w : TangentSpace I x,
      g.inner x (u - S) w = g.inner x u w - g.inner x S w := by
    intro w
    rw [map_sub (g.inner x) u S, sub_apply]
  have hzero : g.inner x (u - S) (u - S) = 0 := by
    rw [map_sub (g.inner x (u - S)) u S, hlin u, hlin S, huu, huS, hSu, hSS]
    ring
  by_contra hne
  have hsub : u - S ≠ 0 := sub_ne_zero.mpr hne
  have := g.pos x (u - S) hsub
  rw [hzero] at this
  exact lt_irrefl 0 this

theorem sum_symm_bilinear_skew_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ∀ u w : TangentSpace I x, A u w = A w u)
    {B D : Fin (Module.finrank ℝ E) → TangentSpace I x}
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hskew : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (D i) (B j) = - g.inner x (D j) (B i)) :
    ∑ i : Fin (Module.finrank ℝ E), A (D i) (B i) = 0 := by
  classical
  have hexp : ∑ i : Fin (Module.finrank ℝ E), A (D i) (B i)
      = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          g.inner x (D i) (B j) • A (B j) (B i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [orthoFrame_expand (I := I) g x B hB (D i)]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smul_apply]
  have hflip : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        g.inner x (D i) (B j) • A (B j) (B i))
      = - ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          g.inner x (D i) (B j) • A (B j) (B i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          g.inner x (D b) (B a) • A (B a) (B b))
        = ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            (- g.inner x (D a) (B b)) • A (B b) (B a) from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hskew b a, hA (B a) (B b)]]
    simp only [neg_smul, Finset.sum_neg_distrib]
  rw [hexp]
  have h2 : (2 : ℝ) • (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g.inner x (D i) (B j) • A (B j) (B i)) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hflip]
    exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h (by norm_num)
  · exact h

end Metric
end Geometry
end DifferentialGeometry
