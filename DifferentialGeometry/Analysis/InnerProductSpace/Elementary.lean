module

public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem abs_inner_add_sub_le (g : SmoothRiemannianMetric I M) (x : M) (X Y : TangentSpace I x)
    {ε : ℝ} (hε : 0 < ε) :
    |g.inner x (X + Y) (X + Y) - g.inner x Y Y| ≤
      (1 + 1 / ε) * g.inner x X X + ε * g.inner x Y Y := by
  have hnn : ∀ v : TangentSpace I x, 0 ≤ g.inner x v v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (g.pos x v hv).le
  have hexp : g.inner x (X + Y) (X + Y) - g.inner x Y Y = g.inner x X X + 2 * g.inner x X Y := by
    simp only [map_add, add_apply]
    rw [g.symm x Y X]; ring
  rw [hexp]
  have hcs := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt (I := I) g x X Y
  set a := Real.sqrt (g.inner x X X)
  set b := Real.sqrt (g.inner x Y Y)
  have ha2 : a ^ 2 = g.inner x X X := Real.sq_sqrt (hnn X)
  have hb2 : b ^ 2 = g.inner x Y Y := Real.sq_sqrt (hnn Y)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hyoung : 2 * (a * b) ≤ a ^ 2 / ε + ε * b ^ 2 := by
    rw [div_add' _ _ _ hε.ne', le_div_iff₀ hε]
    nlinarith only [sq_nonneg (a - ε * b)]
  have hXX := hnn X
  rw [abs_le]
  constructor
  · have hcsl := (abs_le.1 hcs).1
    have h1 : 1 / ε * g.inner x X X = a ^ 2 / ε := by rw [ha2]; ring
    nlinarith only [hcsl, h1, hyoung, ha2, hb2, ha0, hb0, hXX, hε]
  · have hcsu := (abs_le.1 hcs).2
    have h1 : 1 / ε * g.inner x X X = a ^ 2 / ε := by rw [ha2]; ring
    nlinarith only [hcsu, h1, hyoung, ha2, hb2, ha0, hb0, hXX, hε]


theorem norm_cos_smul_add_sin_smul (a b : ℝ) :
    ‖a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) +
      b • EuclideanSpace.single 1 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

end DifferentialGeometry.Analysis
