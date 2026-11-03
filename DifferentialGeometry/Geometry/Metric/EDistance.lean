module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold
open scoped Manifold ENNReal Topology

namespace DifferentialGeometry

theorem riemannianEDist_congr_enorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {A B : ∀ x : M, ENorm (TangentSpace I x)} {x y : M}
    (h : ∀ (x : M) (v : TangentSpace I x),
      @enorm (TangentSpace I x) (A x) v = @enorm (TangentSpace I x) (B x) v) :
    @Manifold.riemannianEDist E _ _ H _ I M _ _ A x y =
      @Manifold.riemannianEDist E _ _ H _ I M _ _ B x y := by
  rw [Manifold.riemannianEDist_def, Manifold.riemannianEDist_def]
  apply iInf_congr
  intro γ
  apply iInf_congr
  intro hγ
  apply lintegral_congr
  intro s
  exact h (γ s) (mfderiv% γ s 1)

end DifferentialGeometry

end
