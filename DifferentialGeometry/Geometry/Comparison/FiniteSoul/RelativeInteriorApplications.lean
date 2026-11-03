module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeInteriorSpec

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem isClosed_relBoundaryOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) :
    IsClosed (relBoundaryOfOrder I (r : ℕ∞ω) C) := by
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_inter_eq_maxSliceLocusOfOrder g hr hnorm hconv
  have heq : relBoundaryOfOrder I (r : ℕ∞ω) C = C ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hxC, hxN⟩
      refine ⟨hxC, fun hxO => hxN ?_⟩
      rw [← hCO]
      exact ⟨hxC, hxO⟩
    · rintro ⟨hxC, hxO⟩
      refine ⟨hxC, fun hxN => hxO ?_⟩
      rw [← hCO] at hxN
      exact hxN.2
  rw [heq]
  exact hCcl.inter hO.isClosed_compl

theorem closure_maxSliceLocusOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCne : C.Nonempty) (hconv : IsTotallyConvexFinite g C) :
    closure (maxSliceLocusOfOrder I (r : ℕ∞ω) C) = closure C :=
  Subset.antisymm (closure_mono maxSliceLocusOfOrder_subset)
    (closure_minimal (subset_closure_maxSliceLocusOfOrder g hr hnorm hCne hconv) isClosed_closure)

theorem maxSliceDimOfOrder_eq_finrank_iff
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCne : C.Nonempty) (hconv : IsTotallyConvexFinite g C) :
    maxSliceDimOfOrder I (r : ℕ∞ω) C = Module.finrank ℝ E ↔ (interior C).Nonempty := by
  constructor
  · intro hd
    rw [← maxSliceLocusOfOrder_eq_interior g hr hnorm hconv hd]
    exact maxSliceLocusOfOrder_nonempty hCne
  · intro hint
    exact le_antisymm (maxSliceDimOfOrder_le C)
      (le_maxSliceDimOfOrder ⟨interior C, hint, interior_subset,
        IsEmbeddedSliceOfOrder.of_isOpen isOpen_interior⟩)

end DifferentialGeometry.Geometry.FiniteSoul
