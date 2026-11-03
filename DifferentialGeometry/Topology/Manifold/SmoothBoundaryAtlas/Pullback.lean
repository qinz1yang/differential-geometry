module

public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section
open Function Manifold Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

namespace SmoothBoundaryAtlas

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace X] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {n : ℕ} [NeZero n]
  (U : TopologicalSpace.Opens X) (L : Set M) (h : U ≃ₜ L)
  (C : SmoothBoundaryAtlas I n L) (q : U)

def pullbackChart : _root_.OpenPartialHomeomorph X (EuclideanHalfSpace n) :=
  (h.transOpenPartialHomeomorph (C.chart (h q))).lift_openEmbedding
    U.isOpen.isOpenEmbedding_subtypeVal

theorem pullbackChart_mem : (q : X) ∈ (pullbackChart U L h C q).source := by
  refine ⟨q, ?_, rfl⟩
  exact C.mem_source (h q)

variable (f : X → M) (hf : ∀ z : U, (h z).val = f z.val)

include hf in
theorem pullbackChart_source (x : X) (hx : x ∈ (pullbackChart U L h C q).source) :
    f x ∈ (C.ambientChart (h q)).source := by
  obtain ⟨z, hz, rfl⟩ := hx
  change (h z).val ∈ (C.ambientChart (h q)).source at hz
  rwa [hf z] at hz

include hf in
theorem pullbackChart_forward (x : X) (hx : x ∈ (pullbackChart U L h C q).source) :
    (pullbackChart U L h C q x).val = C.ambientChart (h q) (f x) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [pullbackChart, _root_.OpenPartialHomeomorph.lift_openEmbedding_apply]
  change ((C.chart (h q)) (h z)).val = C.ambientChart (h q) (f z.val)
  have hh : ((C.chart (h q)) (h z)).val = C.ambientChart (h q) (h z).val :=
    OpenPartialHomeomorph.restrictSubtypes_apply
      (C.ambientChart (h q)).toOpenPartialHomeomorph L
      {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} (h q) (0 : EuclideanHalfSpace n)
      (C.mem_iff (h q)) (h z) hz
  exact hh.trans (congrArg (C.ambientChart (h q)) (hf z))

theorem pullbackChart_target (y : EuclideanHalfSpace n)
    (hy : y ∈ (pullbackChart U L h C q).target) :
    y.val ∈ (C.ambientChart (h q)).target := hy

include hf in
theorem pullbackChart_back (y : EuclideanHalfSpace n)
    (hy : y ∈ (pullbackChart U L h C q).target) :
    f ((pullbackChart U L h C q).symm y) = (C.ambientChart (h q)).symm y.val := by
  change f (h.symm ((C.chart (h q)).symm y)).val = _
  rw [← hf, h.apply_symm_apply]
  exact OpenPartialHomeomorph.restrictSubtypes_symm_apply
    (C.ambientChart (h q)).toOpenPartialHomeomorph L
    {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} (h q) (0 : EuclideanHalfSpace n)
    (C.mem_iff (h q)) y hy

end SmoothBoundaryAtlas

end DifferentialGeometry.Topology
