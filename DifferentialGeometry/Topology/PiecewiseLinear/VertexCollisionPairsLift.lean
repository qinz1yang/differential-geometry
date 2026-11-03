module

public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry.Geometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertexCollisionPairs_lift_subset_of_comp {M M' : Type*}
    (T : Geometry.SimplicialComplex ℝ E) [Finite T.faces] {φ : E → M} {φ' : E → M'}
    (pr : M' → M) (hcomp : pr ∘ φ' = φ) :
    vertexCollisionPairs T φ' ⊆ vertexCollisionPairs T φ := by
  intro s hs
  rw [mem_vertexCollisionPairs] at hs ⊢
  refine ⟨hs.1, hs.2.1, fun hinj => hs.2.2 ?_⟩
  rw [← hcomp] at hinj
  exact hinj.of_comp

theorem vertexCollisionPairs_lift_subset {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊆
      vertexCollisionPairs T (diskExtension f ∘ α) := by
  refine vertexCollisionPairs_lift_subset_of_comp T pr ?_
  funext z
  simp only [Function.comp_apply, diskExtension, hlift]

theorem vertexCollisionPairs_lift_card_le {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) :
    (vertexCollisionPairs T (diskExtension f' ∘ α)).card ≤
      (vertexCollisionPairs T (diskExtension f ∘ α)).card :=
  Finset.card_le_card (vertexCollisionPairs_lift_subset T α pr hlift)

end DifferentialGeometry.Topology.PiecewiseLinear
