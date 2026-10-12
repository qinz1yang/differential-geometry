import
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.SolidTorusRowsSTR

/-!
# S-SOLIDTORUS4 (suffix `_STR`), G5 consumer

What a consumer of the rows and cover facts reads: the slim family is empty, the edge bundle of the
rows has one interval component, the ball and cusp are separated, and every point of the solid
torus is in the ball, in the cusp, or in the region `{u ≤ κ, h ≤ -1/4}` (the cover of FDC04).
-/

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint GC.GraphManifold

namespace GC.GraphManifold.Assembly.FC39P0.SolidTorusSTR

open GC.GraphManifold.Assembly.FC39P0.SolidTorusSTI GC.GraphManifold.Assembly.FC39P0

/-- The slim family of the rows is empty. -/
theorem rows_slim_count_STR : rows_STR.slimPieces.count = 0 := rfl

/-- The edge bundle of the rows has exactly one interval component and no circle component. -/
theorem rows_edge_components_STR :
    rows_STR.edgeModels.intervalCount = 1 ∧ rows_STR.edgeModels.circleCount = 0 :=
  ⟨rfl, rfl⟩

/-- **The cover read pointwise**: every point of the solid torus is in the ball `{u ≥ κ}`, in the
cusp `{h ≥ -1/4}`, or in `{u ≤ κ, h ≤ -1/4}`. -/
theorem cover_pointwise_STR (p : Wc.Carrier) :
    4 / 5 ≤ uW_STR p ∨ -(1 / 4 : ℝ) ≤ X135Radial.height p ∨
      (uW_STR p ≤ 4 / 5 ∧ X135Radial.height p ≤ -(1 / 4 : ℝ)) := by
  rcases le_total (4 / 5 : ℝ) (uW_STR p) with hu | hu
  · exact Or.inl hu
  · rcases le_total (-(1 / 4 : ℝ)) (X135Radial.height p) with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨hu, hh⟩)

end GC.GraphManifold.Assembly.FC39P0.SolidTorusSTR
