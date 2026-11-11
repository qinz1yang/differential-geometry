module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalErrorCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem orthogonalProjectionOnto_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : Submodule ℝ H) [L.HasOrthogonalProjection] (x : H) (t : L)
    (n : Lᗮ) :
    L.orthogonalProjectionOnto (x + orthogonalCoordinateSum L (t, n) - x) = t := by
  rw [add_sub_cancel_left]
  apply Subtype.ext
  change L.starProjection ((t : H) + (n : H)) = (t : H)
  exact Submodule.eq_starProjection_of_mem_orthogonal' t.2 n.2 rfl

end DifferentialGeometry.Analysis
