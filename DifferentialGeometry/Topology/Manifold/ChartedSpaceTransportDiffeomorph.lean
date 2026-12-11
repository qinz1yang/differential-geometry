module

public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Manifold

variable {E F H H' M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]

noncomputable def diffeomorphChartedSpaceTransHomeomorph
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (e : H ≃ₜ H') (L : E ≃L[ℝ] F) (hcompat : ∀ y, J (e y) = L (I y))
    [ChartedSpace H M] [IsManifold I ∞ M] :
    let _ : ChartedSpace H' M := chartedSpaceTransHomeomorph (M := M) e
    let _ : IsManifold J ∞ M := isManifold_transHomeomorph (M := M) I J e L hcompat
    M ≃ₘ⟮J, I⟯ M := by
  let _ : ChartedSpace H' M := chartedSpaceTransHomeomorph (M := M) e
  let _ : IsManifold J ∞ M := isManifold_transHomeomorph (M := M) I J e L hcompat
  refine ⟨Equiv.refl M, ?_, ?_⟩
  · change ContMDiff J I ∞ (id : M → M)
    exact (contMDiff_chartedSpaceTransHomeomorph_iff I J e L hcompat (I₀ := J) (f := id)).mp
      contMDiff_id
  · change ContMDiff I J ∞ (id : M → M)
    exact (contMDiff_chartedSpaceTransHomeomorph_iff I J e L hcompat (I₀ := I) (f := id)).mpr
      contMDiff_id

end DifferentialGeometry.Manifold
