module

public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isOpen_halfCollarSource : IsOpen halfCollarSource :=
  isOpen_lt ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const

theorem contMDiff_halfCollar_negCoord :
    ContMDiff halfCollarModel signedCollarModel ∞
      (fun q : Torus × EuclideanHalfSpace 1 => (q.1, -q.2.val 0)) :=
  contMDiff_fst.prodMk (Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd).neg

theorem mfderiv_signedCollarModel_snd_ne_zero (p : Torus × ℝ) :
    mfderiv signedCollarModel 𝓘(ℝ, ℝ) (Prod.snd : Torus × ℝ → ℝ) p ≠ 0 := by
  rw [mfderiv_snd]
  intro h
  have := congrArg (fun L => L ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
    (1 : ℝ))) h
  change (1 : ℝ) = 0 at this
  exact one_ne_zero this

end DifferentialGeometry.Topology.ThreeManifold
