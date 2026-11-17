module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.InverseSmooth
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Lift
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridges
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PieceFold

variable {W : CompactCarrier.{u}} (P : PieceFold W)

theorem isClosedEmbedding_map (hinj : Injective P.map) :
    _root_.Topology.IsClosedEmbedding P.map :=
  P.continuous_map.isClosedEmbedding hinj

theorem exists_lift_of_injective (hinj : Injective P.map)
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {K : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (c : PartialDiffeomorph K W.model X W.Carrier ∞) (hc : c.target ⊆ range P.map) :
    ∃ c' : PartialDiffeomorph K (𝓡∂ 3) X P.Piece ∞,
      c'.source = c.source ∧ c'.target = P.map ⁻¹' c.target ∧
      ∀ p, p ∈ c.source → P.map (c' p) = c p := by
  classical
  let g : W.Carrier → P.Piece := Function.invFun P.map
  have hmg : ∀ y ∈ c.target, P.map (g y) = y := fun y hy => Function.invFun_eq (hc hy)
  have hgm : ∀ q, g (P.map q) = q := fun q => Function.leftInverse_invFun hinj q
  have hgc : ContinuousOn g c.target := by
    rw [(P.isClosedEmbedding_map hinj).isInducing.continuousOn_iff]
    exact continuousOn_id.congr fun y hy => hmg y hy
  have hgs : ContMDiffOn W.model (𝓡∂ 3) ∞ g c.target :=
    DifferentialGeometry.Topology.Manifold.SmoothApproximation.contMDiffOn_of_leftInverse_of_bijective_mfderiv
      (f := P.map) (g := g) (A := P.map ⁻¹' c.target) (B := c.target)
      (c.open_target.preimage P.continuous_map) c.open_target
      (P.smooth.contMDiffOn.mono (subset_univ _))
      (by intro q hq; exact hq)
      (by intro y hy; change P.map (g y) ∈ c.target; rw [hmg y hy]; exact hy)
      hmg (fun x _ => hgm x) hgc (fun q _ => P.mfderiv_bijective q)
  obtain ⟨c', hs, ht, hv⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_lift_of_injective
      (f := P.map) (c := c) (g := g) P.continuous_map
      (P.smooth.contMDiffOn.mono (subset_univ _)) hgs hmg hgm
  exact ⟨c', hs, ht, hv⟩
theorem exists_halfCollarLift_of_injective (hinj : Injective P.map)
    (c : PartialDiffeomorph halfCollarModel W.model (Torus × EuclideanHalfSpace 1) W.Carrier ∞)
    (hcs : c.source = halfCollarSource) (hc : c.target ⊆ range P.map) :
    ∃ c' : PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) P.Piece ∞,
      c'.source = halfCollarSource ∧ c'.target = P.map ⁻¹' c.target ∧
      ∀ p, p ∈ halfCollarSource → P.map (c' p) = c p := by
  obtain ⟨c', hs, ht, hv⟩ := P.exists_lift_of_injective hinj c hc
  exact ⟨c', hs.trans hcs, ht, fun p hp => hv p (hcs ▸ hp)⟩

end PieceFold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
