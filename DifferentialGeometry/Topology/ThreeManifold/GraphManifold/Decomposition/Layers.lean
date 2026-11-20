module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Layers.Defs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem ofLayers_rimProduct_iff {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    {V : VertexLayer W} {H : EdgeLayer W} {circ : CircleRegion W} {O : PortLayer W E V}
    {S : SeamLayer W V circ} {F : FaceLayer W E V S O} {HE : HandleEndLayer W V H F}
    {K : RimChartLayer W H circ} {A : ArcLayer W H circ F HE K} {Cv : CoverLayer W V H circ}
    {Vt : VerticalLayer W H circ} {RR : RimRegionLayer W V H circ HE K}
    {Pr : ProtectionLayer W E H circ S K} :
    (ofLayers V H circ O S F HE K A Cv Vt RR Pr).RimProduct ↔
      ∀ h b, RimProductAt (K.rimChart h b) (H.handle h) b :=
  Iff.rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
