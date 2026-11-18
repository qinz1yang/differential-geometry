module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.PeripheralInjective
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

universe u

theorem injective_fundamentalGroup_map_inclusion_comp_boundaryMap (H : FiniteVolumeHyperbolicModel.{u})
    (T : HyperbolicTruncation H) (q : Fin T.count) (y : Topology.Torus) :
    Function.Injective (FundamentalGroup.map
      (T.inclusion.comp (T.boundary.boundaryMap q)) y) :=
  torus_injective (T.cusp q) (T.cuspMap q) (T.cuspEmbedding q).contMDiff
    (T.cuspEmbedding q).isEmbedding.injective (T.cuspIsometry q)
    (T.inclusion.comp (T.boundary.boundaryMap q))
    (fun x => (T.cusp_zero q x).symm) y

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
