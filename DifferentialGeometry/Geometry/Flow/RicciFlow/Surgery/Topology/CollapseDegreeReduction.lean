module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeInputs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord

namespace ComparisonSupport

theorem rfs_collapse_degree_of_localTerminalEDistComparison
    (Kc : (c' : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c')
    (a : Topology.IntegralHomology (G.Parent c).Carrier 3) (b : Topology.IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ} (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hmap : Topology.integralHomologyMap 3 (Kc c).canonicalWholeParentMap a = k • b)
    (hgen : ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.integralHomologyMap 3 (Kc c).canonicalWholeParentMap a) = 1)
    (hk : 0 < k) :
    (Kc c).LocalTerminalLengthControl (Kc c).canonicalWholeParentMap ∧
    (∀ x ∉ (Kc c).support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      (Kc c).canonicalWholeParentMap y = (Kc c).canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      (Kc c).canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 (Kc c).canonicalWholeParentMap a = b ∧
    Function.Surjective (Kc c).canonicalWholeParentMap :=
  (Kc c).rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator a b
    (localTerminalDistanceControl_of_localTerminalEDistComparison Kc hcollapse) hmap hgen hk

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
