module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeReduction

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}

noncomputable def canonicalComparisonSupport
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier) : G.ComparisonSupport c :=
  letI : SimplyConnectedSpace (G.Parent c).Carrier := hSC (G.transition.childParent c)
  Classical.choice (G.rfs_comparison_support c)

namespace ComparisonSupport

theorem rfs_collapse_degree_of_canonicalComparisonSupport
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (a : Topology.IntegralHomology (G.Parent c).Carrier 3) (b : Topology.IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ}
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (hmap : Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a
      = k • b)
    (hgen : ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a)
        = 1)
    (hk : 0 < k) :
    (G.canonicalComparisonSupport hSC c).LocalTerminalLengthControl
        (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap ∧
    (∀ x ∉ (G.canonicalComparisonSupport hSC c).support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap y =
        (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a = b ∧
    Function.Surjective (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap :=
  rfs_collapse_degree_of_localTerminalEDistComparison
    (G.canonicalComparisonSupport hSC) a b hcollapse hmap hgen hk

theorem canonicalComparisonSupport_map_eq
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (a : Topology.IntegralHomology (G.Parent c).Carrier 3) (b : Topology.IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ}
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (hmap : Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a
      = k • b)
    (hgen : ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a)
        = 1)
    (hk : 0 < k) :
    Topology.integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a = b :=
  (rfs_collapse_degree_of_canonicalComparisonSupport hSC c a b hcollapse hmap hgen hk).2.2.2.1

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
