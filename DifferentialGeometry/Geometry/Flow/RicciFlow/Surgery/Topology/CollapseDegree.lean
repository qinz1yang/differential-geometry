module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
public import DifferentialGeometry.Topology.Homology.SquareBoundaryDegree
public import DifferentialGeometry.Topology.Homology.InfiniteCyclicDegree

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

theorem exists_linearMap_eq_one_integralLiftedSphereGenerator :
    ∃ φ : integralSingularHomology 3 (liftedHomotopySphere.{u} 2) →ₗ[ℤ] ℤ,
      φ (integralLiftedSphereGenerator.{u} 2) = 1 :=
  (isSphereHomologyGenerator_iff_exists_functional 2
    (integralLiftedSphereGenerator.{u} 2)).mp (integralLiftedSphereGenerator_isGenerator 2)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord

namespace ComparisonSupport

variable (K : G.ComparisonSupport c)

def LocalTerminalDistanceControl
    (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) : Prop :=
  ∀ x ∈ K.support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    (∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf (H.event i).outputMetric (f y).1 (f z).1 ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩)

theorem rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl
    (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap := by
  intro x hx
  obtain ⟨U, hU, hterm, hdist⟩ := hlip x hx
  refine ⟨U, hU, hterm, hdist, ?_⟩
  intro γ hparent a b hab hγ hγU hlen
  unfold Geometry.Metric.CurveVariation.riemannianCurveLength
  refine iSup_le fun p => ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_iSup (fun q : ℕ ×
    {u : ℕ → ℝ // Monotone u ∧ ∀ j, u j ∈ Icc a b} =>
      ∑ j ∈ Finset.range q.1, riemannianEDistOf (H.event i).terminal.metric
        (γ (q.2.1 (j + 1))) (γ (q.2.1 j))) p)
  exact hdist _ (hγU _ (p.2.2.2 (k + 1))) _ (hγU _ (p.2.2.2 k))
    (γ (p.2.1 (k + 1))).2 (γ (p.2.1 k)).2

theorem rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator
    (a : Topology.IntegralHomology (G.Parent c).Carrier 3) (b : Topology.IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ} (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap)
    (hmap : Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = k • b)
    (hgen : ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.integralHomologyMap 3 K.canonicalWholeParentMap a) = 1)
    (hk : 0 < k) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = b ∧
    Function.Surjective K.canonicalWholeParentMap := by
  have hclass : Topology.integralHomologyMap 3 K.canonicalWholeParentMap a = b := by
    have hone : k = 1 :=
      DifferentialGeometry.Topology.eq_one_of_exists_linearMap_eq_one_of_eq_zsmul_of_pos
        hgen hmap hk
    rw [hmap, hone, one_smul]
  exact ⟨K.rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl hlip,
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    fun x => K.rfs_whole_parent_map_childCore x, hclass,
    K.rfs_whole_parent_map_surjective_of_cover K.rfs_collapse_cover⟩

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
