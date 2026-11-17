module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparisonFromInputs
public import DifferentialGeometry.Topology.Homology.InfiniteCyclicDegree
public import DifferentialGeometry.Analysis.LinearAlgebra.LinearFunctional

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}

namespace GeometricCutoffRecord.ComparisonSupport

def CollapseDegreeLipschitzInput {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  ∀ (y z : (G.Parent c).Carrier),
    ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
    ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
    riemannianEDistOf (H.event i).outputMetric (K.canonicalWholeParentMap y).1
      (K.canonicalWholeParentMap z).1 ≤
    riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩

def CollapseDegreeClassInput {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  Topology.integralHomologyMap 3 K.canonicalWholeParentMap (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
    Topology.ThreeManifold.fundamentalClass (G.Child c).orientation

def ClassDegreeData {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  CollapseDegreeClassInput K ∧
    ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.ThreeManifold.fundamentalClass (G.Child c).orientation) = 1

theorem classDegreeData_iff_multiplierForm {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) :
    ClassDegreeData K ↔
      ∃ (k : ℤ) (φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ),
        Topology.integralHomologyMap 3 K.canonicalWholeParentMap
            (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
          k • Topology.ThreeManifold.fundamentalClass (G.Child c).orientation ∧
        0 < k ∧
        φ (Topology.integralHomologyMap 3 K.canonicalWholeParentMap
          (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation)) = 1 := by
  constructor
  · rintro ⟨hclass, φ, hφ⟩
    have hc : Topology.integralHomologyMap 3 K.canonicalWholeParentMap
        (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
        Topology.ThreeManifold.fundamentalClass (G.Child c).orientation := hclass
    exact ⟨1, φ, by rw [hc, one_zsmul], one_pos, by rw [hc, hφ]⟩
  · rintro ⟨k, φ, hmul, hk, hφ⟩
    obtain ⟨hxy, φ', hφ'⟩ :=
      DifferentialGeometry.Analysis.LinearAlgebra.eq_of_pos_zsmul_and_linearMap_eq_one
        (A := Topology.IntegralHomology (G.Child c).Carrier 3) ⟨k, φ, hmul, hk, hφ⟩
    exact ⟨hxy, φ', hφ'⟩

theorem rfs_collapse_degree_of_namedInputs {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c)
    (hlip : CollapseDegreeLipschitzInput K) (hclass : CollapseDegreeClassInput K) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 K.canonicalWholeParentMap
      (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
      Topology.ThreeManifold.fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap :=
  K.rfs_collapse_degree_of_lipschitz_and_degree hlip hclass

end GeometricCutoffRecord.ComparisonSupport

namespace GeometricCutoffRecord

theorem nonempty_childComparisonInputs_of_classDegreeData
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (t : ℝ) (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ) (hscale : ∀ s ∈ Ioo t (H.time i.succ), 1 ≤ scale s)
    (htend : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hconv : G.LocalTerminalParentEDistComparison Kc t scale)
    (hclass : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hgen : ∀ c, ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.ThreeManifold.fundamentalClass (G.Child c).orientation) = 1) :
    Nonempty (G.ChildComparisonInputs
      (fun c => Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation)
      (fun c => Topology.ThreeManifold.fundamentalClass (G.Child c).orientation)) :=
  ⟨{ Kc := Kc
     collapse := hcollapse
     convergenceTime := t
     convergenceTime_mem := ht
     scale := scale
     scale_one := hscale
     scale_tendsto := htend
     convergence := hconv
     multiplier := fun _ => 1
     map_eq := fun c => by
       have hc : Topology.integralHomologyMap 3 (Kc c).canonicalWholeParentMap
           (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
           Topology.ThreeManifold.fundamentalClass (G.Child c).orientation := hclass c
       rw [hc, one_zsmul]
     generator := fun c => by
       refine ⟨(hgen c).choose, ?_⟩
       have hc : Topology.integralHomologyMap 3 (Kc c).canonicalWholeParentMap
           (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
           Topology.ThreeManifold.fundamentalClass (G.Child c).orientation := hclass c
       rw [hc]
       exact (hgen c).choose_spec
     positive := fun _ => one_pos }⟩

theorem rfs_child_comparison_of_classDegreeData
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (t : ℝ) (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ) (hscale : ∀ s ∈ Ioo t (H.time i.succ), 1 ≤ scale s)
    (htend : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hconv : G.LocalTerminalParentEDistComparison Kc t scale)
    (hclass : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hgen : ∀ c, ∃ φ : Topology.IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (Topology.ThreeManifold.fundamentalClass (G.Child c).orientation) = 1) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier),
    (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
    (∀ c, Topology.integralHomologyMap 3 (f c) (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
      Topology.ThreeManifold.fundamentalClass (G.Child c).orientation) ∧
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_nonempty_data
    (nonempty_childComparisonInputs_of_classDegreeData Kc hcollapse t ht scale hscale htend
      hconv hclass hgen)

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
