module

public import DifferentialGeometry.Analysis.Estimates.UniformScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncestryCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildTerminalDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseFundamentalClass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ComparisonDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCompactComparison
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Restriction
public import DifferentialGeometry.Topology.LoopSpace.FreeLoopClass
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Homotopy.HomotopyGroup
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

section

set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem exists_compact_neighborhood_comparison_supports
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      ∀ c (x : (G.Parent c).Carrier) (hx : x ∈ (Kc c).support.region),
        (⟨x.1, (Kc c).support_terminal x hx⟩ :
          (H.event i).incoming.terminalRegularOpen) ∈ interior K := by
  let : SecondCountableTopology (H.stage i.castSucc).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage i.castSucc).Carrier
  let : LocallyCompactSpace (H.event i).incoming.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.event i).incoming.terminalRegularOpen
  let : LocallyConnectedSpace (H.stage i.succ).Carrier :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage i.succ).Carrier
  let S : ConnectedComponents (H.stage i.succ).Carrier →
      Set (H.event i).incoming.terminalRegularOpen := fun c =>
    (fun x : (Kc c).support.region =>
      (⟨x.1.1, (Kc c).support_terminal x.1 x.2⟩ :
        (H.event i).incoming.terminalRegularOpen)) '' univ
  have hcompact : ∀ c, IsCompact (S c) := by
    intro c
    let : CompactSpace (Kc c).support.region :=
      isCompact_iff_compactSpace.mp (Kc c).support.compact
    let f : (Kc c).support.region → (H.event i).incoming.terminalRegularOpen :=
      fun x => ⟨x.1.1, (Kc c).support_terminal x.1 x.2⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    exact isCompact_univ.image hf
  obtain ⟨K, hK, hSK, _⟩ := exists_compact_between (isCompact_iUnion hcompact)
    isOpen_univ (subset_univ _)
  refine ⟨K, hK, ?_⟩
  intro c x hx
  exact hSK (mem_iUnion.mpr ⟨c, ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩)

theorem exists_comparison_support_neighborhood_quad_bound
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ c (x : (G.Parent c).Carrier), x ∈ (Kc c).support.region →
        ∃ U ∈ 𝓝 x,
          (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
          ∀ t ∈ Ioo d (H.time i.succ), ∀ y ∈ U,
            ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
            ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (⟨y.1, hy⟩ : (H.event i).incoming.terminalRegularOpen),
              (H.event i).terminal.metric.inner ⟨y.1, hy⟩ v v ≤ (1 + ε) *
                (((H.event i).incoming.flow.metric t).restrictOpen
                  (H.event i).incoming.terminalRegularOpen).inner ⟨y.1, hy⟩ v v := by
  obtain ⟨K, hK, hsupport⟩ := G.exists_compact_neighborhood_comparison_supports Kc
  obtain ⟨d, hd, hbound⟩ := (H.event i).terminal.exists_compact_quad_bound hK hε
  refine ⟨d, hd, ?_⟩
  intro c x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U, hU.mem_nhds hxU, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, hz⟩ := hy
    exact hz ▸ z.2
  · intro t ht y hy hy' v
    obtain ⟨z, hzK, hz⟩ := hy
    have hyK : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) ∈ K := by
      have hyz : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) = z :=
        Subtype.ext hz.symm
      exact hyz ▸ interior_subset hzK
    exact hbound t ht ⟨y.1, hy'⟩ hyK v

theorem exists_compact_comparison_support_quad_modulus
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      (∀ c (x : (G.Parent c).Carrier) (hx : x ∈ (Kc c).support.region),
        (⟨x.1, (Kc c).support_terminal x hx⟩ :
          (H.event i).incoming.terminalRegularOpen) ∈ interior K) ∧
      ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ t ∈ Ioo d (H.time i.succ), 1 ≤ ell t) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ t ∈ Ioo d (H.time i.succ), ∀ x ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (H.event i).terminal.metric.inner x v v ≤ (ell t) ^ 2 *
            (((H.event i).incoming.flow.metric t).restrictOpen
              (H.event i).incoming.terminalRegularOpen).inner x v v := by
  obtain ⟨K, hK, hsupport⟩ := G.exists_compact_neighborhood_comparison_supports Kc
  obtain ⟨d, hd, ell, hell, htend, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_scaling_of_uniform_quad_bound
      (α := Σ x : K, TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x.1)
      (P := fun _ a => (H.event i).terminal.metric.inner a.1.1 a.2 a.2)
      (Q := fun t a => (((H.event i).incoming.flow.metric t).restrictOpen
        (H.event i).incoming.terminalRegularOpen).inner a.1.1 a.2 a.2)
      (s₀ := H.time i.castSucc) (T := H.time i.succ)
      (fun t a => DifferentialGeometry.metric_inner_self_nonneg _ a.1.1 a.2)
      (fun ε hε => by
        obtain ⟨d, hd, hbound⟩ := (H.event i).terminal.exists_compact_relative_quad_bound hK hε
        refine ⟨(d + H.time i.succ) / 2, ⟨?_, ?_⟩, ?_⟩
        · linarith [hd.1, hd.2]
        · linarith [hd.2]
        · intro t ht a
          rw [abs_sub_comm]
          exact hbound t ⟨by linarith [hd.2, ht.1], ht.2⟩ a.1.1 a.1.2 a.2)
  exact ⟨K, hK, hsupport, d, ⟨hd.1.le, hd.2⟩, ell, hell, htend,
    fun t ht x hx v => hbound t ht ⟨⟨x, hx⟩, v⟩⟩

theorem exists_comparison_support_neighborhood_quad_modulus
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ t ∈ Ioo d (H.time i.succ), 1 ≤ ell t) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c (x : (G.Parent c).Carrier), x ∈ (Kc c).support.region →
        ∃ U ∈ 𝓝 x,
          (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
          ∀ t ∈ Ioo d (H.time i.succ), ∀ y ∈ U,
            ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
            ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (⟨y.1, hy⟩ : (H.event i).incoming.terminalRegularOpen),
              (H.event i).terminal.metric.inner ⟨y.1, hy⟩ v v ≤ (ell t) ^ 2 *
                (((H.event i).incoming.flow.metric t).restrictOpen
                  (H.event i).incoming.terminalRegularOpen).inner ⟨y.1, hy⟩ v v := by
  obtain ⟨K, hK, hsupport, d, hd, ell, hell, htend, hbound⟩ :=
    G.exists_compact_comparison_support_quad_modulus Kc
  refine ⟨d, hd, ell, hell, htend, ?_⟩
  intro c x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U, hU.mem_nhds hxU, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, hz⟩ := hy
    exact hz ▸ z.2
  · intro t ht y hy hy' v
    obtain ⟨z, hzK, hz⟩ := hy
    have hyK : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) ∈ K := by
      have hyz : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) = z :=
        Subtype.ext hz.symm
      exact hyz ▸ interior_subset hzK
    exact hbound t ht ⟨y.1, hy'⟩ hyK v

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end


section

noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

def LocalLengthComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) : Prop :=
  ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
    (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
    Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
    ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
      ∃ U ∈ 𝓝 x, ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        Geometry.Metric.CurveVariation.riemannianCurveLength ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.metric s)
          (G.transition.childParent c)) γ a b ≠ ⊤ →
        Geometry.Metric.CurveVariation.riemannianCurveLength
          ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength
          ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) γ a b

theorem local_length_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    G.LocalLengthComparison Kc := by
  obtain ⟨K, hK, hsupport, d, hd, ell, hell, htend, hquad⟩ :=
    G.exists_compact_comparison_support_quad_modulus Kc
  refine ⟨d, hd, ell, hell, htend, ?_⟩
  intro c s hs x hx
  obtain ⟨V, hV, hterm, hcollapseV, -⟩ := (Kc c).rfs_whole_parent_map_localTerminalLengthControl x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U ∩ V, Filter.inter_mem (hU.mem_nhds hxU) hV, ?_⟩
  intro a b γ hab hγ hmap hfin
  let γT : ℝ → (H.event i).incoming.terminalRegularOpen := fun t =>
    ⟨(γ (projIcc a b hab t)).1,
      hterm (γ (projIcc a b hab t)) (hmap (projIcc a b hab t).property).2⟩
  have hγT : Continuous γT := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp_continuousOn hγ).domRestrict).comp
      continuous_projIcc
  have hγeq (t : ℝ) (ht : t ∈ Icc a b) : (γT t).1 = (γ t).1 := by
    simp only [γT, projIcc_of_mem, ht]
  have hγK : MapsTo γT (Icc a b) (interior K) := by
    intro t ht
    obtain ⟨z, hz, heq⟩ := (hmap ht).1
    have heq' : γT t = z := Subtype.ext ((hγeq t ht).trans heq.symm)
    exact heq' ▸ hz
  have hlength : Geometry.Metric.CurveVariation.riemannianCurveLength
      ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
      (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        Geometry.Metric.CurveVariation.riemannianCurveLength (H.event i).terminal.metric γT a b := by
    unfold Geometry.Metric.CurveVariation.riemannianCurveLength
    apply iSup_le
    intro p
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (le_iSup (f := fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ j, v j ∈ Icc a b} =>
        ∑ j ∈ Finset.range q.1,
          riemannianEDistOf (H.event i).terminal.metric
            (γT (q.2.1 (j + 1))) (γT (q.2.1 j))) p)
    have ht₁ := p.2.2.2 (j + 1)
    have ht₀ := p.2.2.2 j
    have hb := hcollapseV (γ (p.2.1 (j + 1))) (hmap ht₁).2
      (γ (p.2.1 j)) (hmap ht₀).2
      (hterm _ (hmap ht₁).2) (hterm _ (hmap ht₀).2)
    rw [(H.stage i.succ).edistOf_componentMetric]
    convert hb using 1
    congr 1 <;> apply Subtype.ext <;>
      simp only [γT, projIcc_of_mem, ht₀, ht₁]
  have hmetric : Geometry.Metric.CurveVariation.riemannianCurveLength (H.event i).terminal.metric γT a b ≤
      ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength
        (((H.event i).incoming.flow.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) γT a b := by
    have hb := DifferentialGeometry.Geometry.riemannianCurveVariation_le_of_quad_on
      (((H.event i).incoming.flow.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) (H.event i).terminal.metric
      (⟨interior K, isOpen_interior⟩ : TopologicalSpace.Opens
        (H.event i).incoming.terminalRegularOpen)
      (c := (ell s) ^ 2) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hell s hs)))
      (fun y hy v => hquad s hs y (interior_subset hy) v)
      hγT.continuousOn hγK
    simpa only [Geometry.Metric.CurveVariation.riemannianCurveLength, DifferentialGeometry.Geometry.riemannianCurveVariation,
      Real.sqrt_sq (zero_le_one.trans (hell s hs))] using hb
  have hincoming : Geometry.Metric.CurveVariation.riemannianCurveLength
      (((H.event i).incoming.flow.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      Geometry.Metric.CurveVariation.riemannianCurveLength ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) γ a b := by
    change DifferentialGeometry.Geometry.riemannianCurveVariation
      (((H.event i).incoming.flow.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      DifferentialGeometry.Geometry.riemannianCurveVariation ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) γ a b
    rw [DifferentialGeometry.Geometry.riemannianCurveVariation_restrictOpen _ _ _ _ _ hγT.continuousOn]
    have hcongr := DifferentialGeometry.Geometry.riemannianCurveVariation_congr ((H.event i).incoming.flow.metric s)
      (show EqOn (Subtype.val ∘ γT) (Subtype.val ∘ γ) (Icc a b) from hγeq)
    rw [hcongr]
    unfold DifferentialGeometry.Geometry.riemannianCurveVariation
    simp only [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.edistOf_componentMetric]
    rfl
  exact hlength.trans (by simpa only [hincoming] using hmetric)

theorem child_comparison_metric
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, f c = (Kc c).canonicalWholeParentMap) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₀, hs₀, ell, hell, htend, hloc⟩ := G.local_length_comparison Kc
  refine ⟨fun c => (Kc c).canonicalWholeParentMap, fun c => rfl, s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x y
  let gs : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.Parent c).Carrier :=
    (H.stage i.castSucc).componentMetric ((H.event i).incoming.flow.metric s)
      (G.transition.childParent c)
  let hc : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.Child c).Carrier :=
    (H.stage i.succ).componentMetric (H.event i).outputMetric c
  have hL : (0 : ℝ) ≤ ell s := le_trans zero_le_one (hell s hs)
  have hlocFull : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
      ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b ≠ ⊤ →
        Geometry.Metric.CurveVariation.riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
          ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b := by
    intro x
    by_cases hx : x ∈ (Kc c).support.region
    · obtain ⟨U, hU, hU'⟩ := hloc c s hs x hx
      exact ⟨U, hU, hU'⟩
    · obtain ⟨U, hU, hconst⟩ := (Kc c).rfs_whole_parent_map_locallyConstant_of_notMem hx
      refine ⟨U, hU, fun a b γ hab hγ hmap hfin => ?_⟩
      have hone : ∀ t ∈ Icc a b, (fun t => (Kc c).canonicalWholeParentMap (γ t)) t =
          (Kc c).canonicalWholeParentMap x :=
        fun t ht => hconst (γ t) (hmap ht)
      have hzero := DifferentialGeometry.Geometry.Metric.CurveVariation.riemannianCurveLength_eq_zero_of_apply_eq_const (g := hc)
        (γ := fun t => (Kc c).canonicalWholeParentMap (γ t))
        (a := a) (b := b) (q := (Kc c).canonicalWholeParentMap x) hone
      rw [hzero]
      exact bot_le
  let : SecondCountableTopology (G.Parent c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (G.Parent c).Carrier
  let : SecondCountableTopology (G.Child c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (G.Child c).Carrier
  by_cases hfin : riemannianEDistOf gs x y = ⊤
  · rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (hell s hs))))]
    exact le_top
  · have hlocCoe : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
        ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
          a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
          Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b ≠ ⊤ →
          Geometry.Metric.CurveVariation.riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
            ↑(NNReal.mk (ell s) hL) * Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b :=
      fun x => by
        obtain ⟨U, hU, hU'⟩ := hlocFull x
        exact ⟨U, hU, fun a b γ hab hγ hmap hfin => by
          simpa only [ENNReal.ofReal_eq_coe_nnreal hL] using hU' a b γ hab hγ hmap hfin⟩
    have h := Geometry.Metric.CurveVariation.rfs_local_to_global_length_of_ne_top gs hc
      ((Kc c).canonicalWholeParentMap) (NNReal.mk (ell s) hL) hlocCoe hfin
    rwa [ENNReal.ofReal_eq_coe_nnreal hL]

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end


section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (G : GeometricCutoffRecord H i parameters)

namespace ComparisonSupport

variable {G} {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

theorem rfs_collapse_degree :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Topology.integralHomologyMap 3 K.canonicalWholeParentMap (Topology.ThreeManifold.fundamentalClass (G.Parent c).orientation) =
      Topology.ThreeManifold.fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap := by
  exact ⟨K.rfs_whole_parent_map_localTerminalLengthControl,
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    K.rfs_whole_parent_map_childCore, K.rfs_whole_parent_map_fundamentalClass,
    K.rfs_whole_parent_map_surjective_of_cover K.rfs_collapse_cover⟩

end ComparisonSupport

theorem rfs_child_comparison
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier) :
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
              ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) x y := by
  let Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c :=
    fun c => by
      letI := hSC (G.transition.childParent c)
      exact Classical.choice (G.rfs_comparison_support c)
  obtain ⟨f, hf, hmetric⟩ := G.child_comparison_metric Kc
  exact ⟨f, fun c => ⟨Kc c, hf c⟩, fun c => by
    rw [hf c]
    exact (Kc c).rfs_whole_parent_map_fundamentalClass, hmetric⟩

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem rfs_simply_connected_history (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier) :
    ∀ j : Fin (H.eventCount + 1), ∀ c : ConnectedComponents (H.stage j).Carrier,
      SimplyConnectedSpace ((H.stage j).component c).Carrier := by
  intro j
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    intro c
    let := ih ((H.event j).transition.childParent c)
    exact (H.event j).transition.child_simplyConnected c

theorem rfs_finite_ancestry (H : EventData.ObservedHistory.{u}) (parameters : CutoffParameters)
    (cutoff : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    let chain := finiteAncestorChain H terminal
    let hSC := rfs_simply_connected_history H h0
    (∀ j : Fin (H.eventCount + 1),
      let P := (H.stage j).component (chain.component j)
      letI : ConnectedSpace P.Carrier := (H.stage j).component_connected (chain.component j)
      letI : SimplyConnectedSpace P.Carrier := hSC j (chain.component j)
      ∀ q : P.Carrier,
        Function.Injective (fun z : ℤ => Topology.ThreeManifold.positiveHomotopyClass P.orientation q ^ z) ∧
        Topology.positiveFreeContractibleClass P.orientation ≠ DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.mk
          (ContinuousMap.const (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
            (⟨DifferentialGeometry.Topology.Homotopy.LoopModel.constantLoops q, DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q⟩ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContractibleContinuousLoop P.Carrier))) ∧
    (∀ j : Fin H.eventCount,
      let G := cutoff j
      let child := chain.component j.succ
      let P := G.Parent child
      let Q := G.Child child
      letI : ConnectedSpace P.Carrier := (H.stage j.castSucc).component_connected
        ((H.event j).transition.childParent child)
      letI : ConnectedSpace Q.Carrier := (H.stage j.succ).component_connected child
      letI : SimplyConnectedSpace P.Carrier := hSC j.castSucc ((H.event j).transition.childParent child)
      letI : SimplyConnectedSpace Q.Carrier := hSC j.succ child
      ∃ K : G.ComparisonSupport child,
        (∀ p : P.Carrier, Topology.basedHomotopyMap K.canonicalWholeParentMap p
          (Topology.ThreeManifold.positiveHomotopyClass P.orientation p) =
            Topology.ThreeManifold.positiveHomotopyClass Q.orientation (K.canonicalWholeParentMap p)) ∧
        DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (DifferentialGeometry.Topology.Homotopy.LoopModel.contractibleLoopPostcompose K.canonicalWholeParentMap)
          (Topology.positiveFreeContractibleClass P.orientation) = Topology.positiveFreeContractibleClass Q.orientation) := by
  let chain := finiteAncestorChain H terminal
  let hSC := rfs_simply_connected_history H h0
  constructor
  · intro j
    let P := (H.stage j).component (chain.component j)
    let : ConnectedSpace P.Carrier := (H.stage j).component_connected (chain.component j)
    let : SimplyConnectedSpace P.Carrier := hSC j (chain.component j)
    dsimp only
    intro q
    exact ⟨Topology.ThreeManifold.positiveHomotopyClass_infiniteOrder P.orientation q,
      Topology.positiveFreeContractibleClass_nontrivial P.orientation q⟩
  · intro j
    let G := cutoff j
    let child := chain.component j.succ
    let P := G.Parent child
    let Q := G.Child child
    let : ConnectedSpace P.Carrier := (H.stage j.castSucc).component_connected
      ((H.event j).transition.childParent child)
    let : ConnectedSpace Q.Carrier := (H.stage j.succ).component_connected child
    let : SimplyConnectedSpace P.Carrier := hSC j.castSucc ((H.event j).transition.childParent child)
    let : SimplyConnectedSpace Q.Carrier := hSC j.succ child
    obtain ⟨K⟩ := G.rfs_comparison_support child
    have hd : Topology.ThreeManifold.orientedDegree P.orientation Q.orientation K.canonicalWholeParentMap = 1 := by
      apply (Topology.ThreeManifold.orientedDegree_eq_iff P.orientation Q.orientation K.canonicalWholeParentMap 1).mpr
      simpa only [one_smul] using K.rfs_collapse_degree.2.2.2.1
    refine ⟨K, ?_, Topology.positiveFreeContractibleClass_natural P.orientation Q.orientation
      K.canonicalWholeParentMap hd⟩
    intro p
    simpa only [hd, zpow_one] using
      Topology.ThreeManifold.rfs_degree_class_transport P.orientation Q.orientation K.canonicalWholeParentMap p

structure AncestorRestrictionData (short long : EventData.ObservedHistory.{u}) where
  count_le : short.eventCount ≤ long.eventCount
  stage_eq : ∀ j : Fin (short.eventCount + 1), short.stage j =
    long.stage (Fin.castLE (Nat.add_le_add_right count_le 1) j)
  discarded_eq : ∀ j : Fin short.eventCount, (short.event j).discarded =
    (long.event (Fin.castLE count_le j)).discarded
  capped_eq : ∀ j : Fin short.eventCount, (short.event j).capped =
    (long.event (Fin.castLE count_le j)).capped
  transition_eq : ∀ j : Fin short.eventCount,
    HEq (short.event j).transition (long.event (Fin.castLE count_le j)).transition

namespace AncestorRestrictionData

variable {short long : EventData.ObservedHistory.{u}} (R : AncestorRestrictionData short long)

def componentToLong (j : Fin (short.eventCount + 1)) :
    ConnectedComponents (short.stage j).Carrier →
      ConnectedComponents (long.stage (Fin.castLE (Nat.add_le_add_right R.count_le 1) j)).Carrier :=
  fun c => (R.stage_eq j) ▸ c

private theorem componentToLong_parent (j : Fin short.eventCount)
    (c : ConnectedComponents (short.stage j.succ).Carrier) :
    R.componentToLong j.castSucc ((short.event j).transition.childParent c) =
      (long.event (Fin.castLE R.count_le j)).transition.childParent
        (R.componentToLong j.succ c) :=
  DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childParent_congr (short.event j).transition
    (long.event (Fin.castLE R.count_le j)).transition
    (R.stage_eq j.castSucc) (R.stage_eq j.succ) (R.discarded_eq j) (R.capped_eq j)
    (R.transition_eq j) c

theorem rfs_finite_ancestry_restrict
    (terminal : ConnectedComponents (long.stage (Fin.last long.eventCount)).Carrier)
    (earlier : ConnectedComponents (short.stage (Fin.last short.eventCount)).Carrier)
    (hearlier : R.componentToLong (Fin.last short.eventCount) earlier =
      (finiteAncestorChain long terminal).component
        (Fin.castLE (Nat.add_le_add_right R.count_le 1) (Fin.last short.eventCount))) :
    ∀ j : Fin (short.eventCount + 1), R.componentToLong j
      ((finiteAncestorChain short earlier).component j) =
        (finiteAncestorChain long terminal).component
          (Fin.castLE (Nat.add_le_add_right R.count_le 1) j) := by
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    rw [(finiteAncestorChain short earlier).terminal_eq]
    exact hearlier
  | cast j ih =>
    rw [(finiteAncestorChain short earlier).parent_eq, componentToLong_parent R j, ih]
    exact ((finiteAncestorChain long terminal).parent_eq (Fin.castLE R.count_le j)).symm

end AncestorRestrictionData

end DifferentialGeometry.RicciFlow.Surgery.Topology
