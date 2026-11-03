module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Matrix.Normed
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventSurvivorMap
public import DifferentialGeometry.Topology.SigmaCompactOpen

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

def retainedPts : Set P.Carrier := Subtype.val '' E.transition.trace.retainedCore

def tubeClosure : Set P.Carrier := ⋃ α, Set.range (E.transition.trace.tubes.tube α)

theorem isClosed_tubeClosure : IsClosed (tubeClosure E) := by
  have : Finite E.transition.trace.tubes.Index := inferInstance
  exact isClosed_iUnion_of_finite fun α =>
    (isCompact_range (E.transition.trace.tubes.tube α).continuous).isClosed

theorem tubeClosure_compl_subset_core :
    (tubeClosure E)ᶜ ⊆ E.transition.trace.tubes.core := by
  intro p hp hpb
  apply hp
  simp only [mem_iUnion] at hpb
  obtain ⟨α, hα⟩ := hpb
  obtain ⟨z, _, rfl⟩ := hα
  exact mem_iUnion.mpr ⟨α, mem_range_self z⟩

theorem conn_retained {T : Set P.Carrier} (hT : IsPreconnected T)
    (hTc : T ⊆ E.transition.trace.tubes.core) {x y : P.Carrier} (hx : x ∈ T) (hy : y ∈ T)
    (hxr : x ∈ retainedPts E) : y ∈ retainedPts E := by
  have hpc : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let g : T → Q.Carrier ⊕ E.discarded.Carrier := fun p =>
    E.transition.trace.presentation (E.transition.trace.capping.coreInclusion ⟨p.1, hTc p.2⟩)
  have hg : Continuous g :=
    E.transition.trace.presentation.continuous.comp
      (E.transition.trace.capping.coreInclusion.continuous.comp
        (continuous_subtype_val.subtype_mk _))
  have hrange : IsPreconnected (range g) := isPreconnected_range hg
  have hcases := hrange.subset_or_subset isOpen_range_inl isOpen_range_inr
    (Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb)) (by rw [Set.range_inl_union_range_inr]; exact subset_univ _)
  obtain ⟨xx, hxx, rfl⟩ := hxr
  obtain ⟨q, hq⟩ := hxx
  have hgx : g ⟨xx.1, hx⟩ = Sum.inl q := by
    simpa only [g] using hq
  have hleft : range g ⊆ range (Sum.inl : Q.Carrier → _) := by
    rcases hcases with h | h
    · exact h
    · exfalso
      obtain ⟨q', hq'⟩ := h (mem_range_self (⟨xx.1, hx⟩ : T))
      rw [hgx] at hq'
      cases hq'
  obtain ⟨q', hq'⟩ := hleft (mem_range_self (⟨y, hy⟩ : T))
  exact ⟨⟨y, hTc hy⟩, ⟨q', hq'.symm⟩, rfl⟩

def offTubeRetained : Set P.Carrier := (tubeClosure E)ᶜ ∩ retainedPts E

theorem isOpen_offTubeRetained [LocallyConnectedSpace P.Carrier] :
    IsOpen (offTubeRetained E) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpR⟩
  have hU : (tubeClosure E)ᶜ ∈ 𝓝 p :=
    (isClosed_tubeClosure E).isOpen_compl.mem_nhds hpU
  obtain ⟨V, ⟨hVo, hpV, hVc⟩, hVU⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp hU
  refine Filter.mem_of_superset (hVo.mem_nhds hpV) fun y hy => ?_
  exact ⟨hVU hy, conn_retained E hVc.isPreconnected
    (hVU.trans (tubeClosure_compl_subset_core E)) hpV hy hpR⟩

theorem offTubeRetained_subset_old :
    offTubeRetained E ⊆ Subtype.val '' E.old := by
  rintro p ⟨hpU, xx, hxx, rfl⟩
  refine ⟨xx, E.old_contains_outside xx hxx fun α hα => hpU ?_, rfl⟩
  exact mem_iUnion.mpr ⟨α, hα.choose, by rw [hα.choose_spec.2]⟩

local instance sigmaCompactTRO3_S14 {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem offTube_image [LocallyConnectedSpace P.Carrier] : ∃ T : Set Q.Carrier,
    riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric T ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
        {y | y.1 ∈ offTubeRetained E} ∧
    ∀ z : E.old, z.1.1 ∉ tubeClosure E → E.oldOutput z ∈ T := by
  let W : TopologicalSpace.Opens E.incoming.terminalRegularOpen :=
    ⟨{y | y.1 ∈ offTubeRetained E},
      (isOpen_offTubeRetained E).preimage continuous_subtype_val⟩
  have hzW : ∀ z : E.old, z.1.1 ∉ tubeClosure E → E.oldTerminal z ∈ W := by
    intro z hz
    change (E.oldTerminal z).1 ∈ offTubeRetained E
    rw [E.oldTerminal_eq]
    exact ⟨hz, z.1, E.old_retained z.2, rfl⟩
  by_cases hne : Nonempty W
  · obtain ⟨x₀⟩ := hne
    have hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old) := by
      intro x hx
      exact interior_maximal (offTubeRetained_subset_old E) (isOpen_offTubeRetained E) hx
    obtain ⟨F, hsource, _, hold, hmetric⟩ := E.exists_survivor_partialDiffeomorph W x₀ hW
    let F₁ : PartialDiffeomorph ThreeModel ThreeModel E.incoming.terminalRegularOpen Q.Carrier 1 :=
      { F.toPartialEquiv with
        open_source := F.open_source
        open_target := F.open_target
        contMDiffOn_toFun := F.contMDiffOn_toFun.of_le (by norm_num)
        contMDiffOn_invFun := F.contMDiffOn_invFun.of_le (by norm_num) }
    let : MeasurableSpace E.incoming.terminalRegularOpen := borel _
    have : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
    have hvol := riemannianVolumeMeasure_image_of_partialIsometry E.terminal.metric E.outputMetric F₁
      (A := (W : Set E.incoming.terminalRegularOpen))
      (fun x hx v w => by
        change x ∈ F.source at hx
        rw [hsource] at hx
        exact (hmetric x hx v w).symm)
      W.isOpen.measurableSet (by change _ ⊆ F.source; rw [hsource])
    refine ⟨F₁ '' (W : Set E.incoming.terminalRegularOpen), hvol.symm.le, ?_⟩
    intro z hz
    refine ⟨E.oldTerminal z, hzW z hz, ?_⟩
    exact hold z (hzW z hz)
  · refine ⟨∅, by simp, fun z hz => ?_⟩
    exact absurd ⟨E.oldTerminal z, hzW z hz⟩ hne

end DifferentialGeometry.RicciFlow.LongTime
