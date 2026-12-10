module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Width.SurgeryWidthEvolution
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

universe u v

open Bundle Manifold Set Filter MeasureTheory CategoryTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

open Surgery.Topology

theorem rfs_width_jump_of_child_comparison {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (hchild : ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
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
                ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) x y) :
    letI := hSC (G.transition.childParent c)
    ENNReal.ofReal (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.succ) (H.event i).outputMetric c
      (G.transition.child_simplyConnected c)) ≤
      liminf (fun s => ENNReal.ofReal
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.metric s)
          (G.transition.childParent c) (hSC (G.transition.childParent c))))
        (𝓝[<] (H.time i.succ)) := by
  let := (H.stage i.castSucc).component_connected (G.transition.childParent c)
  let := (H.stage i.succ).component_connected c
  let := hSC (G.transition.childParent c)
  let := G.transition.child_simplyConnected c
  obtain ⟨f, _hsupport, hdegree, s₀, hs₀, ell, hell, hlim, hlip⟩ := hchild
  have hdeg : Topology.ThreeManifold.orientedDegree (G.Parent c).orientation (G.Child c).orientation (f c) = 1 := by
    apply (Topology.ThreeManifold.orientedDegree_eq_iff _ _ _ 1).mpr
    simpa only [one_smul] using hdegree c
  have hcomp : ∀ (g : (G.Parent c).Metric) (h : (G.Child c).Metric)
      (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) (L : ℝ≥0),
      DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (DifferentialGeometry.Topology.Homotopy.LoopModel.contractibleLoopPostcompose f)
          (Topology.positiveFreeContractibleClass (G.Parent c).orientation) =
        Topology.positiveFreeContractibleClass (G.Child c).orientation →
      (∀ x y, riemannianEDistOf h (f x) (f y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf g x y) →
      DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth h (G.Child c).orientation ≤
        (L : ℝ) ^ 2 * DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g (G.Parent c).orientation := by
    intro g h f L hclass hf
    have hw := DifferentialGeometry.Geometry.MinimalSurface.Width.rfs_width_lipschitz g h f L hf
      (Topology.positiveFreeContractibleClass (G.Parent c).orientation)
    rw [hclass] at hw
    exact hw
  apply DifferentialGeometry.Geometry.MinimalSurface.Width.rfs_comparison_width_transition (G.Parent c).orientation (G.Child c).orientation
    hcomp _ _ (f c)
    (Topology.positiveFreeContractibleClass_natural _ _ (f c) hdeg) ell hlim
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  exact ⟨le_trans zero_le_one (hell s hs), hlip c s hs⟩

theorem historyWidth_atZero_continuous (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (h0 : ∀ c : ConnectedComponents P.Carrier,
      SimplyConnectedSpace ((P.component c).Carrier))
    (terminal : ConnectedComponents P.Carrier) :
    Continuous (historyWidth (EventData.ObservedHistory.atZero P g) h0 terminal) := by
  have hsubsing : Subsingleton (Icc (0 : ℝ) 0) :=
    ⟨fun a b => Subtype.ext
      (le_antisymm (a.2.2.trans b.2.1) (b.2.2.trans a.2.1))⟩
  have hsub : (historyWidth (EventData.ObservedHistory.atZero P g) h0 terminal) =
      fun _ => historyWidth (EventData.ObservedHistory.atZero P g) h0 terminal
        (historyStageTime (EventData.ObservedHistory.atZero P g) 0) :=
    funext fun t => congrArg _ (hsubsing.elim t _)
  rw [hsub]
  exact continuous_const

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Width
end

noncomputable section

universe u

open Bundle Manifold Set Filter MeasureTheory CategoryTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

open Surgery.Topology

abbrev ChildComparisonData {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters) : Prop :=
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
                ((H.event i).incoming.flow.metric s) (G.transition.childParent c)) x y

theorem rfs_child_comparison_data
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (G : GeometricCutoffRecord H i parameters)
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier) :
    ChildComparisonData G :=
  G.rfs_child_comparison hSC

theorem historyWidth_event_jump_of_childComparison (H : EventData.ObservedHistory.{u})
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount)
    (hchild : ChildComparisonData (cutoff i)) :
    ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
      liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
        (𝓝[<] (historyStageTime H i.succ)) := by
  let chain := finiteAncestorChain H terminal
  let SC := rfs_simply_connected_history H h0
  let G := cutoff i
  let c := chain.component i.succ
  let p := G.transition.childParent c
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
    (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.metric s) p
      (SC i.castSucc p))
  have hleft : ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) =
      ENNReal.ofReal (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.succ) (H.event i).outputMetric c
        (SC i.succ c)) := by
    rw [historyWidth_stageTime, ← H.event_output i]
  rw [hleft]
  have h₁ : ENNReal.ofReal (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.succ) (H.event i).outputMetric c
      (SC i.succ c)) ≤ liminf w (𝓝[<] (H.time i.succ)) :=
    rfs_width_jump_of_child_comparison G (SC i.castSucc) c hchild
  have hcoe : Tendsto (fun t : Icc (0 : ℝ) H.horizon => t.1)
      (𝓝[<] (historyStageTime H i.succ)) (𝓝[<] (H.time i.succ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_subtype_val.tendsto (historyStageTime H i.succ)).mono_left inf_le_left,
      self_mem_nhdsWithin⟩
  have h₂ := hcoe.liminf_le_liminf_comp (u := w)
  have heq : (w ∘ fun t : Icc (0 : ℝ) H.horizon => t.1) =ᶠ[𝓝[<]
      (historyStageTime H i.succ)]
      (fun t => ENNReal.ofReal (historyWidth H h0 terminal t)) := by
    filter_upwards [hcoe.eventually (Ioo_mem_nhdsLT (H.event i).incoming.lt)] with t ht
    rw [historyWidth_incoming H h0 terminal i t ⟨ht.1.le, ht.2⟩]
    change w t.1 = ENNReal.ofReal (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.metric t.1) (chain.component i.castSucc)
      (SC i.castSucc _))
    rw [chain.parent_eq i]
  exact h₁.trans (h₂.trans_eq (liminf_congr heq))

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Width
