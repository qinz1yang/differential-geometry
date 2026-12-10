module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Ancestry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.History
public import DifferentialGeometry.Geometry.MinimalSurface.Width.SurgeryWidthEvolution
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.CompleteLattice.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Topology.Order.FiniteStage

@[expose] public section

noncomputable section

universe u v

open Bundle Manifold Set Filter MeasureTheory CategoryTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

open Surgery.Topology

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem riemannianEDist_le_of_metric_pullback
    {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (f : M → N) (hf : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (hmetric : ∀ x v w, h.inner (f x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w) =
        g.inner x v w) (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply le_of_eq
  apply lintegral_congr
  intro t
  have hderiv : mfderiv (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (γ.map hf.continuous) t 1 =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (γ t) (mfderiv (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel γ t 1) := by
    change mfderiv (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t ((hf.mdifferentiable (by simp)) (γ t))
      ((hγ.mdifferentiable one_ne_zero) t) 1
  change ENNReal.ofReal (Real.sqrt (h.inner (f (γ t))
    (mfderiv (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (γ.map hf.continuous) t 1) (mfderiv (𝓡∂ 1) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (γ.map hf.continuous) t 1))) = _
  rw [hderiv, hmetric]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem riemannianEDist_eq_of_diffeomorph_metric_pullback
    {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (e : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ N)
    (hmetric : ∀ x v w, h.inner (e x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x w) =
        g.inner x v w) (x y : M) :
    riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y := by
  have hsymm : ∀ z v w, g.inner (e.symm z)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z w) = h.inner z v w := by
    intro z v w
    have hd := (e.toOpenPartialHomeomorph_mdifferentiable (by simp)).comp_symm_deriv
      (x := z) (by trivial)
    have hdv := congrArg (fun L => L v) hd
    have hdw := congrArg (fun L => L w) hd
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e (e.symm z)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z v) = v at hdv
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e (e.symm z)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z w) = w at hdw
    have hh := hmetric (e.symm z)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z w)
    calc
      g.inner (e.symm z) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e.symm z w) = h.inner (e (e.symm z)) v w := by
        simpa only [hdv, hdw] using hh.symm
      _ = h.inner z v w := congrArg
        (fun q => (h.inner q : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ) v w)
        (e.apply_symm_apply z)
  apply le_antisymm
  · exact riemannianEDist_le_of_metric_pullback g h e e.contMDiff hmetric x y
  · simpa only [e.symm_apply_apply] using
      riemannianEDist_le_of_metric_pullback h g e.symm e.symm.contMDiff hsymm (e x) (e y)

section FixedCarriers

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

end FixedCarriers

theorem rfs_width_jump {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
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
  obtain ⟨f, _hsupport, hdegree, s₀, hs₀, ell, hell, hlim, hlip⟩ :=
    G.rfs_child_comparison hSC
  have hdeg : ThreeManifold.orientedDegree (G.Parent c).orientation (G.Child c).orientation (f c) = 1 := by
    apply (ThreeManifold.orientedDegree_eq_iff _ _ _ 1).mpr
    simpa only [one_smul] using hdegree c
  have hcomp : ∀ (g : (G.Parent c).Metric) (h : (G.Child c).Metric)
      (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) (L : ℝ≥0),
      DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (DifferentialGeometry.Topology.Homotopy.LoopModel.contractibleLoopPostcompose f)
          (positiveFreeContractibleClass (G.Parent c).orientation) =
        positiveFreeContractibleClass (G.Child c).orientation →
      (∀ x y, riemannianEDistOf h (f x) (f y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf g x y) →
      DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth h (G.Child c).orientation ≤
        (L : ℝ) ^ 2 * DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g (G.Parent c).orientation := by
    intro g h f L hclass hf
    have hw := DifferentialGeometry.Geometry.MinimalSurface.Width.rfs_width_lipschitz g h f L hf
      (positiveFreeContractibleClass (G.Parent c).orientation)
    rw [hclass] at hw
    exact hw
  apply DifferentialGeometry.Geometry.MinimalSurface.Width.rfs_comparison_width_transition (G.Parent c).orientation (G.Child c).orientation
    hcomp _ _ (f c)
    (positiveFreeContractibleClass_natural _ _ (f c) hdeg) ell hlim
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  exact ⟨le_trans zero_le_one (hell s hs), hlip c s hs⟩

def historyStageAt (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    Fin (H.eventCount + 1) :=
  (Finset.univ.filter (fun j => H.time j ≤ t.1)).max' (by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [H.time_zero] using t.2.1)

private theorem historyStageAt_eq_stageAt (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    historyStageAt H t = DifferentialGeometry.Topology.Order.stageAt H.time t.1 := by
  have h0 : H.time 0 ≤ t.1 := by
    rw [H.time_zero]
    exact t.2.1
  rw [DifferentialGeometry.Topology.Order.stageAt_of_le h0]
  rfl

def historyStageTime (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) :
    Icc (0 : ℝ) H.horizon :=
  ⟨H.time j, by
    constructor
    · rw [← H.time_zero]
      exact H.time_strictMono.monotone (Fin.zero_le j)
    · exact (H.time_strictMono.monotone (Fin.le_last j)).trans H.time_le_horizon⟩

theorem historyStageAt_stageTime (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) : historyStageAt H (historyStageTime H j) = j := by
  rw [historyStageAt_eq_stageAt]
  simpa only [historyStageTime] using DifferentialGeometry.Topology.Order.stageAt_time H.time_strictMono j

def historyStageMetric (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) :
    ℝ → (H.stage j).Metric :=
  Fin.lastCases
    (if h : H.time (Fin.last H.eventCount) < H.horizon then
      (H.finalSlab h).flow.metric
    else fun _ => H.initialMetric (Fin.last H.eventCount))
    (fun i => (H.event i).incoming.flow.metric) j

def historyWidth (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) : ℝ :=
  let j := historyStageAt H t
  let c := (finiteAncestorChain H terminal).component j
  DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage j) (historyStageMetric H j t.1) c
    (rfs_simply_connected_history H h0 j c)

theorem historyWidth_nonneg (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) : 0 ≤ historyWidth H h0 terminal t := by
  exact DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg _ _ _ _

section InitialData

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

end InitialData

theorem historyStageAt_of_mem_incoming (H : EventData.ObservedHistory.{u})
    (i : Fin H.eventCount) (t : Icc (0 : ℝ) H.horizon)
    (ht : t.1 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    historyStageAt H t = i.castSucc := by
  rw [historyStageAt_eq_stageAt]
  exact DifferentialGeometry.Topology.Order.stageAt_of_mem_Ico H.time_strictMono ht

theorem historyStageAt_of_mem (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (Fin.last H.eventCount) ≤ t.1) :
    historyStageAt H t = Fin.last H.eventCount := by
  rw [historyStageAt_eq_stageAt]
  exact DifferentialGeometry.Topology.Order.stageAt_of_mem_Ici H.time_strictMono ht

theorem historyStageMetric_initial (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) :
    historyStageMetric H j (H.time j) = H.initialMetric j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [historyStageMetric, Fin.lastCases_last]
    split_ifs with h
    · exact H.final_initial h
    · rfl
  | cast i =>
    simpa only [historyStageMetric, Fin.lastCases_castSucc] using H.event_initial i

theorem historyWidth_stageTime (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (j : Fin (H.eventCount + 1)) :
    historyWidth H h0 terminal (historyStageTime H j) =
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage j) (H.initialMetric j)
        ((finiteAncestorChain H terminal).component j)
        (rfs_simply_connected_history H h0 j _) := by
  let W : Fin (H.eventCount + 1) → ℝ → ℝ := fun k s =>
    DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage k) (historyStageMetric H k s)
      ((finiteAncestorChain H terminal).component k)
      (rfs_simply_connected_history H h0 k _)
  change W (historyStageAt H (historyStageTime H j)) (H.time j) = _
  rw [historyStageAt_stageTime]
  exact congrArg (fun g : (H.stage j).Metric => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage j) g
    ((finiteAncestorChain H terminal).component j)
    (rfs_simply_connected_history H h0 j _)) (historyStageMetric_initial H j)

theorem historyWidth_incoming (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) (t : Icc (0 : ℝ) H.horizon)
    (ht : t.1 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    historyWidth H h0 terminal t =
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.metric t.1)
        ((finiteAncestorChain H terminal).component i.castSucc)
        (rfs_simply_connected_history H h0 i.castSucc _) := by
  let W : Fin (H.eventCount + 1) → ℝ → ℝ := fun k s =>
    DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage k) (historyStageMetric H k s)
      ((finiteAncestorChain H terminal).component k)
      (rfs_simply_connected_history H h0 k _)
  change W (historyStageAt H t) t.1 = _
  rw [historyStageAt_of_mem_incoming H i t ht]
  simp only [W, historyStageMetric, Fin.lastCases_castSucc]

def historyStageDomain (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) : Set ℝ :=
  Fin.lastCases (Icc (H.time (Fin.last H.eventCount)) H.horizon)
    (fun i => Ico (H.time i.castSucc) (H.time i.succ)) j

private theorem historyStageDomain_eq_stageDomain (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) :
    historyStageDomain H j =
      DifferentialGeometry.Topology.Order.stageDomain H.time j ∩ Icc (0 : ℝ) H.horizon := by
  cases j using Fin.lastCases with
  | last =>
    ext t
    simp only [historyStageDomain, Fin.lastCases_last, DifferentialGeometry.Topology.Order.stageDomain,
      Fin.lastCases_last, mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : (0 : ℝ) ≤ H.time (Fin.last H.eventCount) := by
        rw [← H.time_zero]
        exact H.time_strictMono.monotone (Fin.zero_le _)
      exact ⟨h1, h0.trans h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  | cast i =>
    ext t
    simp only [historyStageDomain, Fin.lastCases_castSucc, DifferentialGeometry.Topology.Order.stageDomain,
      Fin.lastCases_castSucc, mem_inter_iff, mem_Ico, mem_Icc]
    constructor
    · intro h
      have h1 : H.time i.castSucc ≤ t := h.1
      have h2 : t < H.time i.succ := h.2
      have h0 : (0 : ℝ) ≤ H.time i.castSucc := by
        rw [← H.time_zero]
        exact H.time_strictMono.monotone (Fin.zero_le _)
      have hh : H.time i.succ ≤ H.horizon :=
        (H.time_strictMono.monotone (Fin.le_last i.succ)).trans H.time_le_horizon
      exact ⟨⟨h1, h2⟩, h0.trans h1, h2.le.trans hh⟩
    · intro h
      exact ⟨h.1.1, h.1.2⟩

theorem historyStageAt_mem (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    t.1 ∈ historyStageDomain H (historyStageAt H t) := by
  rw [historyStageAt_eq_stageAt, historyStageDomain_eq_stageDomain]
  have h0 : H.time 0 ≤ t.1 := by
    rw [H.time_zero]
    exact t.2.1
  exact ⟨DifferentialGeometry.Topology.Order.stageAt_mem h0, t.2⟩

theorem historyStageAt_eventually_eq_of_not_event (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon)
    (ht : ∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) :
    ∀ᶠ s in 𝓝 t, historyStageAt H s = historyStageAt H t := by
  have h := DifferentialGeometry.Topology.Order.stageAt_eventually_eq_of_not_event H.time_strictMono ht
  exact (continuous_subtype_val.continuousAt.tendsto.eventually h).mono fun s hs => by
    rw [historyStageAt_eq_stageAt H s, historyStageAt_eq_stageAt H t]
    exact hs

theorem historyStageAt_eventually_eq_right (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    ∀ᶠ s in 𝓝[Ici t] t, historyStageAt H s = historyStageAt H t := by
  have hmap : Tendsto (fun s : Icc (0 : ℝ) H.horizon => s.1) (𝓝[Ici t] t)
      (𝓝[Ici t.1] t.1) :=
    continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin fun s hs => hs
  have h := DifferentialGeometry.Topology.Order.stageAt_eventually_eq_right H.time_strictMono t.1
  exact (hmap.eventually h).mono fun s hs => by
    rw [historyStageAt_eq_stageAt H s, historyStageAt_eq_stageAt H t]
    exact hs

theorem continuousOn_historyStageComponentWidth (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (c : ConnectedComponents (H.stage j).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage j).component c).Carrier) :
    ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage j) (historyStageMetric H j t) c hSC)
      (historyStageDomain H j) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [historyStageMetric, historyStageDomain, Fin.lastCases_last]
    split_ifs with h
    · exact DifferentialGeometry.Geometry.MinimalSurface.Width.continuousOn_componentWidth_metricFamily _ _ _ (H.finalSlab h).equation.smoothMetric c hSC
    · exact continuous_const.continuousOn
  | cast i =>
    have hc := DifferentialGeometry.Geometry.MinimalSurface.Width.continuousOn_componentWidth_metricFamily _ _ _
      (H.event i).incoming.equation.smoothMetric c hSC
    change ContinuousOn (fun s => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.metric s) c hSC)
      (Ico (H.time i.castSucc) (H.time i.succ)) at hc
    simpa only [historyStageMetric, historyStageDomain, Fin.lastCases_castSucc] using hc

private theorem historyWidth_tendsto_of_stage_eventually_constant (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) (F : Filter (Icc (0 : ℝ) H.horizon))
    (hF : F ≤ 𝓝 t)
    (hstage : ∀ᶠ s in F, historyStageAt H s = historyStageAt H t) :
    Tendsto (historyWidth H h0 terminal) F (𝓝 (historyWidth H h0 terminal t)) := by
  let j := historyStageAt H t
  let c := (finiteAncestorChain H terminal).component j
  let hSC := rfs_simply_connected_history H h0 j c
  let f : ℝ → ℝ := fun s => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage j) (historyStageMetric H j s) c hSC
  have hc : ContinuousWithinAt f (historyStageDomain H j) t.1 :=
    continuousOn_historyStageComponentWidth H j c hSC t.1 (historyStageAt_mem H t)
  have hcoe : Tendsto (fun s : Icc (0 : ℝ) H.horizon => s.1) F
      (𝓝[historyStageDomain H j] t.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_subtype_val.tendsto t).mono_left hF, ?_⟩
    filter_upwards [hstage] with s hs
    simpa only [hs] using historyStageAt_mem H s
  have heq : (fun s : Icc (0 : ℝ) H.horizon => f s.1) =ᶠ[F]
      historyWidth H h0 terminal := by
    filter_upwards [hstage] with s hs
    let W : Fin (H.eventCount + 1) → ℝ := fun k =>
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage k) (historyStageMetric H k s.1)
        ((finiteAncestorChain H terminal).component k)
        (rfs_simply_connected_history H h0 k _)
    change W (historyStageAt H t) = W (historyStageAt H s)
    exact congrArg W hs.symm
  exact (Filter.Tendsto.comp hc hcoe).congr' heq

theorem historyWidth_initial_eq_of_isometry
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (e : M ≃ₜ (H.stage 0).Carrier)
    (he : ∀ x y, riemannianEDistOf (H.initialMetric 0) (e x) (e y) =
      riemannianEDistOf g₀ x y)
    (horient : integralHomologyMap 3 (e : C(M, (H.stage 0).Carrier)) (ThreeManifold.fundamentalClass o) =
      ThreeManifold.fundamentalClass (H.stage 0).orientation)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    historyWidth H h0 terminal (historyStageTime H 0) = DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ o := by
  let : ConnectedSpace (H.stage 0).Carrier := e.connectedSpace_iff.mp inferInstance
  let : SimplyConnectedSpace (H.stage 0).Carrier :=
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  let c := (finiteAncestorChain H terminal).component 0
  let := (H.stage 0).component_connected c
  let := h0 c
  let d : ((H.stage 0).component c).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯
      (H.stage 0).Carrier :=
    DifferentialGeometry.Topology.Manifold.connectedComponentDiffeomorph
      DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier c
  have hd : ∀ x y, riemannianEDistOf (H.initialMetric 0) (d x) (d y) =
      riemannianEDistOf ((H.stage 0).componentMetric (H.initialMetric 0) c) x y :=
    riemannianEDist_eq_of_diffeomorph_metric_pullback _ _ d
      (DifferentialGeometry.Geometry.MinimalSurface.Width.componentDiffeomorph_metric (H.stage 0) (H.initialMetric 0) c)
  have hpositive : integralHomologyMap 3
      (d : C(((H.stage 0).component c).Carrier, (H.stage 0).Carrier))
      (ThreeManifold.fundamentalClass ((H.stage 0).component c).orientation) =
        ThreeManifold.fundamentalClass (H.stage 0).orientation :=
    ThreeManifold.fundamentalClass_natural_diffeomorph ((H.stage 0).component c).orientation
      (H.stage 0).orientation d (DifferentialGeometry.Geometry.MinimalSurface.Width.componentDiffeomorph_positive (H.stage 0) c)
  have hw := DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth_eq_of_isometry _ _ _ _ d.toHomeomorph hd hpositive
  rw [historyWidth_stageTime]
  change DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth ((H.stage 0).componentMetric (H.initialMetric 0) c)
    ((H.stage 0).component c).orientation = DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ o
  exact hw.symm.trans (DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth_eq_of_isometry g₀ (H.initialMetric 0)
    o (H.stage 0).orientation e he horient)

theorem historyWidth_continuousAt_of_not_event (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon)
    (ht : ∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) :
    ContinuousAt (historyWidth H h0 terminal) t := by
  exact historyWidth_tendsto_of_stage_eventually_constant H h0 terminal t (𝓝 t) le_rfl
    (historyStageAt_eventually_eq_of_not_event H t ht)

theorem historyWidth_rightContinuousAt_event (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
    ContinuousWithinAt (historyWidth H h0 terminal)
      (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  exact historyWidth_tendsto_of_stage_eventually_constant H h0 terminal _ _ inf_le_left
    (historyStageAt_eventually_eq_right H _)

theorem historyWidth_event_jump (H : EventData.ObservedHistory.{u})
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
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
    rfs_width_jump G (SC i.castSucc) c
  have hcoe : Tendsto (fun t : Icc (0 : ℝ) H.horizon => t.1)
      (𝓝[<] (historyStageTime H i.succ)) (𝓝[<] (H.time i.succ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_subtype_val.tendsto (historyStageTime H i.succ)).mono_left inf_le_left,
      self_mem_nhdsWithin⟩
  have h₂ := hcoe.liminf_le_liminf_comp (u := w)
  have heq : (w ∘ fun t : Icc (0 : ℝ) H.horizon => t.1) =ᶠ[𝓝[<] (historyStageTime H i.succ)]
      (fun t => ENNReal.ofReal (historyWidth H h0 terminal t)) := by
    filter_upwards [hcoe.eventually (Ioo_mem_nhdsLT (H.event i).incoming.lt)] with t ht
    rw [historyWidth_incoming H h0 terminal i t ⟨ht.1.le, ht.2⟩]
    change w t.1 = ENNReal.ofReal (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.metric t.1) (chain.component i.castSucc)
      (SC i.castSucc _))
    rw [chain.parent_eq i]
  exact h₁.trans (h₂.trans_eq (liminf_congr heq))

theorem rfs_initial_width_data_of_homeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    ∃ Γ₀ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (positiveFreeContractibleClass o),
      let A := DifferentialGeometry.Geometry.MinimalSurface.Width.familyMaximum g₀ Γ₀.1
      (0 ≤ DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ o ∧ DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ o ≤ A ∧ ENNReal.ofReal A < ⊤) ∧
      (∀ (lam : ℝ) (hlam : 0 < lam),
        DifferentialGeometry.Geometry.MinimalSurface.Width.familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * A ∧
          DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (scaleMetric lam hlam g₀) o ≤ lam * A) ∧
      ∀ (H : EventData.ObservedHistory.{u})
        (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
          SimplyConnectedSpace ((H.stage 0).component c).Carrier)
        (e : M ≃ₜ (H.stage 0).Carrier),
        (∀ x y, riemannianEDistOf (H.initialMetric 0) (e x) (e y) =
          riemannianEDistOf g₀ x y) →
        integralHomologyMap 3 (e : C(M, (H.stage 0).Carrier)) (ThreeManifold.fundamentalClass o) =
          ThreeManifold.fundamentalClass (H.stage 0).orientation →
        ∀ (parameters : CutoffParameters)
          (_cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          (∀ t, 0 ≤ historyWidth H h0 terminal t ∧
            ENNReal.ofReal (historyWidth H h0 terminal t) < ⊤) ∧
          historyWidth H h0 terminal (historyStageTime H 0) ≤ A ∧
          (∀ t, (∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) →
            ContinuousAt (historyWidth H h0 terminal) t) ∧
          (∀ i : Fin H.eventCount,
            ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
              liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
                (𝓝[<] (historyStageTime H i.succ))) ∧
          ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
            ContinuousWithinAt (historyWidth H h0 terminal)
              (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  obtain ⟨Γ₀, hnonneg, hbound, hscale⟩ := DifferentialGeometry.Geometry.MinimalSurface.Width.initial_regular_width_data g₀ o
  refine ⟨Γ₀, ⟨hnonneg, hbound, ENNReal.ofReal_lt_top⟩, ?_, ?_⟩
  · intro lam hlam
    refine ⟨hscale lam hlam, ?_⟩
    rw [DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth_scale g₀ o hlam]
    exact mul_le_mul_of_nonneg_left hbound hlam.le
  · intro H h0 e he horient parameters cutoff terminal
    refine ⟨fun t => ⟨historyWidth_nonneg H h0 terminal t, ENNReal.ofReal_lt_top⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [historyWidth_initial_eq_of_isometry g₀ o H h0 e he horient terminal]
      exact hbound
    · exact fun t ht => historyWidth_continuousAt_of_not_event H h0 terminal t ht
    · exact fun i => historyWidth_event_jump H parameters cutoff h0 terminal i
    · exact fun i _ => historyWidth_rightContinuousAt_event H h0 terminal i

theorem initialIdentification_riemannianEDist_eq (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (H : EventData.ObservedHistory.{u}) (d : InitialIdentification P g H) (x y : P.Carrier) :
    riemannianEDistOf (H.initialMetric 0) (d.map x) (d.map y) =
      riemannianEDistOf g x y := by
  exact riemannianEDist_eq_of_diffeomorph_metric_pullback g (H.initialMetric 0)
    d.map d.metric_eq x y

theorem initialIdentification_fundamentalClass (P : ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric)
    (H : EventData.ObservedHistory.{u}) (d : InitialIdentification P g H) :
    integralHomologyMap 3 (d.map : C(P.Carrier, (H.stage 0).Carrier))
      (ThreeManifold.fundamentalClass P.orientation) = ThreeManifold.fundamentalClass (H.stage 0).orientation := by
  exact ThreeManifold.fundamentalClass_natural_diffeomorph P.orientation (H.stage 0).orientation d.map d.positive

theorem initialIdentification_components_simplyConnected
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (g : P.Metric)
    (H : EventData.ObservedHistory.{u}) (d : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier) :
    SimplyConnectedSpace ((H.stage 0).component c).Carrier := by
  let : ConnectedSpace (H.stage 0).Carrier :=
    d.map.toHomeomorph.connectedSpace_iff.mp inferInstance
  let : SimplyConnectedSpace (H.stage 0).Carrier :=
    d.map.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  let d : ((H.stage 0).component c).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯
      (H.stage 0).Carrier :=
    DifferentialGeometry.Topology.Manifold.connectedComponentDiffeomorph
      DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier c
  exact d.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem rfs_initial_width_data (P : ThreeManifold.EventData.OrientedThreeStage.{u})
    [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier] (g₀ : P.Metric) :
    ∃ Γ₀ : DifferentialGeometry.Topology.LoopSpace.RegularRepresentative (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (positiveFreeContractibleClass P.orientation),
      let A := DifferentialGeometry.Geometry.MinimalSurface.Width.familyMaximum g₀ Γ₀.1
      (0 ≤ DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ P.orientation ∧ DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth g₀ P.orientation ≤ A ∧
        ENNReal.ofReal A < ⊤) ∧
      (∀ (lam : ℝ) (hlam : 0 < lam),
        DifferentialGeometry.Geometry.MinimalSurface.Width.familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * A ∧
        DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (scaleMetric lam hlam g₀) P.orientation ≤ lam * A ∧
        ∀ (H : EventData.ObservedHistory.{u}) (d : InitialIdentification P (scaleMetric lam hlam g₀) H)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          historyWidth H
            (initialIdentification_components_simplyConnected P (scaleMetric lam hlam g₀) H d)
            terminal (historyStageTime H 0) ≤ lam * A) ∧
      ∀ (H : EventData.ObservedHistory.{u}) (d : InitialIdentification P g₀ H),
        let h0 := initialIdentification_components_simplyConnected P g₀ H d
        ∀ (parameters : CutoffParameters)
          (_cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          (∀ t, 0 ≤ historyWidth H h0 terminal t ∧
            ENNReal.ofReal (historyWidth H h0 terminal t) < ⊤) ∧
          historyWidth H h0 terminal (historyStageTime H 0) ≤ A ∧
          (∀ t, (∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) →
            ContinuousAt (historyWidth H h0 terminal) t) ∧
          (∀ i : Fin H.eventCount,
            ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
              liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
                (𝓝[<] (historyStageTime H i.succ))) ∧
          ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
            ContinuousWithinAt (historyWidth H h0 terminal)
              (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  obtain ⟨Γ₀, hbound, hscale, hhistory⟩ := rfs_initial_width_data_of_homeomorph g₀ P.orientation
  refine ⟨Γ₀, hbound, ?_, ?_⟩
  · intro lam hlam
    refine ⟨(hscale lam hlam).1, (hscale lam hlam).2, ?_⟩
    intro H d terminal
    rw [historyWidth_initial_eq_of_isometry (scaleMetric lam hlam g₀) P.orientation H
      (initialIdentification_components_simplyConnected P (scaleMetric lam hlam g₀) H d)
      d.map.toHomeomorph
      (initialIdentification_riemannianEDist_eq P (scaleMetric lam hlam g₀) H d)
      (initialIdentification_fundamentalClass P (scaleMetric lam hlam g₀) H d) terminal]
    exact (hscale lam hlam).2
  · intro H d
    dsimp only
    intro parameters cutoff terminal
    exact hhistory H (initialIdentification_components_simplyConnected P g₀ H d)
      d.map.toHomeomorph (initialIdentification_riemannianEDist_eq P g₀ H d)
      (initialIdentification_fundamentalClass P g₀ H d) parameters cutoff terminal

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Width
