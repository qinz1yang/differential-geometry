module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Metric.Family.ChartSmoothness
import all Mathlib.Geometry.Manifold.Immersion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    [IsEmpty Q.Carrier] : X.trace.retainedCore = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨q, -⟩
  exact isEmptyElim q

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCoreOpens_isEmpty (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    [IsEmpty Q.Carrier] : IsEmpty (X.retainedCoreOpens : Type u) := by
  refine ⟨fun x => ?_⟩
  exact Set.eq_empty_iff_forall_notMem.mp (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X) x.1 x.2

end SmoothCutCapTransition

namespace OrientedThreeStage

variable (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricOfIsEmpty [IsEmpty P.Carrier] : P.Metric where
  inner := fun x => isEmptyElim x
  symm := fun x => isEmptyElim x
  pos := fun x => isEmptyElim x
  isVonNBounded := fun x => isEmptyElim x
  contMDiff := fun x => isEmptyElim x

end OrientedThreeStage

namespace TubeSystem

abbrev _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofEmptyIndex (M : Type*) [TopologicalSpace M] : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M where
  Index := PEmpty
  finiteIndex := inferInstance
  tube := fun a => PEmpty.elim a
  embedding := fun a => PEmpty.elim a
  disjoint := fun a => PEmpty.elim a

end TubeSystem

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace D] [TopologicalSpace N]

def _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofEmptyTubes (h : M ≃ₜ N) (e : N ≃ₜ Q ⊕ D) (hD : Nonempty D) :
    DifferentialGeometry.Topology.ThreeManifold.CutCapTopology M Q D N where
  tubes := DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofEmptyIndex M
  capping :=
    { coreInclusion := (⟨(h : M → N), h.continuous_toFun⟩ : C(M, N)).comp
        ⟨Subtype.val, continuous_subtype_val⟩
      coreEmbedding := h.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      cap := fun b => PEmpty.elim b.1
      capEmbedding := fun b => PEmpty.elim b.1
      attaching := fun b => PEmpty.elim b.1
      boundary_eq := fun b => PEmpty.elim b.1
      exhaustive := by
        rw [Set.iUnion_eq_empty.mpr (fun b => PEmpty.elim b.1), Set.union_empty]
        exact Set.range_eq_univ.mpr fun n => by
          obtain ⟨m, rfl⟩ := h.surjective n
          exact ⟨⟨m, by rw [DifferentialGeometry.Topology.ThreeManifold.TubeSystem.core_eq_univ_of_isEmpty]; exact Set.mem_univ m⟩, rfl⟩
      core_cap_intersection := fun b => PEmpty.elim b.1
      cap_disjoint := fun b => PEmpty.elim b.1 }
  presentation := e
  nontrivial := Or.inr hD

end CutCapTopology

private theorem localFrame_eq_chartVector (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (p x : P.Carrier)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)
    (i : Fin 3) :
    (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).localFrame
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i x = P.chartVector p x i := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  change _ = (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).symmL ℝ x _
  rw [Trivialization.symmL_apply _ hx]
  simp only [Trivialization.basisAt, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, Trivialization.linearEquivAt_symm_apply]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.of_jointSmoothOn {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : ℝ → P.Metric} {J : Set ℝ}
    (h : ∀ t ∈ J, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
        (fun q : ℝ × P.Carrier =>
          (⟨q.2, (g q.1).inner q.2⟩ :
            TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
              (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ]
                ℝ)))
        (V ×ˢ univ)) : P.MetricSmoothUpTo g J := by
  intro p t ht
  obtain ⟨V, hV, htV, hsm⟩ := h t ht
  let e := trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨e.baseSet, e.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' p, subset_rfl,
    V, hV, htV,
    (fun z i j => (g z.1).inner z.2 (e.localFrame b i z.2) (e.localFrame b j z.2)), ?_, ?_⟩
  · intro i j
    exact DifferentialGeometry.contMDiffOn_inner_localFrame_of_contMDiffOn_inner
      (b := b) g hsm p i j
  · intro s _ x hx i j
    change (g s).inner x (e.localFrame b i x) (e.localFrame b j x) =
      (g s).inner x (P.chartVector p x i) (P.chartVector p x j)
    exact congrArg₂ (fun v w => (g s).inner x v w)
      (localFrame_eq_chartVector P p x hx i) (localFrame_eq_chartVector P p x hx j)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.const (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (J : Set ℝ) : P.MetricSmoothUpTo (fun _ => g) J := by
  apply DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.of_jointSmoothOn (P := P) (g := fun _ => g) (J := J)
  intro t ht
  refine ⟨univ, isOpen_univ, mem_univ t, ?_⟩
  exact (g.contMDiff.comp contMDiff_snd).contMDiffOn

namespace OrientedThreeStage

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.ofConst (g : P.Metric)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g x v w = 0)
    {a b : ℝ} (hab : a < b) : P.ClosedSlab a b where
  lt := hab
  flow := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const g

  equation := isSolutionOn_const_of_ricciTensor_eq_zero g hric _
  smoothUpTo := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.const P g (Icc a b)

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.ofConst (g : P.Metric)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g x v w = 0)
    {a b : ℝ} (hab : a < b) : P.IncomingSlab a b where
  lt := hab
  flow := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const g

  equation := isSolutionOn_const_of_ricciTensor_eq_zero g hric _
  smoothUpTo := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.const P g (Ico a b)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_ricciTensor_eq_zero (g : P.Metric)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g x v w = 0)
    {a b : ℝ} (hab : a < b) :
    ∃ G : P.IncomingSlab a b, Nonempty G.TerminalLimitMetric := by
  let G0 := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.ofConst (P := P) g hric hab
  exact ⟨G0.restrictIncoming le_rfl G0.lt le_rfl,
    ⟨DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.endpointTerminalLimitMetric P G0⟩⟩

end OrientedThreeStage

namespace MetricCutCapEvent

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.ofEmptyOutput (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric) (out : Q.Metric) :
    EventData.MetricCutCapEvent P Q a s :=
  let C0 : ChartedSpace (EuclideanHalfSpace 3) (↥(∅ : Set X.trace.tubes.core)) :=
    ChartedSpace.empty (EuclideanHalfSpace 3) (↥(∅ : Set X.trace.tubes.core))
  let S0 : IsManifold (𝓡∂ 3) ∞ (↥(∅ : Set X.trace.tubes.core)) :=
    { compatible := by intro e _ he _; exact he.elim }
  letI := C0
  letI := S0
  { discarded := D
    capped := N
    transition := X
    incoming := G
    terminal := L
    outputMetric := out
    old := ∅
    old_compact := isCompact_empty
    old_retained := Set.empty_subset _
    oldCharts := C0
    oldSmooth := S0
    old_induced :=
      { isImmersion := by
          exact ⟨PUnit, inferInstance, inferInstance,
            fun (x : ↥(∅ : Set X.trace.tubes.core)) => (x.2 : False).elim⟩
        isEmbedding := Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal }
    oldTerminal :=
      ⟨fun x => (x.2 : False).elim, continuous_iff_continuousAt.mpr fun x => (x.2 : False).elim⟩
    oldTerminal_eq := fun x => (x.2 : False).elim
    oldOutput :=
      ⟨fun x => (x.2 : False).elim, continuous_iff_continuousAt.mpr fun x => (x.2 : False).elim⟩
    oldOutput_eq := fun x => (x.2 : False).elim
    old_metric_eq := fun x => (x.2 : False).elim
    old_contains_outside := fun _ hx _ => by
      rw [DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X] at hx
      exact hx
    every_child_meets_old := fun c => by
      obtain ⟨q, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim q }

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.nonempty_iff_of_isEmpty_output [IsEmpty Q.Carrier] :
    Nonempty (EventData.MetricCutCapEvent P Q a s) ↔
      ∃ (D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
        (G : P.IncomingSlab a s),
        Nonempty G.TerminalLimitMetric ∧ X.trace.retainedCore = ∅ := by
  constructor
  · rintro ⟨E⟩
    exact ⟨E.discarded, E.capped, E.transition, E.incoming, ⟨E.terminal⟩,
      DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty E.transition⟩
  · rintro ⟨D, N, X, G, hL, -⟩
    exact ⟨EventData.MetricCutCapEvent.ofEmptyOutput X G hL.some (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricOfIsEmpty Q)⟩

end MetricCutCapEvent
namespace OrientedThreeStage

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.nonempty_metricCutCapEvent_of_isEmpty_output_of_ricciTensor_eq_zero
    {Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (g : P.Metric)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g x v w = 0)
    {a b : ℝ} (hab : a < b) : Nonempty (EventData.MetricCutCapEvent P Q a b) := by
  obtain ⟨G, hG⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_ricciTensor_eq_zero
      (P := P) g hric hab
  exact (EventData.MetricCutCapEvent.nonempty_iff_of_isEmpty_output (P := P) (Q := Q)
    (a := a) (s := b)).mpr
    ⟨D, N, X, G, hG, DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X⟩

end OrientedThreeStage

namespace RetainedCoreEvent

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

def ofEmptyOutput (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric) (out : Q.Metric) :
    RetainedCoreEvent P Q a s :=
  letI : IsEmpty (X.retainedCoreOpens : Type u) :=
    DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCoreOpens_isEmpty X
  { discarded := D
    capped := N
    transition := X
    incoming := G
    terminal := L
    outputMetric := out
    oldTerminal :=
      ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩
    oldTerminal_eq := fun x => isEmptyElim x
    oldOutput :=
      ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩
    oldOutput_eq := fun x => isEmptyElim x
    old_metric_eq := fun x _ _ => isEmptyElim x
    every_child_meets_old := fun c => by
      obtain ⟨q, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim q }

theorem nonempty_iff_of_isEmpty_output [IsEmpty Q.Carrier] :
    Nonempty (RetainedCoreEvent P Q a s) ↔
      ∃ (D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
        (G : P.IncomingSlab a s),
        Nonempty G.TerminalLimitMetric ∧ X.trace.retainedCore = ∅ := by
  constructor
  · rintro ⟨E⟩
    exact ⟨E.discarded, E.capped, E.transition, E.incoming, ⟨E.terminal⟩,
      DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty E.transition⟩
  · rintro ⟨D, N, X, G, hL, -⟩
    exact ⟨ofEmptyOutput X G hL.some (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricOfIsEmpty Q)⟩

end RetainedCoreEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
