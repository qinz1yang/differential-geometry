module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure InitialIdentification (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (H : EventData.ObservedHistory.{u}) where
  map : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ (H.stage 0).Carrier
  positive : DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation P.orientation (H.stage 0).orientation map
  metric_eq : ∀ x : P.Carrier, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
    (H.initialMetric 0).inner (map x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel map x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel map x w) = g.inner x v w

namespace ObservedHistory

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : EventData.ObservedHistory.{u} where
  horizon := 0
  horizon_nonneg := le_rfl
  eventCount := 0
  time := fun _ => 0
  time_strictMono := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  time_zero := rfl
  time_le_horizon := le_rfl
  stage := fun _ => P
  initialMetric := fun _ => g
  event i := Fin.elim0 i
  event_initial i := Fin.elim0 i
  event_output i := Fin.elim0 i
  finalSlab h := False.elim ((lt_irrefl (0 : ℝ)) h)
  final_initial h := False.elim ((lt_irrefl (0 : ℝ)) h)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.incoming_nonempty (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) :
    Nonempty (H.stage i.castSucc).Carrier :=
  (H.event i).transition.source_nonempty

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.empty_stage_is_last (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) [IsEmpty (H.stage j).Carrier] :
    j = Fin.last H.eventCount := by
  apply Fin.ext
  by_contra hne
  change j.val ≠ H.eventCount at hne
  have hj : j.val < H.eventCount := by
    have hbound := j.isLt
    omega
  let i : Fin H.eventCount := ⟨j.val, hj⟩
  have he : i.castSucc = j := Fin.ext rfl
  have hn : Nonempty (H.stage j).Carrier := he ▸ H.incoming_nonempty i
  exact not_nonempty_iff.mpr inferInstance hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_eq_zero_of_horizon_zero (H : EventData.ObservedHistory.{u})
    (horizon_zero : H.horizon = 0) : H.eventCount = 0 := by
  by_contra hne
  have hn : 0 < H.eventCount := Nat.pos_of_ne_zero hne
  have htime : H.time 0 < H.time (Fin.last H.eventCount) :=
    H.time_strictMono (by simpa only [Fin.lt_def, Fin.val_zero, Fin.val_last] using hn)
  rw [H.time_zero] at htime
  have hle := H.time_le_horizon
  rw [horizon_zero] at hle
  exact (not_lt_of_ge hle) htime

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

section EventRetainedMapsSource

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldTerminal_isSmoothEmbedding :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ E.oldTerminal := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    _ E.oldTerminal ?_
  convert E.old_induced using 1
  funext x
  exact E.oldTerminal_eq x

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.contMDiff_oldInclusion :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    letI : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
      E.transition.coreCharts
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x : E.old => x.1) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
    E.transition.coreCharts
  intro x
  have hcore := E.transition.core_induced.isImmersion.isImmersionAt x.1
  rw [ContMDiffAt.iff_comp_isImmersionAt hcore]
  exact ⟨continuous_subtype_val.continuousAt, E.old_induced.contMDiff.contMDiffAt⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.contMDiff_oldOutput :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    ContMDiff (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ E.oldOutput := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
    E.transition.coreCharts
  have hcomp : ContMDiff (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : E.old =>
        E.transition.presentation (E.transition.trace.capping.coreInclusion x.1)) :=
    E.transition.presentation.contMDiff.comp
      (E.transition.core_inclusion_smooth.contMDiff.comp E.contMDiff_oldInclusion)
  have hfun : ((Sum.inl : Q.Carrier → Q.Carrier ⊕ E.discarded.Carrier) ∘ E.oldOutput) =
      (fun x : E.old =>
        E.transition.presentation (E.transition.trace.capping.coreInclusion x.1)) := by
    funext x
    rw [Function.comp_apply, E.transition.presentation_eq, E.oldOutput_eq]
  intro x
  rw [ContMDiffAt.iff_comp_isImmersionAt
    ((IsSmoothEmbedding.sumInl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier)
      (M' := E.discarded.Carrier)).isImmersion.isImmersionAt (E.oldOutput x))]
  exact ⟨E.oldOutput.continuous.continuousAt, hfun ▸ hcomp.contMDiffAt⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldTerminal_mfderiv_bijective (x : E.old) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldTerminal x) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  exact DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldTerminal x
    (E.oldTerminal_isSmoothEmbedding.isImmersion.isImmersionAt x) rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldOutput_mfderiv_bijective (x : E.old) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldOutput x) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let D := mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldOutput x
  have hinj : Function.Injective D := by
    intro v w hvw
    have hv : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have heq := E.old_metric_eq x (v - w) (v - w)
    change D (v - w) = 0 at hv
    rw [hv] at heq
    have hzero : mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldTerminal x (v - w) = 0 := by
      by_contra hne
      have hpos := E.terminal.metric.pos (E.oldTerminal x)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.oldTerminal x (v - w)) hne
      simp only [map_zero] at heq
      exact (ne_of_gt hpos) heq
    exact sub_eq_zero.mp ((E.oldTerminal_mfderiv_bijective x).injective
      (hzero.trans (map_zero _).symm))
  exact D.toLinearMap.linearEquivOfInjective hinj rfl |>.bijective

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.oldOutput_isClosedEmbedding : _root_.Topology.IsClosedEmbedding E.oldOutput := by
  let : CompactSpace E.old := isCompact_iff_compactSpace.mp E.old_compact
  exact E.oldOutput.continuous.isClosedEmbedding E.oldOutput_injective

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end EventRetainedMapsSource
