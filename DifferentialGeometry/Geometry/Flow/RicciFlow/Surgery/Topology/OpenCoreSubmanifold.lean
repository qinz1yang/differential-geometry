module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CoreTopology
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace D] [TopologicalSpace N]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.retainedCore_isOpen (E : ThreeManifold.CutCapTopology M Q D N) : IsOpen E.retainedCore := by
  have hset : E.retainedCore =
      E.capping.coreInclusion ⁻¹' (E.presentation ⁻¹' Set.range (Sum.inl : Q → Q ⊕ D)) := by
    ext x
    simp only [ThreeManifold.CutCapTopology.retainedCore, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
    constructor <;> rintro ⟨q, hq⟩ <;> exact ⟨q, hq.symm⟩
  rw [hset]
  exact (isOpen_range_inl.preimage E.presentation.continuous).preimage
    E.capping.coreInclusion.continuous

end CutCapTopology

def IsOpenCoreSubmanifold {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) (old : Type u) [oldTop : TopologicalSpace old]
    [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    (ι : old → X.trace.tubes.core) : Prop :=
  letI : TopologicalSpace old := oldTop
  letI : ChartedSpace (EuclideanHalfSpace 3) old := oldCharts
  letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  ∃ U : TopologicalSpace.Opens X.trace.tubes.core,
    ∃ Ψ : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) old U ∞,
      ∀ x : old, (Ψ x : X.trace.tubes.core) = ι x

namespace SmoothCutCapTransition

variable {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}

abbrev _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreOpensCharts (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    (U : TopologicalSpace.Opens X.trace.tubes.core) :
    ChartedSpace (EuclideanHalfSpace 3) ↥U :=
  @TopologicalSpace.Opens.instChartedSpace (EuclideanHalfSpace 3)
    (↥X.trace.tubes.core) _ _ X.coreCharts U

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreInclusion_isSmoothEmbedding_of_isOpenCoreSubmanifold
    (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) {old : Type u} [oldTop : TopologicalSpace old]
    [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    [oldSmooth : IsManifold (𝓡∂ 3) ∞ old]
    (ι : old → X.trace.tubes.core) (h : IsOpenCoreSubmanifold X old ι) :
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : old => X.trace.capping.coreInclusion (ι x)) := by
  obtain ⟨U, Ψ, hΨ⟩ := h
  exact X.coreInclusion_isSmoothEmbedding_of_diffeomorph (old := old) ι U Ψ hΨ

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.isOpenCoreSubmanifold_of_opens (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    (U : TopologicalSpace.Opens X.trace.tubes.core) :
    IsOpenCoreSubmanifold (X := X) (old := ↥U) (oldTop := inferInstance)
      (oldCharts := X.coreOpensCharts U) (Subtype.val) := by
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  exact ⟨U, Diffeomorph.refl (𝓡∂ 3) ↥U ∞, fun _ => rfl⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.isOpenCoreSubmanifold_retainedCore (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    IsOpenCoreSubmanifold (X := X)
      (old := ↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
        TopologicalSpace.Opens X.trace.tubes.core))
      (oldTop := inferInstance)
      (oldCharts := X.coreOpensCharts
        ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩) (Subtype.val) :=
  X.isOpenCoreSubmanifold_of_opens ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreInclusion_isSmoothEmbedding_retainedCore (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : (↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
          TopologicalSpace.Opens X.trace.tubes.core)) =>
        X.trace.capping.coreInclusion x.1) := by
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  let coreSmooth : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
  exact X.coreInclusion_isSmoothEmbedding_of_isOpenCoreSubmanifold
    (old := ↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
      TopologicalSpace.Opens X.trace.tubes.core))
    (oldCharts := X.coreOpensCharts ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩)
    Subtype.val X.isOpenCoreSubmanifold_retainedCore

end SmoothCutCapTransition

namespace MetricCutCapEvent

variable {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.coreCompatibility (E : EventData.MetricCutCapEvent P Q a s) : Prop :=
  IsOpenCoreSubmanifold (X := E.transition) (old := E.old) (oldTop := inferInstance)
    (oldCharts := E.oldCharts) (fun x : E.old => x.1)

variable (E : EventData.MetricCutCapEvent P Q a s)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.isEmbedding_coreInclusion_old :
    Topology.IsEmbedding
      (fun x : E.old => E.transition.trace.capping.coreInclusion x.1) :=
  E.transition.trace.capping.coreEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.coreInclusion_isSmoothEmbedding_of_coreCompatibility (h : E.coreCompatibility) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : E.old => E.transition.trace.capping.coreInclusion x.1) := by
  let oldCharts : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let oldSmooth : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  exact E.transition.coreInclusion_isSmoothEmbedding_of_isOpenCoreSubmanifold
    (old := E.old) (oldCharts := E.oldCharts) (oldSmooth := E.oldSmooth)
    (fun x : E.old => x.1) h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.isOpen_old_of_coreCompatibility (h : E.coreCompatibility) :
    IsOpen (E.old : Set E.transition.trace.tubes.core) := by
  let oldCharts : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3)
    E.transition.trace.tubes.core := E.transition.coreCharts
  obtain ⟨U, Ψ, hΨ⟩ := h
  have hrange : Set.range (fun x : E.old => (x.1 : E.transition.trace.tubes.core)) =
      (U : Set E.transition.trace.tubes.core) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hΨ x ▸ (Ψ x).2
    · intro hy
      obtain ⟨x, hx⟩ := Ψ.surjective ⟨y, hy⟩
      refine ⟨x, ?_⟩
      have h1 : ((Ψ x : ↥U) : E.transition.trace.tubes.core) = y := congrArg Subtype.val hx
      rwa [hΨ x] at h1
  have hold : (E.old : Set E.transition.trace.tubes.core) =
      Set.range (fun x : E.old => (x.1 : E.transition.trace.tubes.core)) := by
    rw [Subtype.range_val]
  rw [hold, hrange]
  exact U.2

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def IsEmbeddedCoreSubmanifold {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) (old : Type u) [oldTop : TopologicalSpace old]
    [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    (ι : old → X.trace.tubes.core) : Prop :=
  letI : TopologicalSpace old := oldTop
  letI : ChartedSpace (EuclideanHalfSpace 3) old := oldCharts
  letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ ι

theorem IsEmbeddedCoreSubmanifold.of_isOpenCoreSubmanifold {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) {old : Type u} [oldTop : TopologicalSpace old]
    [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    [oldSmooth : IsManifold (𝓡∂ 3) ∞ old]
    (ι : old → X.trace.tubes.core) (h : IsOpenCoreSubmanifold X old ι) :
    IsEmbeddedCoreSubmanifold X old ι := by
  classical
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  let coreSmooth : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
  obtain ⟨U, Ψ, hΨ⟩ := h
  have hbase : IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞
      (Subtype.val : U → X.trace.tubes.core) := IsSmoothEmbedding.of_opens U
  have hcomp := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := 𝓡∂ 3)
    (f := (Subtype.val : U → X.trace.tubes.core)) hbase Ψ
  have hfun : ((Subtype.val : U → X.trace.tubes.core) ∘ ⇑Ψ) = ι := funext fun x => hΨ x
  change IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ ι
  exact hfun ▸ hcomp

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreInclusion_isSmoothEmbedding_of_isEmbeddedCoreSubmanifold
    {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}} (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) {old : Type u}
    [oldTop : TopologicalSpace old] [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    (ι : old → X.trace.tubes.core) (h : IsEmbeddedCoreSubmanifold X old ι) :
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : old => X.trace.capping.coreInclusion (ι x)) := by
  classical
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  have hι : IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ ι := h
  exact IsSmoothEmbedding.comp_of_smoothBoundary
    (I := 𝓡∂ 3) (J := 𝓡∂ 3) (J' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (f := ι) (g := X.trace.capping.coreInclusion) X.core_inclusion_smooth hι

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.isEmbeddedCoreSubmanifold_retainedCore
    {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}} (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    IsEmbeddedCoreSubmanifold (X := X)
      (old := ↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
        TopologicalSpace.Opens X.trace.tubes.core))
      (oldTop := inferInstance)
      (oldCharts := X.coreOpensCharts
        ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩) (Subtype.val) := by
  classical
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  let coreSmooth : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
  exact IsEmbeddedCoreSubmanifold.of_isOpenCoreSubmanifold (X := X) (old := ↥(⟨X.trace.retainedCore,
      X.trace.retainedCore_isOpen⟩ : TopologicalSpace.Opens X.trace.tubes.core))
    (oldCharts := X.coreOpensCharts ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩)
    (oldSmooth := inferInstance) (Subtype.val) X.isOpenCoreSubmanifold_retainedCore

theorem exists_isEmbeddedCoreSubmanifold {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    ∃ (old : Type u) (oldTop : TopologicalSpace old)
      (oldCharts : ChartedSpace (EuclideanHalfSpace 3) old) (ι : old → X.trace.tubes.core),
      @IsEmbeddedCoreSubmanifold P Q D N X old oldTop oldCharts ι :=
  ⟨↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
      TopologicalSpace.Opens X.trace.tubes.core),
    inferInstance, X.coreOpensCharts _, Subtype.val,
    X.isEmbeddedCoreSubmanifold_retainedCore⟩

theorem contMDiffAt_oldInclusion {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (x : E.old) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    letI : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
      E.transition.coreCharts
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun y : E.old => y.1) x := by
  classical
  let oldCharts : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
    E.transition.coreCharts
  have hcore := E.transition.core_induced.isImmersion.isImmersionAt (x.1)
  rw [ContMDiffAt.iff_comp_isImmersionAt hcore]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  exact E.old_induced.contMDiff.contMDiffAt

namespace MetricCutCapEvent

variable {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.isEmbeddedCoreSubmanifold_of_coreCompatibility (E : EventData.MetricCutCapEvent P Q a s)
    (h : E.coreCompatibility) :
    IsEmbeddedCoreSubmanifold (X := E.transition) (old := E.old) (oldTop := inferInstance)
      (oldCharts := E.oldCharts) (fun x : E.old => x.1) := by
  classical
  let oldCharts : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let oldSmooth : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  exact IsEmbeddedCoreSubmanifold.of_isOpenCoreSubmanifold (X := E.transition) (old := E.old)
    (oldCharts := E.oldCharts) (oldSmooth := E.oldSmooth) (fun x : E.old => x.1) h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.coreInclusion_isSmoothEmbedding_of_isEmbeddedCoreSubmanifold
    (E : EventData.MetricCutCapEvent P Q a s)
    (h : IsEmbeddedCoreSubmanifold (X := E.transition) (old := E.old) (oldTop := inferInstance)
      (oldCharts := E.oldCharts) (fun x : E.old => x.1)) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : E.old => E.transition.trace.capping.coreInclusion x.1) :=
  E.transition.coreInclusion_isSmoothEmbedding_of_isEmbeddedCoreSubmanifold
    (old := E.old) (oldCharts := E.oldCharts) (fun x : E.old => x.1) h

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
