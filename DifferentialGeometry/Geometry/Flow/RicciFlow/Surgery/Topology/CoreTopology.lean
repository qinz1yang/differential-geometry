module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingRestriction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction

@[expose] public section

section CoreInclusionRestrictionSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem coreInclusion_isSmoothEmbedding_of_diffeomorph {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N)
    {old : Type u} [TopologicalSpace old] [ChartedSpace (EuclideanHalfSpace 3) old]
    [IsManifold (𝓡∂ 3) ∞ old] (ι : old → X.trace.tubes.core) :
    letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
    letI : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
    ∀ (U : TopologicalSpace.Opens X.trace.tubes.core)
      (Ψ : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) old U ∞),
      (∀ x : old, (Ψ x : X.trace.tubes.core) = ι x) →
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : old => X.trace.capping.coreInclusion (ι x)) := by
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  let coreSmooth : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
  intro U Ψ hΨ
  have hcomp := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U) (N := N.Carrier) (P := old)
    (fun y : U => X.trace.capping.coreInclusion y.1)
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_restrictOpen (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun y : X.trace.tubes.core => X.trace.capping.coreInclusion y) X.core_inclusion_smooth U)
    Ψ
  have hfun : ((fun y : U => X.trace.capping.coreInclusion y.1) ∘ ⇑Ψ) =
      (fun x : old => X.trace.capping.coreInclusion (ι x)) := by
    funext x
    simp only [Function.comp_apply]
    rw [hΨ x]
  rwa [hfun] at hcomp

theorem coreInclusion_isSmoothEmbedding_of_opens {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N)
    (U : TopologicalSpace.Opens X.trace.tubes.core) :
    letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
    letI : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : U => X.trace.capping.coreInclusion x.1) := by
  let coreCharts : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
  let coreSmooth : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
  exact X.coreInclusion_isSmoothEmbedding_of_diffeomorph (old := U) (fun x : U => x.1) U
    (Diffeomorph.refl (𝓡∂ 3) U ∞) (fun _ => rfl)

theorem coreInclusion_isSmoothEmbedding_of_diffeomorph_opens {P Q D N : EventData.OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N)
    (old : Set X.trace.tubes.core) [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
    [oldSmooth : IsManifold (𝓡∂ 3) ∞ old] :
    letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
    letI : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
    ∀ (U : TopologicalSpace.Opens X.trace.tubes.core)
      (Ψ : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) old U ∞),
      (∀ x : old, ((Ψ x : U) : X.trace.tubes.core) = x.1) →
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : old => X.trace.capping.coreInclusion x.1) :=
  X.coreInclusion_isSmoothEmbedding_of_diffeomorph (old := old) (fun x : old => x.1)

end Surgery.SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold

end

end CoreInclusionRestrictionSource

section PuncturedCoreComponentSource

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

namespace TubeSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def componentwiseSimplyConnected : Prop :=
  ∀ c : ConnectedComponents ↥T.puncturedCore, SimplyConnectedSpace (ComponentCarrier c)

theorem componentwiseSimplyConnected_of_simplyConnectedSpace
    [SimplyConnectedSpace ↥T.puncturedCore] : T.componentwiseSimplyConnected := by
  intro c
  have hsub : Subsingleton (ConnectedComponents ↥T.puncturedCore) := inferInstance
  have hset : {x : ↥T.puncturedCore | ConnectedComponents.mk x = c} = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => hsub.elim _ _⟩
  have he : ComponentCarrier c ≃ₜ ↥T.puncturedCore :=
    (Homeomorph.setCongr hset).trans (Homeomorph.Set.univ ↥T.puncturedCore)
  exact he.toHomotopyEquiv.simplyConnectedSpace

theorem componentwiseSimplyConnected_of_isEmpty [IsEmpty T.Index] [SimplyConnectedSpace M] :
    T.componentwiseSimplyConnected :=
  @componentwiseSimplyConnected_of_simplyConnectedSpace M _ T
    ((simplyConnectedSpace_puncturedCore_iff_of_isEmpty T).mpr inferInstance)

end TubeSystem

end DifferentialGeometry.Topology.ThreeManifold

end

end PuncturedCoreComponentSource
