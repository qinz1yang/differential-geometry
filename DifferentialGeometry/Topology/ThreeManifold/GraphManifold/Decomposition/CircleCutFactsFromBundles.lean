module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionFromBundles
public import DifferentialGeometry.Topology.Manifold.Boundary.Interior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundleChartTrivialization
public import DifferentialGeometry.Topology.FiberBundle.Proper
public import DifferentialGeometry.Topology.Compactness.Opens

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace CircleBundle

variable (R : CircleBundle W)

private theorem isCompact_preimage_proj {K : Set R.Base} (hK : IsCompact K) :
    IsCompact (R.proj ⁻¹' K) := by
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  exact DifferentialGeometry.Topology.FiberBundle.isCompact_preimage_of_locallyTrivial
    (fun b => by
      refine ⟨R.neighborhood b, (R.neighborhood b).isOpen.mem_nhds (R.mem_neighborhood b), ?_⟩
      exact ⟨(R.trivialization b).toHomeomorph, fun x => R.projection_trivialization b x⟩) hK

theorem isCompact_preimage_nbhd (c : R.Base) {K : Set R.Base} (hK : IsCompact K)
    (hKN : K ⊆ R.neighborhood c) :
    IsCompact (Subtype.val '' (R.proj ⁻¹' K) : Set W.Carrier) := by
  let _ := hKN
  exact (R.isCompact_preimage_proj hK).image continuous_subtype_val

theorem proj_proper {K : Set R.Base} (hK : IsCompact K) :
    IsCompact (Subtype.val '' (R.proj ⁻¹' K) : Set W.Carrier) :=
  (R.isCompact_preimage_proj hK).image continuous_subtype_val

end CircleBundle

section CircleFacts

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
  (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
  (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
  (hfaces : Disjoint (frontier K₃) Sl.facePoints)

def circleCutFacts_ofBundles
    (hsat : (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).M₃ =
      (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).circleRegion) :
    CircleCutFacts (SmoothDecompositionGeometry.ofBundles Z C Sl P R)
      (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces) where
  neighborhood c := R.stageNeighborhood ⊤ c
  mem_neighborhood c := R.mem_stageNeighborhood ⊤ c
  trivialization c := R.stageTrivialization ⊤ c
  projection_trivialization c x := R.stageProjection_trivialization ⊤ c x
  proper K hK' := by
    have hc : IsCompact (Subtype.val '' K : Set R.Base) := hK'.image continuous_subtype_val
    have h := R.proj_proper hc
    have heq := image_restrictTop (SmoothSubmersion.ofCircleBundle R)
      (fun y => R.proj y ∈ Subtype.val '' K)
    have hset : Subtype.val '' {x : (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃
        hreq hfaces).circleSource |
          ((SmoothDecompositionGeometry.ofBundles Z C Sl P R).circle.restrictProj
          (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).circleBaseOpen)
            x ∈ K} = Subtype.val '' {x : R.domain | R.proj x ∈ Subtype.val '' K} := by
      refine Eq.trans ?_ heq
      congr 1
      ext x
      simp only [mem_ofPred_eq]
      exact (Subtype.val_injective.mem_set_image).symm
    exact Eq.mpr (congrArg IsCompact (by exact hset)) h
  cbase_compact := DifferentialGeometry.Topology.isCompact_preimage_top R.cbase_compact
  saturation := hsat

end CircleFacts

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
