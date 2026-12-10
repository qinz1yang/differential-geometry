/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactVocabulary.Defs

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

section Vocabulary

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {src srcBd : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}

def CompactCutFrame (C : Set (EuclideanSpace ℝ (Fin 3)))
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src srcBd : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  K.space = C ∧
  K.faces.Finite ∧
  K'.faces.Finite ∧
  IsCombinatorialManifoldWithBoundary 3 K ∧
  IsSubdivision K' K ∧
  CompactLinkCondition K ∧
  (∀ l, IsPLCellOn (boundedDim l) (src l) (srcBd l)) ∧
  (∀ l, srcBd l = ⋃ m ∈ faceCellsInCarrier src l \ {l}, src m) ∧
  (∀ l m, src l ∩ src m = ⋃ k ∈ faceCellsInCarrier src l ∩ faceCellsInCarrier src m, src k) ∧
  (∀ l m, src m ⊆ src l → m = l ∨ boundedDim m < boundedDim l) ∧
  (⋃ l, src l) = C ∪ compactCutNeighborhood src ∧
  (∀ a : CompactArcIndex K K',
    src (.faceArc a) = src (.vertexBall a.1.2) ∩ src (.faceDisk a.1.1)) ∧
  (∀ p : CompactMarkIndex K K',
    src (.markedPoint p) = src (.splitDisk p.1.2) ∩ src (.faceDisk p.1.1)) ∧
  (∀ x : CompactPatchIndex K K',
    src (.patch x) = src (.tetraBall x.1.1) ∩ src (.vertexBall x.1.2)) ∧
  (∀ i : CompactEdgeArcIndex K K',
    src (.edgeArc i) = src (.tetraBall i.1.1) ∩ src (.splitDisk i.1.2)) ∧
  (∀ o : CompactOuterVertexIndex K K', src (.outerFace o) =
    closure (srcBd (.vertexBall o.1) \
      (C ∪ ⋃ e : CompactEdgeIndex K K', src (.splitDisk e)))) ∧
  (∀ q : CompactOuterEdgeIndex K K',
    src (.outerArc q) = closure (srcBd (.splitDisk q.1) \ C)) ∧
  (∀ s : CompactSimplexIndex K 3, src (.faceDisk s) =
    closure (convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      compactCutNeighborhood src)) ∧
  (∀ t : CompactSimplexIndex K 4, src (.tetraBall t) =
    closure (convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      compactCutNeighborhood src)) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → src (.faceDisk s) ∩ src (.vertexBall w) = ∅) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 s.1 → src (.faceDisk s) ∩ src (.splitDisk e) = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → src (.tetraBall t) ∩ src (.vertexBall w) = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 t.1 → src (.tetraBall t) ∩ src (.splitDisk e) = ∅) ∧
  (∀ l, ∃ m, boundedDim m = 3 ∧ src l ⊆ src m) ∧
  (∀ w : CompactVertexIndex K K',
    (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ src (.vertexBall w)) ∧
  (∀ (w : CompactVertexIndex K K') (e : CompactEdgeIndex K K'),
    (src (.vertexBall w) ∩ src (.splitDisk e)).Nonempty → w.1 ⊆ e.1) ∧
  (∀ e : CompactEdgeIndex K K', ∃ w w' : CompactVertexIndex K K', w ≠ w' ∧
    (e.1 : Set (EuclideanSpace ℝ (Fin 3))) =
      (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ∪ (w'.1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
    src (.splitDisk e) = src (.vertexBall w) ∩ src (.vertexBall w')) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    Incident s.1 t.1 → src (.faceDisk s) ⊆ src (.tetraBall t)) ∧
  ∀ s : CompactSimplexIndex K 3, ∃ t : CompactSimplexIndex K 4,
    Incident s.1 t.1

namespace CompactCutFrameData

theorem ofCompactCutFrame
    (hframe : CompactCutFrame C K K' src srcBd) :
    CompactCutFrameData C K K' src srcBd :=
  ⟨hframe.1,
    hframe.2.1,
    hframe.2.2.1,
    hframe.2.2.2.1,
    hframe.2.2.2.2.1,
    hframe.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem toCompactCutFrame
    (d : CompactCutFrameData C K K' src srcBd) :
    CompactCutFrame C K K' src srcBd :=
  ⟨d.carrierEq,
    d.facesFinite,
    d.targetFacesFinite,
    d.isCombinatorialManifoldWithBoundary,
    d.isSubdivision,
    d.linkCondition,
    d.isPLCellOn,
    d.boundaryEq,
    d.interEq,
    d.subsetImpEqOrLt,
    d.iUnionEq,
    d.faceArcEq,
    d.markedPointEq,
    d.patchEq,
    d.edgeArcEq,
    d.outerFaceEq,
    d.outerArcEq,
    d.faceDiskEq,
    d.tetraBallEq,
    d.faceDiskInterVertexBallEqEmpty,
    d.faceDiskInterSplitDiskEqEmpty,
    d.tetraBallInterVertexBallEqEmpty,
    d.tetraBallInterSplitDiskEqEmpty,
    d.existsDimThreeSuperset,
    d.vertexBallSubset,
    d.vertexBallInterSplitDiskNonemptyImpSubset,
    d.splitDiskEqVertexBallInter,
    d.faceDiskSubsetTetraBall,
    d.existsIncidentTetraBall⟩

end CompactCutFrameData

theorem compactCutFrame_iff_data :
    CompactCutFrame C K K' src srcBd ↔
      CompactCutFrameData C K K' src srcBd :=
  ⟨CompactCutFrameData.ofCompactCutFrame,
    CompactCutFrameData.toCompactCutFrame⟩

def CompactGraphFrame (V : Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  compactCutNeighborhood src ⊆ V ∧
  IsPLHomeomorphOn f₁ (compactCutNeighborhood src)
    (f₁ '' compactCutNeighborhood src) ∧
  f₁ '' compactCutNeighborhood src ∈ nhdsSet (h '' compactGraphSkeleton K) ∧
  (∀ x ∈ compactCutNeighborhood src, dist (f₁ x) (h x) < ε / 3) ∧
  (∀ w : CompactVertexIndex K K', h '' (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
    interior (compactVertexBallImage src f₁ w)) ∧
  (∀ (e : CompactEdgeIndex K K') (s : CompactSimplexIndex K 3),
    (compactSplitDiskImage src f₁ e ∩
      h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
      Incident e.1 s.1) ∧
  (∀ (w : CompactVertexIndex K K') (s : CompactSimplexIndex K 3),
    (compactVertexBallImage src f₁ w ∩
      h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
      Incident w.1 s.1) ∧
  (∀ s : CompactSimplexIndex K 3, h '' compactSimplexRim s.1 ⊆
    interior (compactFaceTorus (compactVertexBallImage src f₁) s)) ∧
  (∀ s : CompactSimplexIndex K 3, ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3)),
    IsTopologicalSolidTorus S₁ ∧ IsTopologicalSolidTorus S₂ ∧
    IsCombinatorialSolidTorus
      (compactFaceTorus (compactVertexBallImage src f₁) s) ∧
    S₁ ⊆ interior (compactFaceTorus (compactVertexBallImage src f₁) s) ∧
    compactFaceTorus (compactVertexBallImage src f₁) s ⊆ interior S₂ ∧
    IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) ∧
    IsSpine S₁ (h '' compactSimplexRim s.1)) ∧
  (∀ (w : CompactVertexIndex K K') (t : Finset (EuclideanSpace ℝ (Fin 3))),
    t ∈ K.faces → (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) →
    h '' src (.vertexBall w) ∪ compactVertexBallImage src f₁ w ⊆ interior (H t)) ∧
  CompactExterior K K' h (compactVertexBallImage src f₁)
    (fun s => h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))))

theorem CompactGraphFrame.carriesFundamentalGroupOnto
    {V : Set (EuclideanSpace ℝ (Fin 3))}
    {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    {src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    (s : CompactSimplexIndex K 3) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (h '' compactSimplexRim s.1)
      (compactFaceTorus (compactVertexBallImage src f₁) s) := by
  obtain ⟨-, -, -, -, -, -, -, hrim, hnest, -, -⟩ := hgraph
  obtain ⟨S₁, S₂, hS₁, hS₂, hT, h₁T, hT₂, hshell, hspine⟩ := hnest s
  have hsub := (hrim s).trans interior_subset
  exact carriesFundamentalGroupOnto_of_nestedSolidTorus hsub (Homeomorph.refl _)
    (fun _ => Iff.rfl) hS₁ hS₂ hT h₁T hT₂ hshell hspine hsub

namespace CompactGraphFrameData

theorem ofCompactGraphFrame
    (hframe : CompactGraphFrame V h ε K K' src H f₁) :
    CompactGraphFrameData V h ε K K' src H f₁ :=
  ⟨hframe.1,
    hframe.2.1,
    hframe.2.2.1,
    hframe.2.2.2.1,
    hframe.2.2.2.2.1,
    hframe.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2⟩

theorem toCompactGraphFrame
    (d : CompactGraphFrameData V h ε K K' src H f₁) :
    CompactGraphFrame V h ε K K' src H f₁ :=
  ⟨d.cutNeighborhoodSubset,
    d.isPLHomeomorphOn,
    d.imageMemNhdsSet,
    d.distLt,
    d.vertexBallImageSubset,
    d.splitDiskImageInterFaceNonemptyImpIncident,
    d.vertexBallImageInterFaceNonemptyImpIncident,
    d.rimImageSubsetFaceTorus,
    d.nestedSolidTorus,
    d.vertexBallUnionSubset,
    d.exterior⟩

end CompactGraphFrameData

theorem compactGraphFrame_iff_data :
    CompactGraphFrame V h ε K K' src H f₁ ↔
      CompactGraphFrameData V h ε K K' src H f₁ :=
  ⟨CompactGraphFrameData.ofCompactGraphFrame,
    CompactGraphFrameData.toCompactGraphFrame⟩

end Vocabulary

section Invariants

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

def CompactFaceBallInvariants
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsPLCellOn 3 (fbl s) (fblBd s)) ∧
  (∀ s : CompactSimplexIndex K 3,
    h '' compactSimplexRim s.1 ⊆ interior (fbl s)) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → fbl s ∩ tgtV w = ∅) ∧
  (∀ s s', s ≠ s' → fbl s ∩ fbl s' ⊆ interior (⋃ w, tgtV w)) ∧
  (∀ s, ∀ y ∈ fblBd s ∩ frontier (⋃ w, tgtV w),
    HasPLCrossingAt (fblBd s) (frontier (⋃ w, tgtV w)) y) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ∀ y ∈ fblBd s ∩ tgtEBd e,
      HasPLCurveCrossingOnAt (frontier (⋃ w, tgtV w))
        (fblBd s ∩ frontier (⋃ w, tgtV w)) (tgtEBd e) y) ∧
  (∀ s, CarriesFirstHomologyOnto
    (fblBd s ∩ frontier (compactFaceTorus tgtV s)) (compactFaceTorus tgtV s)) ∧
  (∀ s, (fblBd s ∩ ⋃ e : CompactEdgeIndex K K', tgtEBd e).Finite) ∧
  (∀ s, (compactTraceComponents tgtV fblBd s).Finite) ∧
  (∀ (s : CompactSimplexIndex K 3) (t : CompactSimplexIndex K 4),
    Incident s.1 t.1 → fbl s ⊆ interior (H t.1)) ∧
  CompactExterior K K' h tgtV fbl

namespace CompactFaceBallInvariantsData

theorem ofCompactFaceBallInvariants
    (hframe : CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd) :
    CompactFaceBallInvariantsData K K' h H tgtV tgtEBd fbl fblBd :=
  ⟨hframe.1,
    hframe.2.1,
    hframe.2.2.1,
    hframe.2.2.2.1,
    hframe.2.2.2.2.1,
    hframe.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.1,
    hframe.2.2.2.2.2.2.2.2.2.2⟩

theorem toCompactFaceBallInvariants
    (d : CompactFaceBallInvariantsData K K' h H tgtV tgtEBd fbl fblBd) :
    CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd :=
  ⟨d.isPLCellOn,
    d.rimImageSubset,
    d.vertexBallInterEqEmpty,
    d.overlap,
    d.traceCrossing,
    d.edgeCrossing,
    d.traceCarrying,
    d.edgeCrossingsFinite,
    d.traceComponentsFinite,
    d.faceBallSubsetEnvelope,
    d.exterior⟩

end CompactFaceBallInvariantsData

theorem compactFaceBallInvariants_iff_data :
    CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd ↔
      CompactFaceBallInvariantsData K K' h H tgtV tgtEBd fbl fblBd :=
  ⟨CompactFaceBallInvariantsData.ofCompactFaceBallInvariants,
    CompactFaceBallInvariantsData.toCompactFaceBallInvariants⟩

def CompactFaceEnvelopes
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (env : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsOpen (env s)) ∧
  (∀ s : CompactSimplexIndex K 3,
    h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ env s) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → env s ∩ tgtV w = ∅) ∧
  (∀ s s', s ≠ s' → env s ∩ env s' ⊆ interior (⋃ w, tgtV w)) ∧
  (∀ (s : CompactSimplexIndex K 3) (t : CompactSimplexIndex K 4),
    Incident s.1 t.1 → env s ⊆ interior (H t.1)) ∧
  (∀ s : CompactSimplexIndex K 3, ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
    IsPLBall 3 A ∧ h '' compactSimplexRim s.1 ⊆ interior A ∧
      env s ∩ A ⊆ interior (compactFaceTorus tgtV s)) ∧
  CompactExterior K K' h tgtV (fun s => closure (env s))

def CompactCompression
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Prop :=
  ∃ (w : CompactVertexIndex K K') (Dj Jd : Set (EuclideanSpace ℝ (Fin 3))),
    IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∧ Jd ⊆ fblBd s ∧ Dj ∩ fblBd s = Jd ∧
      (∀ e : CompactEdgeIndex K K', Disjoint Dj (tgtE e)) ∧
      ∀ s' : CompactSimplexIndex K 3, s' ≠ s → Disjoint (Dj \ Jd) (fbl s')

def CompactBigonSlide
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Prop :=
  ∃ (w : CompactVertexIndex K K') (e : CompactEdgeIndex K K')
    (B B' Bb Dj Jd : Set (EuclideanSpace ℝ (Fin 3))),
    IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ tgtVBd w ∧ Bb ⊆ tgtEBd e ∧
      B ∩ (⋃ e' : CompactEdgeIndex K K', tgtE e') = Bb ∧
      IsPLCellOn 1 B' Bb ∧ B' ⊆ tgtEBd e ∧ B ∩ B' = Bb ∧
      IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∩ frontier (⋃ w, tgtV w) ∧ Jd = B ∪ B' ∧
      ∀ s' : CompactSimplexIndex K 3, Disjoint (Dj \ Jd) (fblBd s')

def CompactTrace
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (r : CompactSimplexIndex K 3 → ℕ)
    (J : CompactSimplexIndex K 3 → ℕ → Set (EuclideanSpace ℝ (Fin 3))),
    (∀ s, 0 < r s) ∧
    (∀ s, ∀ i < r s, IsPLSphere 1 (J s i)) ∧
    (∀ s, ∀ i < r s, ∀ j < r s, i ≠ j → Disjoint (J s i) (J s j)) ∧
    (∀ s, fblBd s ∩ frontier (⋃ w : CompactVertexIndex K K', tgtV w) =
      ⋃ i < r s, J s i) ∧
    (∀ s, fblBd s ∩ frontier (compactFaceTorus tgtV s) = ⋃ i < r s, J s i) ∧
    (∀ s, ∀ i < r s, ∀ e : CompactEdgeIndex K K', Incident e.1 s.1 →
      ∃ p, J s i ∩ tgtEBd e = {p}) ∧
    ∀ s, ∀ i < r s, ∀ hsub : J s i ⊆ compactFaceTorus tgtV s,
      integralSingularHomologyMap 1
        (⟨inclusion hsub, continuous_inclusion hsub⟩ :
          C(J s i, compactFaceTorus tgtV s)) ≠ 0

def CompactFaceDiskFamily
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtD tgtDBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtA tgtABd : CompactArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtP : CompactMarkIndex K K' → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsPLCellOn 2 (tgtD s) (tgtDBd s)) ∧
  (∀ s, tgtD s ⊆ fblBd s) ∧
  (∀ s, tgtD s ∩ (⋃ w : CompactVertexIndex K K', tgtV w) = tgtDBd s) ∧
  (∀ s, tgtDBd s ⊆ frontier (⋃ w : CompactVertexIndex K K', tgtV w)) ∧
  (∀ s s', s ≠ s' → Disjoint (tgtD s) (tgtD s')) ∧
  (∀ a, IsPLCellOn 1 (tgtA a) (tgtABd a)) ∧
  (∀ a : CompactArcIndex K K', tgtDBd a.1.1 ∩ tgtV a.1.2 = tgtA a) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → tgtD s ∩ tgtV w = ∅) ∧
  (∀ p, IsPLCellOn 0 (tgtP p) ∅) ∧
  (∀ p : CompactMarkIndex K K', tgtDBd p.1.1 ∩ tgtEBd p.1.2 = tgtP p) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 s.1 → tgtDBd s ∩ tgtEBd e = ∅) ∧
  ∀ a : CompactArcIndex K K',
    tgtABd a = tgtA a ∩ ⋃ e : CompactEdgeIndex K K', tgtE e

def CompactResidualPlus
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtD : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtA : CompactArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtP : CompactMarkIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtR tgtRBd : CompactSimplexIndex K 4 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtX tgtXBd : CompactPatchIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtI tgtIBd : CompactEdgeArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtO tgtOBd : CompactOuterVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtQ tgtQBd : CompactOuterEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  (∀ t, IsPLCellOn 3 (tgtR t) (tgtRBd t)) ∧
  (∀ x, IsPLCellOn 2 (tgtX x) (tgtXBd x)) ∧
  (∀ i, IsPLCellOn 1 (tgtI i) (tgtIBd i)) ∧
  (∀ o, IsPLCellOn 2 (tgtO o) (tgtOBd o)) ∧
  (∀ q, IsPLCellOn 1 (tgtQ q) (tgtQBd q)) ∧
  (∀ x : CompactPatchIndex K K', tgtR x.1.1 ∩ tgtV x.1.2 = tgtX x) ∧
  (∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → tgtR t ∩ tgtV w = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    Incident s.1 t.1 → tgtR t ∩ tgtD s = tgtD s) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    ¬ Incident s.1 t.1 → tgtR t ∩ tgtD s = ∅) ∧
  (∀ t t', t ≠ t' → tgtR t ∩ tgtR t' ⊆ ⋃ s, tgtD s) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtR i.1.1 ∩ tgtE i.1.2 = tgtI i) ∧
  (∀ (t : CompactSimplexIndex K 4) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 t.1 → tgtR t ∩ tgtE e = ∅) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtI i ⊆ tgtEBd i.1.2) ∧
  (∀ t : CompactSimplexIndex K 4, tgtRBd t =
    (⋃ (s : CompactSimplexIndex K 3) (_ : Incident s.1 t.1), tgtD s) ∪
      ⋃ (x : CompactPatchIndex K K') (_ : x.1.1 = t), tgtX x) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtIBd i =
    ⋃ (p : CompactMarkIndex K K')
      (_ : p.1.2 = i.1.2 ∧ Incident p.1.1.1 i.1.1.1), tgtP p) ∧
  (∀ x : CompactPatchIndex K K', tgtXBd x =
    (⋃ (a : CompactArcIndex K K')
      (_ : a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1), tgtA a) ∪
    ⋃ (i : CompactEdgeArcIndex K K')
      (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1), tgtI i) ∧
  (∀ (i : CompactEdgeArcIndex K K') (p : CompactMarkIndex K K'),
    p.1.2 = i.1.2 → tgtP p ⊆ tgtI i → tgtP p ⊆ tgtIBd i) ∧
  (∀ t : CompactSimplexIndex K 4, tgtR t ⊆ H t.1) ∧
  (∀ o : CompactOuterVertexIndex K K', tgtO o =
    closure (tgtVBd o.1 \ ((⋃ e, tgtE e) ∪ ⋃ x, tgtX x))) ∧
  (∀ q : CompactOuterEdgeIndex K K', tgtQ q = closure (tgtEBd q.1 \ ⋃ i, tgtI i)) ∧
  (∀ w : CompactVertexIndex K K', tgtVBd w =
    (⋃ (e : CompactEdgeIndex K K') (_ : w.1 ⊆ e.1), tgtE e) ∪
    (⋃ (x : CompactPatchIndex K K') (_ : x.1.2 = w), tgtX x) ∪
    ⋃ (o : CompactOuterVertexIndex K K') (_ : o.1 = w), tgtO o) ∧
  (∀ e : CompactEdgeIndex K K', tgtEBd e =
    (⋃ (i : CompactEdgeArcIndex K K') (_ : i.1.2 = e), tgtI i) ∪
    ⋃ (q : CompactOuterEdgeIndex K K') (_ : q.1 = e), tgtQ q) ∧
  (∀ o : CompactOuterVertexIndex K K', tgtOBd o =
    (⋃ (a : CompactArcIndex K K')
      (_ : a.1.2 = o.1 ∧
        convexHull ℝ (a.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtA a) ∪
    ⋃ (q : CompactOuterEdgeIndex K K') (_ : o.1.1 ⊆ q.1.1), tgtQ q) ∧
  ∀ q : CompactOuterEdgeIndex K K', tgtQBd q =
    ⋃ (p : CompactMarkIndex K K')
      (_ : p.1.2 = q.1 ∧
        convexHull ℝ (p.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtP p

end Invariants

section Model

theorem IsPLCellOn.isPolyhedron {d : ℕ} {S B : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLCellOn d S B) : IsPolyhedron S := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hS
  exact (isPLOn_iff_isPiecewiseAffineOn.mp hu.isPLOn).isPolyhedron_image
    (IsPLBall.isPolyhedron ⟨r, hr⟩)

theorem isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {N P : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsPLHomeomorphOn f N (f '' N))
    (hP : IsPolyhedron P) (hPN : P ⊆ N) : IsPLHomeomorphInto 3 f P := by
  have hpl : IsPiecewiseAffineOn f P := hf.isPiecewiseAffineOn.mono_of_isPolyhedron hP hPN
  have hinj : InjOn f P := hf.bijOn.injOn.mono hPN
  have hfP : IsPLHomeomorphOn f P (f '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hpl hinj.bijOn_image
  have hinv : IsPLOn 3 3 (Function.invFunOn f P) (f '' P) :=
    isPLOn_iff_isPiecewiseAffineOn.mpr hfP.isPiecewiseAffineOn_invFunOn
  exact ⟨isPLOn_iff_isPiecewiseAffineOn.mpr hpl, hinj,
    fun y hy => ⟨Function.invFunOn f P, hinv y hy, hinj.leftInvOn_invFunOn⟩⟩

theorem exists_isPLBall_subset_interior_dist_lt {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsPLBall 3 C) {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ContinuousOn h C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn p C (p '' C) ∧ p '' C ⊆ interior C ∧
        ∀ x ∈ C, dist (h (p x)) (h x) < δ := by
  exact exists_isPLHomeomorphOn_image_subset_interior_dist_lt
    (d := 3) (by norm_num) (by simp) hC hh hδ

theorem isEmbedding_domRestrict_interior_of_continuousOn_injOn
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hcont : ContinuousOn h C)
    (hinj : InjOn h C) : Topology.IsEmbedding ((interior C).domRestrict h) := by
  exact _root_.isEmbedding_domRestrict_interior_of_continuousOn_injOn hC hcont hinj

end Model

end DifferentialGeometry.Topology.PiecewiseLinear
