module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry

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

def EdgeHeightSubmersion.ofBundle (P : EdgeBundle W) : EdgeHeightSubmersion W where
  Base := P.Base
  parent := P.source
  parent_interior := P.source_interior
  proj := P.proj
  proj_smooth := P.proj_smooth
  proj_submersion := P.proj_submersion
  height := P.height
  height_smooth := P.height_smooth
  level := P.level

def SmoothSubmersion.ofCircleBundle (R : CircleBundle W) : SmoothSubmersion W 2 where
  Base := R.Base
  parent := R.domain
  parent_interior := R.domain_interior
  proj := R.proj
  proj_smooth := R.proj_smooth
  proj_submersion := R.proj_submersion

def SmoothDecompositionGeometry.ofBundles (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
    (P : EdgeBundle W) (R : CircleBundle W) : SmoothDecompositionGeometry W E where
  zero := Z
  cusp := C
  slim := Sl
  edge := EdgeHeightSubmersion.ofBundle P
  circle := SmoothSubmersion.ofCircleBundle R

def CutChoice.ofBundles (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
    (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
    (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
    (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
    (hfaces : Disjoint (frontier K₃) Sl.facePoints) :
    CutChoice (SmoothDecompositionGeometry.ofBundles Z C Sl P R) where
  K₃ := K₃
  D₃ := D₃
  C₂ := P.cbase
  C₁ := R.cbase
  edgeBaseOpen := ⊤
  circleBaseOpen := ⊤
  K₃_compact := hK
  D₃_compact := hD
  D₃_eq := hD₃
  K₃_req := hreq
  K₃_faces := hfaces
  C₂_sub := fun _ _ => TopologicalSpace.Opens.mem_top _
  C₁_sub := fun _ _ => TopologicalSpace.Opens.mem_top _
  edgeBaseOpen_empty := fun h => (hP.ne_empty h).elim

section Sets

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
  (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
  (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
  (hfaces : Disjoint (frontier K₃) Sl.facePoints)

theorem edgeSet_ofBundles :
    (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).edgeSet =
      P.edgePiece := by
  ext x
  constructor
  · rintro ⟨h, hc, hl⟩
    exact ⟨⟨x, h⟩, ⟨hc, hl⟩, rfl⟩
  · rintro ⟨y, ⟨hc, hl⟩, rfl⟩
    exact ⟨y.2, hc, hl⟩

theorem circleRegion_ofBundles :
    (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).circleRegion =
      R.region := by
  ext x
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨⟨x, h⟩, hc, rfl⟩
  · rintro ⟨y, hc, rfl⟩
    exact ⟨y.2, hc⟩

end Sets

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
