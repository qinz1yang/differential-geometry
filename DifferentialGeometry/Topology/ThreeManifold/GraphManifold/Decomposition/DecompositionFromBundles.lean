module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.Compactness.Opens
public import DifferentialGeometry.Topology.Manifold.Boundary.Interior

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

section EdgeCutFactsFromBundles

set_option autoImplicit false

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsEdgeBundles : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem mfderiv_restrictProj_apply {k : ℕ} (Q : SmoothSubmersion W k)
    (V : TopologicalSpace.Opens Q.Base) (x : Q.restrictParent V)
    (v : TangentSpace W.model (x : W.Carrier)) :
    mfderiv W.model (𝓡 k) (Q.restrictProj V) x v =
      mfderiv W.model (𝓡 k) Q.proj (Q.restrictIncl V x) v := by
  have h1 := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := W.model) (J := 𝓡 k) V
    (Q.restrictProj V) x
  have hid : mfderiv W.model W.model (Q.restrictIncl V) x = ContinuousLinearMap.id ℝ _ :=
    DifferentialGeometry.mfderiv_opens_incl (Q.restrictParent_le V) x
  have h2 : mfderiv W.model (𝓡 k) (Q.proj ∘ Q.restrictIncl V) x =
      (mfderiv W.model (𝓡 k) Q.proj (Q.restrictIncl V x)).comp
        (mfderiv W.model W.model (Q.restrictIncl V) x) :=
    mfderiv_comp x (Q.proj_smooth.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (n := ∞) (Q.restrictParent_le V)).mdifferentiableAt (by simp))
  rw [hid] at h2
  exact (congrArg (fun L => L v) h1).symm.trans (congrArg (fun L => L v) h2)

theorem mfderiv_comp_restrictIncl_apply {k : ℕ} (Q : SmoothSubmersion W k)
    (V : TopologicalSpace.Opens Q.Base) {f : Q.parent → ℝ}
    (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f) (x : Q.restrictParent V)
    (v : TangentSpace W.model (x : W.Carrier)) :
    mfderiv W.model 𝓘(ℝ, ℝ) (fun y : Q.restrictParent V => f (Q.restrictIncl V y)) x v =
      mfderiv W.model 𝓘(ℝ, ℝ) f (Q.restrictIncl V x) v := by
  have hid : mfderiv W.model W.model (Q.restrictIncl V) x = ContinuousLinearMap.id ℝ _ :=
    DifferentialGeometry.mfderiv_opens_incl (Q.restrictParent_le V) x
  have h2 : mfderiv W.model 𝓘(ℝ, ℝ) (f ∘ Q.restrictIncl V) x =
      (mfderiv W.model 𝓘(ℝ, ℝ) f (Q.restrictIncl V x)).comp
        (mfderiv W.model W.model (Q.restrictIncl V) x) :=
    mfderiv_comp x (hf.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (n := ∞) (Q.restrictParent_le V)).mdifferentiableAt (by simp))
  rw [hid] at h2
  exact congrArg (fun L => L v) h2

theorem image_restrictTop {k : ℕ} (Q : SmoothSubmersion W k) (Pr : Q.parent → Prop) :
    Subtype.val '' {x : Q.restrictParent ⊤ | Pr (Q.restrictIncl ⊤ x)} =
      Subtype.val '' {y : Q.parent | Pr y} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Q.restrictIncl ⊤ x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, Q.mem_restrictParent_of y.2 (TopologicalSpace.Opens.mem_top _)⟩, hy, rfl⟩

section EdgeFacts

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (P : EdgeBundle W) (R : CircleBundle W) (hP : P.cbase.Nonempty) (K₃ D₃ : Set Sl.Base)
  (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
  (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
  (hfaces : Disjoint (frontier K₃) Sl.facePoints)

theorem edgeCutFacts_ofBundles :
    EdgeCutFacts (SmoothDecompositionGeometry.ofBundles Z C Sl P R)
      (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces) where
  rank_two x hx := by
    intro uc
    obtain ⟨v, hv⟩ := P.rank_two (EdgeHeightSubmersion.ofBundle P |>.restrictIncl ⊤ x) hx uc
    refine ⟨v, ?_⟩
    rw [← hv]
    refine Prod.ext ?_ ?_
    · exact mfderiv_restrictProj_apply (EdgeHeightSubmersion.ofBundle P).toSmoothSubmersion ⊤ x v
    · exact mfderiv_comp_restrictIncl_apply (EdgeHeightSubmersion.ofBundle P).toSmoothSubmersion ⊤
        P.height_smooth x v
  proper K hK' := by
    have hc : IsCompact (Subtype.val '' K : Set P.Base) := hK'.image continuous_subtype_val
    have h := P.proper _ hc
    have heq := image_restrictTop (EdgeHeightSubmersion.ofBundle P).toSmoothSubmersion
      (fun y => P.proj y ∈ Subtype.val '' K ∧ P.height y ≤ P.level)
    have hset : Subtype.val '' {x : (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃
        hreq hfaces).edgeSource | ((SmoothDecompositionGeometry.ofBundles Z C Sl P R).edge.restrictProj
          (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq hfaces).edgeBaseOpen)
            x ∈ K ∧ (CutChoice.ofBundles Z C Sl P R hP K₃ D₃ hK hD hD₃ hreq
              hfaces).edgeHeight x ≤ P.level} =
        Subtype.val '' {x : P.source | P.proj x ∈ Subtype.val '' K ∧ P.height x ≤ P.level} := by
      refine Eq.trans ?_ heq
      congr 1
      ext x
      exact and_congr (Subtype.val_injective.mem_set_image).symm Iff.rfl
    exact Eq.mpr (congrArg IsCompact hset) h
  fibre_disk c := by
    obtain ⟨φ, hφ, hrange⟩ := P.fibre_disk c.1
    refine ⟨φ, hφ, ?_⟩
    rw [hrange]
    have heq := image_restrictTop (EdgeHeightSubmersion.ofBundle P).toSmoothSubmersion
      (fun y => P.proj y = c.1 ∧ P.height y ≤ P.level)
    refine heq.symm.trans ?_
    congr 1
    ext x
    exact and_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ Iff.rfl
  cbase_compact := DifferentialGeometry.Topology.isCompact_preimage_top P.cbase_compact
  cbase_domain := DifferentialGeometry.Topology.Manifold.exists_local_defining_of_frontier_subtype
    P.cbase P.cbase_domain

end EdgeFacts

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end EdgeCutFactsFromBundles
