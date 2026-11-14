module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.RelativeInterior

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

structure SmoothSubmersion (W : CompactCarrier.{u}) (k : ℕ) where
  Base : Type u
  [baseTop : TopologicalSpace Base]
  [baseCharts : ChartedSpace (EuclideanSpace ℝ (Fin k)) Base]
  [baseSmooth : IsManifold (𝓡 k) ∞ Base]
  [baseT2 : T2Space Base]
  parent : TopologicalSpace.Opens W.Carrier
  parent_interior : (parent : Set W.Carrier) ⊆ W.interior
  proj : C(parent, Base)
  proj_smooth : ContMDiff W.model (𝓡 k) ∞ proj
  proj_submersion : ∀ x, Surjective (mfderiv W.model (𝓡 k) proj x)

attribute [instance] SmoothSubmersion.baseTop SmoothSubmersion.baseCharts SmoothSubmersion.baseSmooth
  SmoothSubmersion.baseT2

namespace SmoothSubmersion

variable {k : ℕ} (P : Decomposition.SmoothSubmersion W k)

def restrictParent (V : TopologicalSpace.Opens P.Base) : TopologicalSpace.Opens W.Carrier :=
  ⟨Subtype.val '' (P.proj ⁻¹' (V : Set P.Base)),
    P.parent.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage P.proj.continuous)⟩

theorem mem_restrictParent {P : SmoothSubmersion W k} {V : TopologicalSpace.Opens P.Base}
    {x : W.Carrier} : x ∈ P.restrictParent V ↔ ∃ h : x ∈ P.parent, P.proj ⟨x, h⟩ ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem exists_of_mem_restrictParent {V : TopologicalSpace.Opens P.Base} {x : W.Carrier}
    (hx : x ∈ P.restrictParent V) : ∃ h : x ∈ P.parent, P.proj ⟨x, h⟩ ∈ V :=
  mem_restrictParent.1 hx

theorem mem_restrictParent_of {V : TopologicalSpace.Opens P.Base} {x : W.Carrier}
    (h : x ∈ P.parent) (hx : P.proj ⟨x, h⟩ ∈ V) : x ∈ P.restrictParent V :=
  mem_restrictParent.2 ⟨h, hx⟩

theorem restrictParent_le (V : TopologicalSpace.Opens P.Base) : P.restrictParent V ≤ P.parent :=
  fun _ hx => (P.exists_of_mem_restrictParent hx).1

def restrictIncl (V : TopologicalSpace.Opens P.Base) : P.restrictParent V → P.parent :=
  TopologicalSpace.Opens.inclusion (P.restrictParent_le V)

theorem proj_restrictIncl_mem (V : TopologicalSpace.Opens P.Base) (x : P.restrictParent V) :
    P.proj (P.restrictIncl V x) ∈ V := by
  obtain ⟨h, hx⟩ := P.exists_of_mem_restrictParent x.2
  exact hx

def restrictProj (V : TopologicalSpace.Opens P.Base) : C(P.restrictParent V, V) where
  toFun x := ⟨P.proj (P.restrictIncl V x), P.proj_restrictIncl_mem V x⟩
  continuous_toFun :=
    (P.proj.continuous.comp (continuous_inclusion (P.restrictParent_le V))).subtype_mk _

@[simp] theorem restrictProj_val (V : TopologicalSpace.Opens P.Base) (x : P.restrictParent V) :
    ((P.restrictProj V x : V) : P.Base) = P.proj (P.restrictIncl V x) :=
  rfl

theorem restrictProj_smooth (V : TopologicalSpace.Opens P.Base) :
    ContMDiff W.model (𝓡 k) ∞ (P.restrictProj V) := by
  refine (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff V (P.restrictProj V)).1 ?_
  exact P.proj_smooth.comp (contMDiff_inclusion (P.restrictParent_le V))

theorem restrictProj_submersion (V : TopologicalSpace.Opens P.Base) (x : P.restrictParent V) :
    Surjective (mfderiv W.model (𝓡 k) (P.restrictProj V) x) := by
  intro v
  obtain ⟨u, hu⟩ := P.proj_submersion (P.restrictIncl V x) v
  refine ⟨u, ?_⟩
  have h1 := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := W.model) (J := 𝓡 k) V
    (P.restrictProj V) x
  have hid : mfderiv W.model W.model (P.restrictIncl V) x = ContinuousLinearMap.id ℝ _ :=
    DifferentialGeometry.mfderiv_opens_incl (P.restrictParent_le V) x
  have h2 : mfderiv W.model (𝓡 k) (P.proj ∘ P.restrictIncl V) x =
      (mfderiv W.model (𝓡 k) P.proj (P.restrictIncl V x)).comp
        (mfderiv W.model W.model (P.restrictIncl V) x) :=
    mfderiv_comp x (P.proj_smooth.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (n := ∞) (P.restrictParent_le V)).mdifferentiableAt (by simp))
  rw [hid] at h2
  have h3 := congrArg (fun L => L u) h2
  exact (congrArg (fun L => L u) h1).symm.trans (h3.trans hu)

end SmoothSubmersion

structure SlimSubmersion (W : CompactCarrier.{u}) extends SmoothSubmersion W 1 where
  C₃ : Set Base
  slabImage : Set Base
  facePoints : Set Base

structure EdgeHeightSubmersion (W : CompactCarrier.{u}) extends SmoothSubmersion W 1 where
  height : parent → ℝ
  height_smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ height
  level : ℝ

structure SmoothDecompositionGeometry (W : CompactCarrier.{u}) {n : ℕ} (E : BoundaryTori W n) where
  zero : ZeroDomains W
  cusp : CuspCores W E
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2

structure CutChoice {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (A : SmoothDecompositionGeometry W E) where
  K₃ : Set A.slim.Base
  D₃ : Set A.slim.Base
  C₂ : Set A.edge.Base
  C₁ : Set A.circle.Base
  edgeBaseOpen : TopologicalSpace.Opens A.edge.Base
  circleBaseOpen : TopologicalSpace.Opens A.circle.Base
  K₃_compact : IsCompact K₃
  D₃_compact : IsCompact D₃
  D₃_eq : D₃ = K₃ ∩ A.slim.C₃
  K₃_req : A.slim.slabImage ∪ A.slim.facePoints ⊆ interior K₃
  K₃_faces : Disjoint (frontier K₃) A.slim.facePoints
  C₂_sub : C₂ ⊆ edgeBaseOpen
  C₁_sub : C₁ ⊆ circleBaseOpen
  edgeBaseOpen_empty : C₂ = ∅ → edgeBaseOpen = ⊥

namespace CutChoice

variable {A : SmoothDecompositionGeometry W E} (D : Decomposition.CutChoice A)

def slimSet : Set W.Carrier :=
  {x | ∃ h : x ∈ A.slim.parent, A.slim.proj ⟨x, h⟩ ∈ D.D₃}

abbrev edgeSource : TopologicalSpace.Opens W.Carrier :=
  A.edge.restrictParent D.edgeBaseOpen

abbrev circleSource : TopologicalSpace.Opens W.Carrier :=
  A.circle.restrictParent D.circleBaseOpen

def edgeSet : Set W.Carrier :=
  {x | ∃ h : x ∈ A.edge.parent, A.edge.proj ⟨x, h⟩ ∈ D.C₂ ∧ A.edge.height ⟨x, h⟩ ≤ A.edge.level}

def circleRegion : Set W.Carrier :=
  {x | ∃ h : x ∈ A.circle.parent, A.circle.proj ⟨x, h⟩ ∈ D.C₁}

def M₂ : Set W.Carrier :=
  zeroCuspComplement A.zero A.cusp \ Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet

def M₃ : Set W.Carrier :=
  D.M₂ \ Topology.relInterior D.M₂ D.edgeSet

def edgeHeight (x : D.edgeSource) : ℝ :=
  A.edge.height (A.edge.restrictIncl D.edgeBaseOpen x)

theorem edgeHeight_smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ D.edgeHeight :=
  A.edge.height_smooth.comp (contMDiff_inclusion (n := ∞) (A.edge.restrictParent_le _))

theorem edgeSet_subset_edgeSource : D.edgeSet ⊆ D.edgeSource := fun _ ⟨h, hc, _⟩ =>
  A.edge.mem_restrictParent_of h (D.C₂_sub hc)

theorem circleRegion_subset_circleSource : D.circleRegion ⊆ D.circleSource := fun _ ⟨h, hc⟩ =>
  A.circle.mem_restrictParent_of h (D.C₁_sub hc)

theorem M₃_subset_M₂ : D.M₃ ⊆ D.M₂ := fun _ hx => hx.1

theorem M₂_subset_M₁ : D.M₂ ⊆ zeroCuspComplement A.zero A.cusp := fun _ hx => hx.1

end CutChoice

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
