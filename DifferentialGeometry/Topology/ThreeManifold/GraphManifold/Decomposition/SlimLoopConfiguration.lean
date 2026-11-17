module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry
public import DifferentialGeometry.Topology.RelativeInterior
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

abbrev slimWc : CompactCarrier.{0} := NoCuts.carrier sphereTwoTimesCircleLift

def slimLoopDiffeomorph : slimWc.Carrier ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ slimPiece.Piece :=
  (wholeDiffeomorph sphereTwoTimesCircleLift).symm

def slimLoopProjectionOnUniv : C((⊤ : TopologicalSpace.Opens slimWc.Carrier), Circle) where
  toFun x := slimProjection (slimLoopDiffeomorph x.1)
  continuous_toFun :=
    slimProjection_smooth.continuous.comp (slimLoopDiffeomorph.continuous.comp continuous_subtype_val)

theorem slimLoopProjectionOnUniv_contMDiff : ContMDiff slimWc.model (𝓡 1) ∞ slimLoopProjectionOnUniv :=
  slimProjection_smooth.comp (slimLoopDiffeomorph.contMDiff.comp contMDiff_subtype_val)

theorem slimLoopProjectionOnUniv_submersion (x : (⊤ : TopologicalSpace.Opens slimWc.Carrier)) :
    Surjective (mfderiv slimWc.model (𝓡 1) slimLoopProjectionOnUniv x) := by
  intro v
  obtain ⟨u', hu'⟩ := slimProjection_submersion (slimLoopDiffeomorph x.1) v
  obtain ⟨u, hu⟩ := (slimLoopDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x.1).surjective u'
  refine ⟨u, ?_⟩
  have h1 := mfderiv_comp (I := slimWc.model) (I' := 𝓡∂ 3) (I'' := 𝓡 1) x
    (g := slimProjection) (f := fun y : (⊤ : TopologicalSpace.Opens slimWc.Carrier) =>
      slimLoopDiffeomorph y.1) (slimProjection_smooth.mdifferentiableAt (by simp))
    ((slimLoopDiffeomorph.contMDiff.comp contMDiff_subtype_val).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := slimWc.model) (I' := slimWc.model) (I'' := 𝓡∂ 3) x
    (g := slimLoopDiffeomorph) (f := (Subtype.val : (⊤ : TopologicalSpace.Opens slimWc.Carrier) →
      slimWc.Carrier)) (slimLoopDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have h3 := DifferentialGeometry.mfderiv_subtype_val (I := slimWc.model)
    (⊤ : TopologicalSpace.Opens slimWc.Carrier) x
  have h4 := congrArg (fun L => L u) h1
  have h5 := congrArg (fun L => L u) h2
  have h6 := congrArg (fun L => L u) h3
  refine h4.trans ?_
  refine (congrArg (mfderiv (𝓡∂ 3) (𝓡 1) slimProjection (slimLoopDiffeomorph x.1)) h5).trans ?_
  exact (congrArg _ ((congrArg _ h6).trans hu)).trans hu'

def slimLoopSubmersion : SlimSubmersion slimWc where
  Base := Circle
  parent := ⊤
  parent_interior := fun x _ =>
    ((NoCuts.interiorDiffeomorph sphereTwoTimesCircleLift).symm x).property
  proj := slimLoopProjectionOnUniv
  proj_smooth := slimLoopProjectionOnUniv_contMDiff
  proj_submersion := slimLoopProjectionOnUniv_submersion
  C₃ := univ
  slabImage := ∅
  facePoints := ∅

def slimLoopDecompositionGeometry : SmoothDecompositionGeometry slimWc (BoundaryTori.empty slimWc) :=
  SmoothDecompositionGeometry.smoothGeometry slimZero slimCusps slimLoopSubmersion

theorem slimLoop_slabImage_union_facePoints_subset_interior : slimLoopSubmersion.slabImage ∪ slimLoopSubmersion.facePoints ⊆
    interior (univ : Set slimLoopSubmersion.Base) := by
  change (∅ : Set Circle) ∪ ∅ ⊆ interior univ
  simp

def slimLoopCutChoice : CutChoice slimLoopDecompositionGeometry :=
  CutChoice.cutChoice slimZero slimCusps slimLoopSubmersion univ univ
    (isCompact_univ : IsCompact (univ : Set Circle))
    (isCompact_univ : IsCompact (univ : Set Circle))
    (univ_inter univ).symm slimLoop_slabImage_union_facePoints_subset_interior (by simp)

theorem slimLoopCutChoice_slimSet : slimLoopCutChoice.slimSet = univ :=
  eq_univ_of_univ_subset fun _ _ => ⟨trivial, mem_univ _⟩

theorem actualComponent_univ_circle74 (K : Component (univ : Set Circle)) : K.1 = univ := by
  obtain ⟨x, -, hK⟩ := K.2
  rw [hK, connectedComponentIn_univ]
  exact PreconnectedSpace.connectedComponent_eq_univ x

def slimLoopSlimCut : SlimCutPieces slimLoopDecompositionGeometry slimLoopCutChoice where
  pieces := slimPieces
  componentEquiv :=
    { toFun := fun _ => Component.of (mem_univ (1 : Circle))
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun j => Subsingleton.elim (α := Fin 1) _ _
      right_inv := fun K => Subtype.ext
        ((actualComponent_univ_circle74 (Component.of (mem_univ (1 : Circle)))).trans
          (actualComponent_univ_circle74 K).symm) }
  piece_range := fun j => by
    ext x
    refine ⟨fun _ => ⟨trivial, ?_⟩, fun _ => ?_⟩
    · change slimLoopProjectionOnUniv ⟨x, trivial⟩ ∈ (Component.of (mem_univ (1 : Circle))).1
      rw [actualComponent_univ_circle74]
      exact mem_univ _
    · exact (wholePiece_range sphereTwoTimesCircleLift).symm ▸ mem_univ x
  shared_eq := fun e _ _ => e.2.elim

theorem slimRegionM1_c : zeroCuspComplement (W := slimWc) slimZero slimCusps = univ := slim_zeroCuspComplement_eq_univ

theorem relativeInteriorUniv_c : relInterior (univ : Set slimWc.Carrier) univ = univ :=
  relativeInteriorUniv _

theorem slimLoopCutChoice_excisedRegion_eq_empty : slimLoopCutChoice.M₂ = ∅ := by
  change zeroCuspComplement (W := slimWc) slimZero slimCusps \ relInterior (zeroCuspComplement (W := slimWc) slimZero
    slimCusps) slimLoopCutChoice.slimSet = ∅
  rw [slimRegionM1_c, slimLoopCutChoice_slimSet, relativeInteriorUniv_c, sdiff_self]

def slimLoopCutGeometry : CutGeometry slimLoopDecompositionGeometry slimLoopCutChoice :=
  CutGeometry.ofSlim slimZero slimCusps slimLoopSubmersion slimLoopCutChoice
    slimLoopSlimCut slimLoopCutChoice_excisedRegion_eq_empty
    (eq_univ_of_univ_subset fun x _ => Or.inl (Or.inr (slimLoopCutChoice_slimSet ▸ mem_univ x)))
    (fun x _ => slimRegionM1_c ▸ mem_univ x)
    (fun i _ => i.elim0)
    (configurationResidualEmpty true) (configurationSharedEmpty true)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
