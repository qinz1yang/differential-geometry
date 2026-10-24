import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageSlimOnly74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

abbrev slimWc : CompactCarrier.{0} := NoCuts.carrier sphereTwoTimesCircleLift

def slimBack74 : slimWc.Carrier ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ slimPiece.Piece :=
  (wholeDiffeomorph sphereTwoTimesCircleLift).symm

def slimLoopProj74 : C((⊤ : TopologicalSpace.Opens slimWc.Carrier), Circle) where
  toFun x := slimProjection (slimBack74 x.1)
  continuous_toFun :=
    slimProjection_smooth.continuous.comp (slimBack74.continuous.comp continuous_subtype_val)

theorem slimLoopProj74_smooth : ContMDiff slimWc.model (𝓡 1) ∞ slimLoopProj74 :=
  slimProjection_smooth.comp (slimBack74.contMDiff.comp contMDiff_subtype_val)

theorem slimLoopProj74_submersion (x : (⊤ : TopologicalSpace.Opens slimWc.Carrier)) :
    Surjective (mfderiv slimWc.model (𝓡 1) slimLoopProj74 x) := by
  intro v
  obtain ⟨u', hu'⟩ := slimProjection_submersion (slimBack74 x.1) v
  obtain ⟨u, hu⟩ := (slimBack74.mfderivToContinuousLinearEquiv (by simp) x.1).surjective u'
  refine ⟨u, ?_⟩
  have h1 := mfderiv_comp (I := slimWc.model) (I' := 𝓡∂ 3) (I'' := 𝓡 1) x
    (g := slimProjection) (f := fun y : (⊤ : TopologicalSpace.Opens slimWc.Carrier) =>
      slimBack74 y.1) (slimProjection_smooth.mdifferentiableAt (by simp))
    ((slimBack74.contMDiff.comp contMDiff_subtype_val).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := slimWc.model) (I' := slimWc.model) (I'' := 𝓡∂ 3) x
    (g := slimBack74) (f := (Subtype.val : (⊤ : TopologicalSpace.Opens slimWc.Carrier) →
      slimWc.Carrier)) (slimBack74.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have h3 := DifferentialGeometry.mfderiv_subtype_val (I := slimWc.model)
    (⊤ : TopologicalSpace.Opens slimWc.Carrier) x
  have h4 := congrArg (fun L => L u) h1
  have h5 := congrArg (fun L => L u) h2
  have h6 := congrArg (fun L => L u) h3
  refine h4.trans ?_
  refine (congrArg (mfderiv (𝓡∂ 3) (𝓡 1) slimProjection (slimBack74 x.1)) h5).trans ?_
  exact (congrArg _ ((congrArg _ h6).trans hu)).trans hu'

def slimLoopStage74 : SlimStage74 slimWc where
  Base := Circle
  parent := ⊤
  parent_interior := fun x _ =>
    ((NoCuts.interiorDiffeomorph sphereTwoTimesCircleLift).symm x).property
  proj := slimLoopProj74
  proj_smooth := slimLoopProj74_smooth
  proj_submersion := slimLoopProj74_submersion
  C₃ := univ
  slabImage := ∅
  facePoints := ∅

def slimLoopStageGeometry74 : SmoothStageGeometry74 slimWc (BoundaryTori.empty slimWc) :=
  SmoothStageGeometry74.ofSlim74 slimZero slimCusps slimLoopStage74

theorem slimLoopReq74 : slimLoopStage74.slabImage ∪ slimLoopStage74.facePoints ⊆
    interior (univ : Set slimLoopStage74.Base) := by
  change (∅ : Set Circle) ∪ ∅ ⊆ interior univ
  simp

def slimLoopCutChoice74 : StageCutChoice74 slimLoopStageGeometry74 :=
  StageCutChoice74.ofSlim74 slimZero slimCusps slimLoopStage74 univ univ
    (isCompact_univ : IsCompact (univ : Set Circle))
    (isCompact_univ : IsCompact (univ : Set Circle))
    (univ_inter univ).symm slimLoopReq74 (by simp)

theorem slimLoopCutChoice74_slimSet : slimLoopCutChoice74.slimSet = univ :=
  eq_univ_of_univ_subset fun _ _ => ⟨trivial, mem_univ _⟩

theorem actualComponent_univ_circle74 (K : Component (univ : Set Circle)) : K.1 = univ := by
  obtain ⟨x, -, hK⟩ := K.2
  rw [hK, connectedComponentIn_univ]
  exact PreconnectedSpace.connectedComponent_eq_univ x

def slimLoopSlimCut74 : SlimCutPieces74 slimLoopStageGeometry74 slimLoopCutChoice74 where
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
    · change slimLoopProj74 ⟨x, trivial⟩ ∈ (Component.of (mem_univ (1 : Circle))).1
      rw [actualComponent_univ_circle74]
      exact mem_univ _
    · exact (wholePiece_range sphereTwoTimesCircleLift).symm ▸ mem_univ x
  shared_eq := fun e _ _ => e.2.elim

theorem slimRegionM1_c : regionM1 (W := slimWc) slimZero slimCusps = univ := slimRegionM1

theorem relativeInteriorUniv_c : relInt (univ : Set slimWc.Carrier) univ = univ :=
  relativeInteriorUniv _

theorem slimLoopCutChoice74_M₂ : slimLoopCutChoice74.M₂ = ∅ := by
  change regionM1 (W := slimWc) slimZero slimCusps \ relInt (regionM1 (W := slimWc) slimZero
    slimCusps) slimLoopCutChoice74.slimSet = ∅
  rw [slimRegionM1_c, slimLoopCutChoice74_slimSet, relativeInteriorUniv_c, sdiff_self]

def slimLoopCutGeometry74 : StageCutGeometry74 slimLoopStageGeometry74 slimLoopCutChoice74 :=
  StageCutGeometry74.slimOnly74 slimZero slimCusps slimLoopStage74 slimLoopCutChoice74
    slimLoopSlimCut74 slimLoopCutChoice74_M₂
    (eq_univ_of_univ_subset fun x _ => Or.inl (Or.inr (slimLoopCutChoice74_slimSet ▸ mem_univ x)))
    (fun x _ => slimRegionM1_c ▸ mem_univ x)
    (fun i _ => i.elim0)
    (configurationResidualEmpty true) (configurationSharedEmpty true)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
