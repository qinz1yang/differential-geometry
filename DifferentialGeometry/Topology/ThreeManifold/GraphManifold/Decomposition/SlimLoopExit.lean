import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRows

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def slimLoopProjection (x : slimWc.Carrier) : Circle :=
  slimProjection (slimLoopDiffeomorph x)

theorem slimLoopProjection_smooth : ContMDiff slimWc.model (𝓡 1) ∞ slimLoopProjection :=
  slimProjection_smooth.comp slimLoopDiffeomorph.contMDiff

theorem slimLoopProjection_submersion (x : slimWc.Carrier) :
    Surjective (mfderiv slimWc.model (𝓡 1) slimLoopProjection x) := by
  have h := slimLoopProj74_submersion (⟨x, trivial⟩ : (⊤ : TopologicalSpace.Opens slimWc.Carrier))
  have h2 := DifferentialGeometry.mfderiv_restrict_open (I := slimWc.model) (J := 𝓡 1)
    slimLoopProjection (⊤ : TopologicalSpace.Opens slimWc.Carrier) ⟨x, trivial⟩
  exact h2 ▸ h

def slimLoopFibre : ClosureSphere.{0} → slimWc.Carrier :=
  slimLoopDiffeomorph.symm ∘ slimSphereMap

theorem slimLoopFibre_embedding : IsSmoothEmbedding (𝓡 2) slimWc.model ∞ slimLoopFibre := by
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ slimLoopFibre :=
    slimLoopDiffeomorph.symm.contMDiff.comp slimSphereMap_smooth
  have hemb : Topology.IsEmbedding slimLoopFibre :=
    slimLoopDiffeomorph.symm.toHomeomorph.isEmbedding.comp slimSphereMap_embedding.isEmbedding
  have hinj : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 3) slimLoopFibre z) := by
    intro z
    have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡∂ 3) (I'' := 𝓡 3) z
      (g := slimLoopDiffeomorph.symm) (f := slimSphereMap)
      (slimLoopDiffeomorph.symm.contMDiff.mdifferentiableAt (by simp))
      (slimSphereMap_smooth.mdifferentiableAt (by simp))
    change Injective (mfderiv (𝓡 2) (𝓡 3) (slimLoopDiffeomorph.symm ∘ slimSphereMap) z)
    rw [h1]
    exact (slimLoopDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (slimSphereMap_derivative z)
  exact Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior (by simp) hs hemb hinj fun _ =>
    BoundarylessManifold.isInteriorPoint

theorem slimLoopFibre_range :
    range slimLoopFibre = {x | x ∈ (univ : Set slimWc.Carrier) ∧ slimLoopProjection x = 1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz : slimSphereMap z ∈ range slimSphereMap := mem_range_self z
    rw [slimSphereMap_range] at hz
    refine ⟨mem_univ _, ?_⟩
    change slimProjection (slimLoopDiffeomorph (slimLoopDiffeomorph.symm (slimSphereMap z))) = 1
    rw [slimLoopDiffeomorph.apply_symm_apply]
    exact hz
  · rintro ⟨-, hx⟩
    have hy : slimLoopDiffeomorph x ∈ range slimSphereMap := by
      rw [slimSphereMap_range]
      exact hx
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, by
      change slimLoopDiffeomorph.symm (slimSphereMap z) = x
      rw [hz]
      exact slimLoopDiffeomorph.symm_apply_apply x⟩

def slimLoopExit : SphereLoopExit slimWc where
  region :=
    { O := univ
      isClopen := isClopen_univ
      interior := fun x _ => ((NoCuts.interiorDiffeomorph sphereTwoTimesCircleLift).symm x).property
      connected := isPreconnected_univ }
  p := slimLoopProjection
  fibre := slimLoopFibre
  p_smooth := slimLoopProjection_smooth.contMDiffOn
  p_sub := fun x _ => slimLoopProjection_submersion x
  fibre_embedding := slimLoopFibre_embedding
  fibre_range := slimLoopFibre_range

def slimLoopSlimExit : SlimExit slimLoopDecompositionGeometry slimLoopCutChoice where
  count := 1
  exit := fun _ => .sphereLoop slimLoopExit
  componentEquiv := slimLoopSlimCut.componentEquiv
  piece_range := fun j =>
    (range_sphereLoopPiece slimLoopExit).trans
      ((slimLoopSlimCut.piece_range j).symm.trans
        (wholePiece_range sphereTwoTimesCircleLift)).symm

def slimLoopSlimCutOfExit : SlimCutPieces slimLoopDecompositionGeometry slimLoopCutChoice :=
  slimCutPiecesOfExit slimLoopSlimExit

theorem slimLoopSlimCutOfExit_union : slimLoopSlimCutOfExit.pieces.union = univ :=
  slimLoopSlimCutOfExit.union_eq.trans slimLoopCutChoice_slimSet

instance slimLoopNeighbourFace_isEmpty : IsEmpty (NeighbourFace slimZero slimCusps) :=
  ⟨fun F => by
    rcases F with F | F
    · exact F.1.elim0
    · exact F.1.elim0⟩

instance slimLoopOfExit_end_isEmpty : IsEmpty slimLoopSlimCutOfExit.pieces.End :=
  ⟨fun e => e.2.elim⟩

instance slimLoopOfExit_residual_isEmpty : IsEmpty slimLoopSlimCutOfExit.pieces.ResidualFace :=
  ⟨fun F => by
    rcases F with F | e
    · exact (slimLoopNeighbourFace_isEmpty.false F.1)
    · exact (slimLoopOfExit_end_isEmpty.false e.1)⟩

instance slimLoopOfExit_shared_isEmpty :
    IsEmpty (SharedFace slimLoopSlimCutOfExit.pieces) :=
  ⟨fun e => slimLoopOfExit_end_isEmpty.false e.1⟩

def slimLoopCutGeometryOfExit :
    CutGeometry slimLoopDecompositionGeometry slimLoopCutChoice :=
  CutGeometry.ofSlim slimZero slimCusps slimLoopSubmersion slimLoopCutChoice
    slimLoopSlimCutOfExit slimLoopCutChoice74_M₂
    (eq_univ_of_univ_subset fun x _ => Or.inl (Or.inr (slimLoopCutChoice_slimSet ▸ mem_univ x)))
    (fun x _ => slimRegionM1_c ▸ mem_univ x)
    (fun i _ => i.elim0) slimLoopOfExit_residual_isEmpty slimLoopOfExit_shared_isEmpty

def slimLoopRowsOfExit : Rows slimWc (BoundaryTori.empty slimWc) :=
  rowsOfDecompositionGeometry slimLoopDecompositionGeometry slimLoopCutChoice slimLoopCutGeometryOfExit

theorem slimLoopRowsOfExit_slim :
    slimLoopRowsOfExit.slim.count = 1 ∧ slimLoopRowsOfExit.slim.union = univ :=
  ⟨rfl, slimLoopSlimCutOfExit_union⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
