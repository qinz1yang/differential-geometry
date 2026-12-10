module

public import DifferentialGeometry.Geometry.Boundary.ProductHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCap
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCylinderEmbedding
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private noncomputable def cylinderEmbedding : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 :=
  Classical.choose standardNeckCutCapInputs_cylinderEmbedding

private theorem cylinderEmbedding_spec :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ cylinderEmbedding ∧
      ∀ z : TubeDomain,
        cylinderEmbedding (z.1, (z.2 : ℝ)) = standardNeckTubeFun z :=
  Classical.choose_spec standardNeckCutCapInputs_cylinderEmbedding

private theorem isSmoothEmbedding_cylinderEmbedding :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ cylinderEmbedding :=
  cylinderEmbedding_spec.1

private theorem cylinderEmbedding_apply_tube (z : TubeDomain) :
    cylinderEmbedding (z.1, (z.2 : ℝ)) = standardNeckTubeFun z :=
  cylinderEmbedding_spec.2 z

private def neckTubeInclusion (z : TubeDomain) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ :=
  (z.1, (z.2 : ℝ))

private theorem isSmoothEmbedding_neckTubeInclusion :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      neckTubeInclusion := by
  have h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
        (fun t : Icc (-2 : ℝ) 2 => (t : ℝ))) :=
    IsSmoothEmbedding.prodMap IsSmoothEmbedding.id
      (isSmoothEmbedding_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞))
  convert h using 1
  funext z
  rfl

theorem standardNeckTubeFun_isSmoothEmbedding :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel ∞ standardNeckTubeFun := by
  have hfun : (cylinderEmbedding ∘ neckTubeInclusion) = standardNeckTubeFun := by
    funext z
    exact cylinderEmbedding_apply_tube z
  have hcomp := IsSmoothEmbedding.comp_of_smoothBoundary
    (I := (𝓡 2).prod (𝓡∂ 1)) (J := (𝓡 2).prod 𝓘(ℝ)) (J' := Background.ThreeModel)
    (f := neckTubeInclusion) (g := cylinderEmbedding)
    isSmoothEmbedding_cylinderEmbedding isSmoothEmbedding_neckTubeInclusion
  rw [hfun] at hcomp
  exact hcomp

theorem standardNeckTubeIsSmoothEmbedding_holds : standardNeckTubeIsSmoothEmbedding :=
  standardNeckTubeFun_isSmoothEmbedding

theorem standardNeckTubeSystem_tube_isSmoothEmbedding :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    ∀ a : standardNeckTubeSystem.Index,
      IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel ∞
        (standardNeckTubeSystem.tube a) :=
  standardNeckTubeSystem_tube_smooth standardNeckTubeIsSmoothEmbedding_holds

end DifferentialGeometry.Topology.ThreeManifold.Surgery
