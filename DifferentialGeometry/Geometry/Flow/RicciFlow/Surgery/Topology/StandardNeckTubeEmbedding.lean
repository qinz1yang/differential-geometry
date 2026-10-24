import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Boundary.ModelCollarCoordinates
import DifferentialGeometry.Geometry.Boundary.ProductHalfSpace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCutCap
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckRegularity
import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import DifferentialGeometry.Topology.Embedding.Diffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
import DifferentialGeometry.Topology.Manifold.OpenSphereCylinder
import DifferentialGeometry.Topology.Manifold.ParametrizationDerivative
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Topology.Manifold.SphereRadialExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCylinderEmbedding

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private noncomputable def cylinderEmbedding : Sphere 2 × ℝ → Sphere 3 :=
  Classical.choose standardNeckCutCapInputs_cylinderEmbedding

private theorem cylinderEmbedding_spec :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ cylinderEmbedding ∧
      ∀ z : TubeDomain,
        cylinderEmbedding (z.1, (z.2 : ℝ)) = standardNeckTubeFun z :=
  Classical.choose_spec standardNeckCutCapInputs_cylinderEmbedding

private theorem isSmoothEmbedding_cylinderEmbedding :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ cylinderEmbedding :=
  cylinderEmbedding_spec.1

private theorem cylinderEmbedding_apply_tube (z : TubeDomain) :
    cylinderEmbedding (z.1, (z.2 : ℝ)) = standardNeckTubeFun z :=
  cylinderEmbedding_spec.2 z

private local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

private def neckTubeInclusion (z : TubeDomain) : Sphere 2 × ℝ :=
  (z.1, (z.2 : ℝ))

private theorem isSmoothEmbedding_neckTubeInclusion :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      neckTubeInclusion := by
  have h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : Sphere 2 → Sphere 2)
        (fun t : Icc (-2 : ℝ) 2 => (t : ℝ))) :=
    IsSmoothEmbedding.prodMap IsSmoothEmbedding.id
      (isSmoothEmbedding_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞))
  convert h using 1
  funext z
  rfl

theorem standardNeckTubeFun_isSmoothEmbedding :
    IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTubeFun := by
  have hfun : (cylinderEmbedding ∘ neckTubeInclusion) = standardNeckTubeFun := by
    funext z
    exact cylinderEmbedding_apply_tube z
  have hcomp := IsSmoothEmbedding.comp_of_smoothBoundary
    (I := (𝓡 2).prod (𝓡∂ 1)) (J := (𝓡 2).prod 𝓘(ℝ)) (J' := ThreeModel)
    (f := neckTubeInclusion) (g := cylinderEmbedding)
    isSmoothEmbedding_cylinderEmbedding isSmoothEmbedding_neckTubeInclusion
  rw [hfun] at hcomp
  exact hcomp

theorem standardNeckTubeIsSmoothEmbedding_holds : standardNeckTubeIsSmoothEmbedding :=
  standardNeckTubeFun_isSmoothEmbedding

theorem standardNeckTubeSystem_tube_isSmoothEmbedding :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    ∀ a : standardNeckTubeSystem.Index,
      IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞
        (standardNeckTubeSystem.tube a) :=
  standardNeckTubeSystem_tube_smooth standardNeckTubeIsSmoothEmbedding_holds

end DifferentialGeometry.RicciFlow.Surgery.Topology
