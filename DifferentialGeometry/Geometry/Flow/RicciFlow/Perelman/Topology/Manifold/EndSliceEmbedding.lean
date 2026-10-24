import DifferentialGeometry.Topology.Manifold.HalfSpaceCenteredChart
import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpace

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.Manifold

theorem isSmoothEmbedding_endSlice {W : CompactCarrier.{u}} (P : PieceEmbedding W) {ES HS : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [Nontrivial ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless] {S : Type*}
    [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [CompactSpace S]
    (e : (S × Icc (0 : ℝ) 1) ≃ₘ⟮IS.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece) (b : Bool)
    (hint : ∀ z, P.map (e (z, iccEnd b)) ∈ W.interior) :
    IsSmoothEmbedding IS W.model ∞ (fun z => P.map (e (z, iccEnd b))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hincl : IsSmoothEmbedding IS (IS.prod (𝓡∂ 1)) ∞
      (fun z : S => (z, (iccEnd b : Icc (0 : ℝ) 1))) :=
    @isSmoothEmbedding_prodMk_boundary_point 0 (Icc (0 : ℝ) 1) _
      (inferInstance : ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
      (inferInstance : IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1)) _ _ S _ _ _ _ _
      IS _ (iccEnd b) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isBoundaryPoint_iccEnd b)
  have hsm : ContMDiff IS (𝓡∂ 3) ∞ (fun z => e (z, iccEnd b)) :=
    e.contMDiff.comp hincl.contMDiff
  have hcont : Continuous fun z => P.map (e (z, iccEnd b)) :=
    P.continuous_map.comp hsm.continuous
  have hinj : Injective fun z => P.map (e (z, iccEnd b)) := fun z z' h =>
    congrArg Prod.fst (e.injective (P.injective h))
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) (P.smooth.comp hsm) (hcont.isClosedEmbedding hinj).isEmbedding (fun z => ?_) hint
  have h1 : mfderiv IS W.model (fun z => P.map (e (z, iccEnd b))) z =
      (mfderiv (𝓡∂ 3) W.model P.map (e (z, iccEnd b))).comp
        (mfderiv IS (𝓡∂ 3) (fun z => e (z, iccEnd b)) z) :=
    mfderiv_comp (f := fun z => e (z, iccEnd b)) z (P.mdifferentiable_map _)
      (hsm.mdifferentiableAt (by simp))
  have h2 : mfderiv IS (𝓡∂ 3) (fun z => e (z, iccEnd b)) z =
      (mfderiv (IS.prod (𝓡∂ 1)) (𝓡∂ 3) e (z, iccEnd b)).comp
        (mfderiv IS (IS.prod (𝓡∂ 1)) (fun z : S => (z, (iccEnd b : Icc (0 : ℝ) 1))) z) :=
    mfderiv_comp (f := fun z : S => (z, (iccEnd b : Icc (0 : ℝ) 1))) z
      (e.contMDiff.mdifferentiableAt (by simp)) (hincl.contMDiff.mdifferentiableAt (by simp))
  rw [h1, h2]
  refine (P.mfderiv_bijective _).injective.comp
    ((e.mfderivToContinuousLinearEquiv (by simp) (z, iccEnd b)).injective.comp ?_)
  exact hincl.isImmersion.mfderiv_injective (by simp) z

end DifferentialGeometry.Topology.Manifold
