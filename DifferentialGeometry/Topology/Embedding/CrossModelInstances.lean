module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas

public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

@[expose] def halfCollarLinearEquiv :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 ![v.2 0, v.1.1 0, v.1.2 0]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp
      invFun := fun z =>
        ((WithLp.toLp 2 ![z 1], WithLp.toLp 2 ![z 2]), WithLp.toLp 2 ![z 0])
      left_inv := fun v => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
        · ext i
          fin_cases i
          simp
      right_inv := fun z => by
        ext i
        fin_cases i <;> simp }

private theorem halfCollarLinearEquiv_apply_zero
    (v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    halfCollarLinearEquiv v 0 = v.2 0 := rfl

theorem halfCollarLinearEquiv_range
    {v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)} :
    halfCollarLinearEquiv v + 0 ∈ range (𝓡∂ 3) ↔
      v ∈ range (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) := by
  rw [add_zero, range_modelWithCornersEuclideanHalfSpace, ModelWithCorners.range_prod,
    ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  simp [halfCollarLinearEquiv_apply_zero]

def halfCollarModelDiffeomorph :
    Diffeomorph (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) (EuclideanHalfSpace 3)
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
        (EuclideanHalfSpace 1)) ∞ :=
  modelAffineDiffeomorph (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
    halfCollarLinearEquiv.symm 0 (fun v => by
      rw [add_zero, ← halfCollarLinearEquiv_range, ContinuousLinearEquiv.apply_symm_apply,
        add_zero])

theorem isSmoothEmbedding_halfCollarModelDiffeomorph :
    IsSmoothEmbedding (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ∞
      halfCollarModelDiffeomorph := by
  have h := (IsSmoothEmbedding.id (I := 𝓡∂ 3) (M := EuclideanHalfSpace 3)
    (n := ∞)).diffeomorph_comp_linear halfCollarLinearEquiv.symm
      (fun v => by
        rw [add_zero, ← halfCollarLinearEquiv_range, ContinuousLinearEquiv.apply_symm_apply,
          add_zero])
      halfCollarModelDiffeomorph
  exact h

section Interior

abbrev openHalfSpaceOpens : TopologicalSpace.Opens (EuclideanHalfSpace 3) :=
  DifferentialGeometry.Manifold.intrinsicInterior (𝓡∂ 3) ∞ (by simp)

theorem isSmoothEmbedding_interiorAtlasDiffeomorph :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens)
    haveI := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens)
    IsSmoothEmbedding (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens)) := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens)
  have _ := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens)
  exact (IsSmoothEmbedding.id (I := 𝓡∂ 3) (M := openHalfSpaceOpens)
    (n := ∞)).diffeomorph_comp_fromHalfSpace
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens))

theorem isSmoothEmbedding_interiorAtlasDiffeomorph_symm :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens)
    haveI := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens)
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens)).symm := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens)
  have _ := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens)
  have hs : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at h1
  exact (IsSmoothEmbedding.id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := openHalfSpaceOpens) (n := ∞)).diffeomorph_comp_toHalfSpace
      (EuclideanSpace.single 0 1) hs (fun _ => modelWithCornersSelf_shift_range _)
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens)).symm

theorem halfSpaceBoundaryShift_two :
    halfSpaceBoundaryShift 0 ≠ 0 ∧
      ∀ v, v + halfSpaceBoundaryShift 0 ∈ range (𝓡∂ 2) ↔ v ∈ range (𝓡∂ 2) :=
  ⟨halfSpaceBoundaryShift_ne_zero 0, fun _ => halfSpaceBoundaryShift_range⟩

end Interior

end Manifold
