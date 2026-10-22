import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpaceOCX
import DifferentialGeometry.Topology.Manifold.InteriorAtlas

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

def halfCollarLinearEquiv_OCX :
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

theorem halfCollarLinearEquiv_OCX_apply_zero
    (v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    halfCollarLinearEquiv_OCX v 0 = v.2 0 := rfl

theorem halfCollarLinearEquiv_OCX_range
    {v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)} :
    halfCollarLinearEquiv_OCX v + 0 ∈ range (𝓡∂ 3) ↔
      v ∈ range (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) := by
  rw [add_zero, range_modelWithCornersEuclideanHalfSpace, ModelWithCorners.range_prod,
    ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  simp [halfCollarLinearEquiv_OCX_apply_zero]

def halfCollarModelDiffeomorph_OCX :
    Diffeomorph (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) (EuclideanHalfSpace 3)
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
        (EuclideanHalfSpace 1)) ∞ :=
  modelAffineDiffeomorph_OCX (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
    halfCollarLinearEquiv_OCX.symm 0 (fun v => by
      rw [add_zero, ← halfCollarLinearEquiv_OCX_range, ContinuousLinearEquiv.apply_symm_apply,
        add_zero])

theorem isSmoothEmbedding_halfCollarModelDiffeomorph_OCX :
    IsSmoothEmbedding (𝓡∂ 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ∞
      halfCollarModelDiffeomorph_OCX := by
  have h := (IsSmoothEmbedding.id (I := 𝓡∂ 3) (M := EuclideanHalfSpace 3)
    (n := ∞)).diffeomorph_comp_linear_OCX halfCollarLinearEquiv_OCX.symm
      (fun v => by
        rw [add_zero, ← halfCollarLinearEquiv_OCX_range, ContinuousLinearEquiv.apply_symm_apply,
          add_zero])
      halfCollarModelDiffeomorph_OCX
  exact h

section Interior

abbrev openHalfSpaceOpens_OCX : TopologicalSpace.Opens (EuclideanHalfSpace 3) :=
  DifferentialGeometry.Manifold.intrinsicInterior (𝓡∂ 3) ∞ (by simp)

theorem isSmoothEmbedding_interiorAtlasDiffeomorph_OCX :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens_OCX)
    haveI := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens_OCX)
    IsSmoothEmbedding (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens_OCX)) := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens_OCX)
  have _ := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens_OCX)
  exact (IsSmoothEmbedding.id (I := 𝓡∂ 3) (M := openHalfSpaceOpens_OCX)
    (n := ∞)).diffeomorph_comp_fromHalfSpace_OCX
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens_OCX))

theorem isSmoothEmbedding_interiorAtlasDiffeomorph_symm_OCX :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens_OCX)
    haveI := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
      (M := openHalfSpaceOpens_OCX)
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens_OCX)).symm := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens_OCX)
  have _ := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞
    (M := openHalfSpaceOpens_OCX)
  have hs : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at h1
  exact (IsSmoothEmbedding.id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := openHalfSpaceOpens_OCX) (n := ∞)).diffeomorph_comp_toHalfSpace_OCX
      (EuclideanSpace.single 0 1) hs (fun _ => modelWithCornersSelf_shift_range_OCX _)
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞
        (M := openHalfSpaceOpens_OCX)).symm

theorem halfSpaceBoundaryShift_OCX_two :
    halfSpaceBoundaryShift_OCX 0 ≠ 0 ∧
      ∀ v, v + halfSpaceBoundaryShift_OCX 0 ∈ range (𝓡∂ 2) ↔ v ∈ range (𝓡∂ 2) :=
  ⟨halfSpaceBoundaryShift_OCX_ne_zero 0, fun _ => halfSpaceBoundaryShift_OCX_range⟩

end Interior

end Manifold
