module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
abbrev ProductHalfSpaceBoundary.E2 := EuclideanSpace ℝ (Fin 2)
abbrev ProductHalfSpaceBoundary.EuclideanSpace1 := EuclideanSpace ℝ (Fin 1)
abbrev ProductHalfSpaceBoundary.ProductEuclideanSpace := ProductHalfSpaceBoundary.E2 × ProductHalfSpaceBoundary.EuclideanSpace1
abbrev ProductHalfSpaceBoundary.HalfSpaceProduct := ModelProd ProductHalfSpaceBoundary.E2 (EuclideanHalfSpace 1)
abbrev ProductHalfSpaceBoundary.SphereHalfSpaceModel := (𝓡 2).prod (𝓡∂ 1)
def zH : EuclideanHalfSpace 1 := ⟨0, by simp⟩
def inward : ProductHalfSpaceBoundary.ProductEuclideanSpace := (0, WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))

def productHalfSpaceBoundaryInclusion (x : ProductHalfSpaceBoundary.E2) : ProductHalfSpaceBoundary.HalfSpaceProduct := (x, zH)

theorem productHalfSpaceBoundaryInclusion_apply (x : ProductHalfSpaceBoundary.E2) :
    ProductHalfSpaceBoundary.SphereHalfSpaceModel (productHalfSpaceBoundaryInclusion x) = (x, (0 : ProductHalfSpaceBoundary.EuclideanSpace1)) := rfl

theorem frontier_product : frontier (range ProductHalfSpaceBoundary.SphereHalfSpaceModel) = {x : ProductHalfSpaceBoundary.ProductEuclideanSpace | x.2 = 0} := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
    frontier_univ_prod_eq, EuclideanHalfSpaceInstance.frontier_range_modelWithCornersEuclideanHalfSpace_eq]
  ext x
  simp only [mem_prod, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · intro h
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  · intro h
    rw [h]
    rfl
theorem range_inclusion : range (ProductHalfSpaceBoundary.SphereHalfSpaceModel ∘ productHalfSpaceBoundaryInclusion) = {x : ProductHalfSpaceBoundary.ProductEuclideanSpace | x.2 = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro h
    refine ⟨x.1, ?_⟩
    apply Prod.ext
    · rfl
    · exact h.symm
theorem inward_enters (y : ProductHalfSpaceBoundary.ProductEuclideanSpace) (hy : y ∈ frontier (range ProductHalfSpaceBoundary.SphereHalfSpaceModel)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioc (0 : ℝ) ε, y + t • inward ∈ interior (range ProductHalfSpaceBoundary.SphereHalfSpaceModel) := by
  rw [frontier_product] at hy
  refine ⟨1, one_pos, ?_⟩
  intro t ht
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
    interior_prod_eq, interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
  change True ∧ 0 < y.2 0 + t * 1
  refine ⟨trivial, ?_⟩
  have hz : y.2 = 0 := hy
  rw [hz]
  simpa using ht.1
private theorem inclusion_derivative (y : ProductHalfSpaceBoundary.E2) :
    fderiv ℝ (ProductHalfSpaceBoundary.SphereHalfSpaceModel ∘ productHalfSpaceBoundaryInclusion ∘ (𝓡 2).symm) y =
      ContinuousLinearMap.inl ℝ ProductHalfSpaceBoundary.E2 ProductHalfSpaceBoundary.EuclideanSpace1 := by
  change fderiv ℝ (ContinuousLinearMap.inl ℝ ProductHalfSpaceBoundary.E2 ProductHalfSpaceBoundary.EuclideanSpace1 : ProductHalfSpaceBoundary.E2 → ProductHalfSpaceBoundary.ProductEuclideanSpace) y = _
  exact (ContinuousLinearMap.inl ℝ ProductHalfSpaceBoundary.E2 ProductHalfSpaceBoundary.EuclideanSpace1).fderiv
theorem inward_transverse (y : ProductHalfSpaceBoundary.E2) :
    inward ∉ range (fderiv ℝ (ProductHalfSpaceBoundary.SphereHalfSpaceModel ∘ productHalfSpaceBoundaryInclusion ∘ (𝓡 2).symm) y) := by
  rw [inclusion_derivative]
  rintro ⟨x, hx⟩
  have h := congrArg (fun z : ProductHalfSpaceBoundary.ProductEuclideanSpace => z.2 0) hx
  change (0 : ℝ) = 1 at h
  exact zero_ne_one h
theorem frontier_haar_zero :
    letI : MeasurableSpace ProductHalfSpaceBoundary.ProductEuclideanSpace := borel ProductHalfSpaceBoundary.ProductEuclideanSpace
    haveI : BorelSpace ProductHalfSpaceBoundary.ProductEuclideanSpace := ⟨rfl⟩
    ((Module.finBasis ℝ ProductHalfSpaceBoundary.ProductEuclideanSpace).addHaar : MeasureTheory.Measure ProductHalfSpaceBoundary.ProductEuclideanSpace) (frontier (range ProductHalfSpaceBoundary.SphereHalfSpaceModel)) = 0 := by
  let : MeasurableSpace ProductHalfSpaceBoundary.ProductEuclideanSpace := borel ProductHalfSpaceBoundary.ProductEuclideanSpace
  let : BorelSpace ProductHalfSpaceBoundary.ProductEuclideanSpace := ⟨rfl⟩
  let K : Submodule ℝ ProductHalfSpaceBoundary.ProductEuclideanSpace := (ContinuousLinearMap.snd ℝ ProductHalfSpaceBoundary.E2 ProductHalfSpaceBoundary.EuclideanSpace1).toLinearMap.ker
  have hK : {x : ProductHalfSpaceBoundary.ProductEuclideanSpace | x.2 = 0} = (K : Set ProductHalfSpaceBoundary.ProductEuclideanSpace) := by
    ext x
    rfl
  have hne : K ≠ ⊤ := by
    intro h
    have hm : inward ∈ K := h ▸ Submodule.mem_top
    have hz : inward.2 = 0 := hm
    have he := congrArg (fun z : ProductHalfSpaceBoundary.EuclideanSpace1 => z 0) hz
    change (1 : ℝ) = 0 at he
    exact one_ne_zero he
  rw [frontier_product, hK]
  exact MeasureTheory.Measure.addHaar_submodule (Module.finBasis ℝ ProductHalfSpaceBoundary.ProductEuclideanSpace).addHaar K hne

abbrev productHalfSpaceBoundaryModel : HasSmoothBoundary ProductHalfSpaceBoundary.ProductEuclideanSpace ProductHalfSpaceBoundary.HalfSpaceProduct ProductHalfSpaceBoundary.SphereHalfSpaceModel where
  boundaryE := ProductHalfSpaceBoundary.E2
  boundaryENormedGroup := inferInstance
  boundaryENormedSpace := inferInstance
  boundaryEInnerProductSpace := inferInstance
  boundaryEFiniteDimensional := inferInstance
  boundaryH := ProductHalfSpaceBoundary.E2
  boundaryHTopologicalSpace := inferInstance
  boundaryI := 𝓡 2
  boundaryIBoundaryless := inferInstance
  inclH := productHalfSpaceBoundaryInclusion
  inclH_continuous := continuous_id.prodMk continuous_const
  inclH_injective := fun _ _ h => congrArg Prod.fst h
  inclH_isInducing := _root_.isInducing_prodMkLeft zH
  inclH_isClosed_image := by
    rw [range_inclusion]
    exact isClosed_singleton.preimage continuous_snd
  projE := Prod.fst
  projE_continuous := continuous_fst
  projE_contDiff := contDiff_fst
  I_inclH_boundaryI_symm_contDiff := by
    change ContDiff ℝ ∞ (fun x : ProductHalfSpaceBoundary.E2 => (x, (0 : ProductHalfSpaceBoundary.EuclideanSpace1)))
    exact contDiff_id.prodMk contDiff_const
  range_I_inclH := range_inclusion.trans frontier_product.symm
  proj_inclH_compat := fun _ => rfl
  inwardCoordE := inward
  inwardCoordE_enters := inward_enters
  inwardCoordE_transverse := inward_transverse
  range_frontier_basis_addHaar_zero := by
    intro _
    exact frontier_haar_zero
  finrank_boundaryE_succ := by
    intro _
    simp [ProductHalfSpaceBoundary.ProductEuclideanSpace, ProductHalfSpaceBoundary.E2, ProductHalfSpaceBoundary.EuclideanSpace1]
end DifferentialGeometry.Topology.Manifold
