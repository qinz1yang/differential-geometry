import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
import DifferentialGeometry.Topology.PiecewiseLinear.EuclideanPolyhedralManifold
import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushStages
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphApproximation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_simplicialComplex_invFunOn_image_of_isPolyhedralManifoldWithBoundary
    {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → M}
    (hu : IsPLHomeomorphInto n u P) {N : Set M}
    (hN : IsPolyhedralManifoldWithBoundary (n := n) m N) (hNP : N ⊆ u '' P) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K.faces.Finite ∧ K.space = Function.invFunOn u P '' N ∧
        IsCombinatorialManifoldWithBoundary m K := by
  obtain ⟨T, hT⟩ := hN
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hid : IsPiecewiseAffineOn (id : EuclideanSpace ℝ (Fin T.ambientDim) → _)
      T.piece.complex.space :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron T.piece.isPolyhedron_space
      (subset_univ _)
  have hmap : IsPLOn T.ambientDim n (T.piece.map ∘ id) T.piece.complex.space :=
    T.piece.isPLOn_comp hid (mapsTo_id _)
  have hmaps : MapsTo (T.piece.map ∘ id) T.piece.complex.space (u '' P) :=
    fun x hx => hNP (T.piece.bijOn.mapsTo hx)
  have hpa : IsPiecewiseAffineOn (Function.invFunOn u P ∘ T.piece.map ∘ id)
      T.piece.complex.space :=
    isPLOn_iff_isPiecewiseAffineOn.mp
      (IsPLOn.comp_of_mapsTo (hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn) hmap hmaps)
  have hsec : ∀ z ∈ u '' P, u (Function.invFunOn u P z) = z := fun z hz =>
    hu.injOn.bijOn_image.invOn_invFunOn.2 hz
  have hinj : InjOn (Function.invFunOn u P ∘ T.piece.map ∘ id) T.piece.complex.space := by
    intro x hx y hy hxy
    refine T.piece.bijOn.injOn hx hy ?_
    have hx' := hsec _ (hmaps hx)
    have hy' := hsec _ (hmaps hy)
    simp only [Function.comp_apply, id] at hxy hx' hy'
    rw [← hx', ← hy', hxy]
  have himg : (Function.invFunOn u P ∘ T.piece.map ∘ id) '' T.piece.complex.space =
      Function.invFunOn u P '' N := by
    rw [image_comp, image_comp, image_id, T.piece.bijOn.image_eq]
  have hpoly := T.piece.isPolyhedron_space.image_of_isPiecewiseAffineOn hpa hinj
  obtain ⟨K, hKfin, hKspace⟩ := (himg ▸ hpoly).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  refine ⟨K, hKfin, hKspace,
    hT.of_isPLHomeomorphOn (f := Function.invFunOn u P ∘ T.piece.map ∘ id) ?_⟩
  rw [hKspace, ← himg]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn T.piece.isPolyhedron_space hpa
    hinj.bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
