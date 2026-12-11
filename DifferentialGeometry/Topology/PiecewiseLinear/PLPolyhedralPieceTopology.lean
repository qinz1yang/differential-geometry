module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionTransport

@[expose] public section

section ChartComplexPieceBody

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [HasGroupoid X (plGroupoid n)]
  (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))

noncomputable def chartPieceOfComplex (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) [Finite K.faces]
    (hK : K.space ⊆ e.target) : PLPieceIn (EuclideanSpace ℝ (Fin n)) n X (e.symm '' K.space) where
  complex := K
  finite_faces := Set.toFinite K.faces
  map := e.symm
  bijOn := (injOn_symm_of_subset_target e hK).bijOn_image
  continuousOn := e.continuousOn_symm.mono hK
  isPiecewiseAffineOn_chart :=
    isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron e he (isPolyhedron_space K) hK
  isPiecewiseAffineOn_chart_symm :=
    isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron e he (isPolyhedron_space K) hK

private theorem exists_chartPiece_of_isPolyhedron
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsPolyhedron C) (hCe : C ⊆ e.target) :
    ∃ T : PLPieceIn (EuclideanSpace ℝ (Fin n)) n X (e.symm '' C), T.complex.space = C := by
  obtain ⟨K, hfin, hKspace⟩ := hC.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  rw [← hKspace]
  exact ⟨chartPieceOfComplex e he K (hKspace.symm ▸ hCe), rfl⟩

theorem isPolyhedralBall_chart_symm_image (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsPLBall m C) (hCe : C ⊆ e.target) :
    IsPolyhedralBall (n := n) m (e.symm '' C) := by
  obtain ⟨T, hT⟩ := exists_chartPiece_of_isPolyhedron e he hC.isPolyhedron hCe
  exact ⟨⟨n, T⟩, hT.symm ▸ hC⟩

theorem isPolyhedralSphere_chart_symm_image (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsPLSphere m C) (hCe : C ⊆ e.target) :
    IsPolyhedralSphere (n := n) m (e.symm '' C) := by
  obtain ⟨T, hT⟩ := exists_chartPiece_of_isPolyhedron e he hC.isPolyhedron hCe
  exact ⟨⟨n, T⟩, hT.symm ▸ hC⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ChartComplexPieceBody

section PieceTransportBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isGlueIso_of_faces_eq_linearEquiv [DecidableEq E] [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) (K' : Geometry.SimplicialComplex ℝ F) (L : E ≃ₗ[ℝ] F)
    (hfaces : K'.faces = simplicialImageFaces K L) : IsGlueIso K K' L L.symm := by
  refine ⟨fun s hs => hfaces.symm.subset ⟨s, hs, rfl⟩, ?_,
    fun _ _ v _ => L.symm_apply_apply v, fun _ _ v _ => L.apply_symm_apply v⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hfaces.subset ht
  rw [Finset.image_image]
  have heq : s.image (L.symm ∘ L) = s.image id :=
    Finset.image_congr fun v _ => L.symm_apply_apply v
  rwa [heq, Finset.image_id]

theorem PLPieceIn.exists_transport_with_regularNeighborhood
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPieceIn F n X Y, ∃ B' : Geometry.SimplicialComplex ℝ F,
      B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' L L.symm ∧
        (∀ x ∈ B.space, T'.map (L x) = T.map x) ∧
          T'.map '' (regularNeighborhoodIn T'.complex B'.space).space =
            T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  obtain ⟨T', hfaces, hmap⟩ := T.exists_transport L
  have hiso := isGlueIso_of_faces_eq_linearEquiv T.complex T'.complex L hfaces
  obtain ⟨B', hB', hisoB⟩ := hiso.exists_subcomplex B hB
  have hsub := space_mono_of_faces_subset hB
  have hsimp : EqOn (simplicialMap T.complex L) L T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hsimpB : EqOn (simplicialMap B L) L B.space :=
    simplicialMap_eq_of_forall_affineOn B L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have himageB : simplicialMap T.complex L '' B.space = B'.space :=
    ((hsimp.mono hsub).image_eq.trans hsimpB.image_eq.symm).trans hisoB.image_left
  have hreg : L '' (regularNeighborhoodIn T.complex B.space).space =
      (regularNeighborhoodIn T'.complex B'.space).space := by
    have hh := hiso.image_regularNeighborhoodIn hsub
    rw [himageB] at hh
    exact (hsimp.mono (space_regularNeighborhoodIn_subset _ _)).image_eq.symm.trans hh
  refine ⟨T', B', hB', hisoB, fun x hx => hmap x (hsub hx), ?_⟩
  rw [← hreg, image_image]
  exact (show EqOn (T'.map ∘ L) T.map (regularNeighborhoodIn T.complex B.space).space from
    fun x hx => hmap x (space_regularNeighborhoodIn_subset _ _ hx)).image_eq

open Classical in
theorem PLPieceIn.exists_pLPiece_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : PLPieceIn E n X Y) (B : Geometry.SimplicialComplex ℝ E)
    (hB : B.faces ⊆ T.complex.faces) :
    ∃ T' : PLPiece n X Y,
      ∃ B' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin T'.ambientDim)),
        ∃ φ : E → EuclideanSpace ℝ (Fin T'.ambientDim),
          ∃ φ' : EuclideanSpace ℝ (Fin T'.ambientDim) → E,
            B'.faces ⊆ T'.piece.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.piece.map (simplicialMap B φ x) = T.map x) ∧
                T'.piece.map '' (regularNeighborhoodIn T'.piece.complex B'.space).space =
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨T', B', hB', hiso, hmap, hreg⟩ := T.exists_transport_with_regularNeighborhood L B hB
  refine ⟨⟨Module.finrank ℝ E, T'⟩, B', L, L.symm, hB', hiso, ?_, hreg⟩
  intro x hx
  have heq := simplicialMap_eq_of_forall_affineOn B L
    (fun _ _ => ⟨(L : E →ₗ[ℝ] _).toAffineMap, fun _ _ => rfl⟩) hx
  exact (congrArg T'.map heq).trans (hmap x hx)

end DifferentialGeometry.Topology.PiecewiseLinear

end PieceTransportBody
