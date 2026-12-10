module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

def _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty (C : CompactCarrier.{u}) : Geometrization.GraphPresentation.BoundaryTori C 0 where
  collar i := i.elim0
  source_eq i := i.elim0
  boundary_zero i := i.elim0
  disjoint i := i.elim0

@[simp]
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty_image (C : CompactCarrier.{u}) :
    (Geometrization.GraphPresentation.BoundaryTori.empty C).image = ∅ := by
  simp [Geometrization.GraphPresentation.BoundaryTori.image]

theorem closedCarrier_boundary_eq_empty (P : ConnectedClosedOrientedManifold.{u} 3) :
    (Geometrization.carrier P).model.boundary (Geometrization.carrier P).Carrier = ∅ := by
  change (𝓡 3).boundary P.Carrier = _
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

namespace RawGraphPresentation

def _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration (P : ConnectedClosedOrientedManifold.{u} 3)
    (F : Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier P) ⊤) : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) where
  cutCarrier := Geometrization.carrier P
  components := Geometrization.components P
  fibration _ := F
  pairing := emptyTorusPairing _
  externalCount := 0
  external := Geometrization.GraphPresentation.BoundaryTori.empty _
  cutExternal := Geometrization.GraphPresentation.BoundaryTori.empty _
  external_exhausted := by
    rw [closedCarrier_boundary_eq_empty, Geometrization.GraphPresentation.BoundaryTori.empty_image]
  cut_boundary_exhausted := by
    rw [closedCarrier_boundary_eq_empty, Geometrization.GraphPresentation.BoundaryTori.empty_image, Set.union_empty,
      iUnion_block_emptyTorusPairing]
  external_disjoint := by
    rw [iUnion_block_emptyTorusPairing]
    exact Set.empty_disjoint _
  reconstruction := emptyTorusPairingHomeomorph _
  quotient_smooth := contMDiff_id
  quotient_oriented x := by
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · change v = mfderiv _ _ (id : P.Carrier → P.Carrier) x v
      rw [mfderiv_id]
      rfl
    · exact Equiv.congr_fun (Orientation.map_refl (Fin 3)) _
  interiorImage := (Geometrization.carrier P).interior
  interiorDiffeomorph := Diffeomorph.refl _ _ ∞
  interior_map _ := rfl
  seam i := i.elim0
  seam_source i := i.elim0
  seam_zero i := i.elim0
  seam_positive i := i.elim0
  seam_negative i := i.elim0
  seam_interior i := i.elim0
  seam_disjoint i := i.elim0
  marked_collar i := i.elim0
  external_seam_disjoint i := i.elim0
  leftPiece i := i.elim0
  rightPiece i := i.elim0
  left_owned i := i.elim0
  right_owned i := i.elim0
  externalPiece i := i.elim0
  external_owned i := i.elim0

variable (P : ConnectedClosedOrientedManifold.{u} 3) (F : Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier P) ⊤)

@[simp]
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration_components_count :
    (Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration P F).components.count = 1 := rfl

@[simp]
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration_pairing_count :
    (Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration P F).pairing.count = 0 := rfl

@[simp]
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration_externalCount :
    (Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration P F).externalCount = 0 := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration_fibration (i : Fin (Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration P F).components.count) :
    (Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration P F).fibration i = F := rfl

end RawGraphPresentation


abbrev planeComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem planeComplex_mem_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planeComplex x ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere x

theorem planeComplex_symm_mem_sphere (z : sphere (0 : ℂ) 1) :
    planeComplex.symm z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere z

def sphereOneDiffeomorphCircle :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun x := ⟨planeComplex x, planeComplex_mem_sphere x⟩
  invFun z := ⟨planeComplex.symm z, planeComplex_symm_mem_sphere z⟩
  left_inv x := Subtype.ext (planeComplex.symm_apply_apply x.val)
  right_inv z := Subtype.ext (planeComplex.apply_symm_apply (z : ℂ))
  contMDiff_toFun :=
    (planeComplex.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      planeComplex_mem_sphere
  contMDiff_invFun :=
    (planeComplex.symm.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      planeComplex_symm_mem_sphere

def sphereTwoSurface : Geometrization.GraphPresentation.CompactSurface.{0} where
  kind := .closed
  Carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  charts := inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) _)
  smooth := inferInstanceAs (IsManifold (𝓡 2) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  connected :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))

abbrev productChart :
    sphereTwoTimesCircleLift.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      SphereTwoTimesCircle :=
  sphereTwoTimesCircleModelCopy.equiv.symm

def sphereTwoTimesCircleProjection :
    C((⊤ : TopologicalSpace.Opens (Geometrization.carrier sphereTwoTimesCircleLift).Carrier),
      sphereTwoSurface.Carrier) :=
  ⟨fun x => (productChart x.val).1,
    continuous_fst.comp (productChart.continuous.comp continuous_subtype_val)⟩

def sphereTwoTimesCircleCircleFibration :
    Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier sphereTwoTimesCircleLift) ⊤ where
  base := sphereTwoSurface
  projection := sphereTwoTimesCircleProjection
  surjective b := ⟨⟨productChart.symm (b, sphereOneDiffeomorphCircle.symm 1), trivial⟩, by
    change (productChart (productChart.symm _)).1 = b
    rw [Diffeomorph.apply_symm_apply]⟩
  smooth := contMDiff_fst.comp (productChart.contMDiff.comp contMDiff_subtype_val)
  neighborhood _ := ⊤
  mem_neighborhood _ := trivial
  trivialization _ :=
    (Diffeomorph.opensOfForallMem (TopologicalSpace.Opens.comap sphereTwoTimesCircleProjection ⊤)
        (fun _ => trivial)).trans
      ((Manifold.topOpensDiffeomorph (I := 𝓡 3)
          (Geometrization.carrier sphereTwoTimesCircleLift).Carrier).trans
        (productChart.trans
          ((Manifold.topOpensDiffeomorph (I := 𝓡 2)
              (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
            sphereOneDiffeomorphCircle)))
  projection_trivialization _ _ := rfl

@[simp]
theorem sphereTwoTimesCircleCircleFibration_base :
    sphereTwoTimesCircleCircleFibration.base = sphereTwoSurface := rfl

theorem sphereTwoTimesCircleProjection_apply
    (x : (⊤ : TopologicalSpace.Opens (Geometrization.carrier sphereTwoTimesCircleLift).Carrier)) :
    sphereTwoTimesCircleProjection x = (sphereTwoTimesCircleModelCopy.equiv.symm x.val).1 :=
  rfl

def sphereTwoTimesCircleRawGraphPresentation :
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier sphereTwoTimesCircleLift) :=
  Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration _ sphereTwoTimesCircleCircleFibration

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
