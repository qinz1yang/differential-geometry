module

public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

def CompactCarrier.opposite (C : CompactCarrier.{u}) : CompactCarrier.{u} :=
  { C with orientation := C.orientation.opposite }

def CompactCarrier.Components.opposite {C : CompactCarrier.{u}} (D : C.Components) :
    C.opposite.Components where
  count := D.count
  count_pos := D.count_pos
  piece := D.piece
  closed := D.closed
  connected := D.connected
  disjoint := D.disjoint
  covers := D.covers
  interior_connected := D.interior_connected

def TorusGluing.opposite {C : CompactCarrier.{u}} (G : TorusGluing C) :
    TorusGluing C.opposite where
  count := G.count
  gluing := G.gluing
  leftParam := G.leftParam
  rightParam := G.rightParam
  matching := G.matching
  matching_eq := G.matching_eq
  torusOrientation := G.torusOrientation
  leftCollar := G.leftCollar
  rightCollar := G.rightCollar
  left_source := G.left_source
  right_source := G.right_source
  left_zero := G.left_zero
  right_zero := G.right_zero
  boundary_exhausted := G.boundary_exhausted

set_option backward.isDefEq.respectTransparency false in
def Smooth.opposite {C : CompactCarrier.{u}} {G : TorusGluing C}
    (A : Smooth G) : Smooth G.opposite := by
  let := A.charts
  let := A.smooth
  refine {
    charts := A.charts
    smooth := A.smooth
    orientation := A.orientation.opposite
    quotient_smooth := A.quotient_smooth
    quotient_oriented := by
      intro x
      obtain ⟨L, hL, ho⟩ := A.quotient_oriented x
      refine ⟨L, hL, ?_⟩
      change Orientation.map (Fin 3) L (-C.orientation.orientation x) =
        -A.orientation.orientation (G.quotientMap x)
      rw [Orientation.map_neg]
      exact congrArg Neg.neg ho
    boundary_reversing := by
      intro i t
      obtain ⟨L, R, hL, hR, ho⟩ := A.boundary_reversing i t
      refine ⟨L, R, hL, hR, ?_⟩
      change Orientation.map (Fin 3) L.symm
          (-C.orientation.orientation (G.leftCollar i (t, halfZero))) =
        -Orientation.map (Fin 3) R.symm
          (-C.orientation.orientation (G.rightCollar i (G.matching i t, halfZero)))
      rw [Orientation.map_neg, Orientation.map_neg, neg_neg]
      simpa only [neg_neg] using congrArg Neg.neg ho
    interiorImage := A.interiorImage
    interiorDiffeomorph := A.interiorDiffeomorph
    interior_map := A.interior_map
    seam := A.seam
    seam_source := A.seam_source
    seam_zero := A.seam_zero
    seam_positive := A.seam_positive
    seam_negative := A.seam_negative }

def GeometricDecomposition.opposite {P : ConnectedClosedOrientedManifold.{u} 3}
    (D : GeometricDecomposition P) : GeometricDecomposition P.opposite where
  carrier := D.carrier.opposite
  components := D.components.opposite
  boundary := D.boundary.opposite
  smoothGluing := D.smoothGluing.opposite
  reconstruction := ⟨D.reconstruction.val,
    Diffeomorph.preservesOrientation_opposite D.reconstruction.property⟩
  incompressible := D.incompressible
  leftPiece := D.leftPiece
  rightPiece := D.rightPiece
  left_owned := D.left_owned
  right_owned := D.right_owned
  geometry := D.geometry

theorem GeometricDecomposition.opposite_geometry
    {P : ConnectedClosedOrientedManifold.{u} 3} (D : GeometricDecomposition P) :
    D.opposite.geometry = D.geometry := rfl

theorem GeometricDecomposition.opposite_torus_maps
    {P : ConnectedClosedOrientedManifold.{u} 3} (D : GeometricDecomposition P)
    (i : Fin D.boundary.count) :
    D.opposite.smoothGluing.torusInPrime D.opposite.reconstruction i =
      D.smoothGluing.torusInPrime D.reconstruction i := rfl

def GeometrizationCertificate.opposite {M : ConnectedClosedOrientedManifold.{u} 3}
    (C : GeometrizationCertificate M) : GeometrizationCertificate M.opposite := by
  let L := C.primeData.factors
  let f : ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).opposite.toClosedOrientedManifold
      M.opposite.toClosedOrientedManifold :=
    ⟨C.primeData.reconstruction.val,
      Diffeomorph.preservesOrientation_opposite C.primeData.reconstruction.property⟩
  refine {
    primeData := {
      factors := L.map ConnectedClosedOrientedManifold.opposite
      factors_nonempty := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_map, List.length_nil] at hlen
        exact C.primeData.factors_nonempty (List.length_eq_zero_iff.mp hlen)
      prime := ?_
      reconstruction := (finiteConnectedSum_opposite L).some.symm.trans f }
    geometricFactors := ?_ }
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    exact C.primeData.prime Q hQ
  · intro i
    let j : Fin L.length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    simpa only [List.get_eq_getElem, List.getElem_map] using (C.geometricFactors j).opposite

theorem GeometrizationCertificate.opposite_factor_count
    {M : ConnectedClosedOrientedManifold.{u} 3} (C : GeometrizationCertificate M) :
    C.opposite.primeData.factors.length = C.primeData.factors.length :=
  List.length_map _

theorem geometrizes_of_diffeomorph
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) (h : Geometrizes M) :
    Geometrizes N := by
  rcases f.preservesOrientation_or_preservesOrientation_opposite
    M.orientation N.orientation with hf | hf
  · exact geometrizes_of_orientedDiffeomorph ⟨f, hf⟩ h
  · obtain ⟨C⟩ := h
    have hp : f.preservesOrientation M.orientation.opposite N.orientation := by
      simpa only [ManifoldOrientation.opposite_opposite] using
        Diffeomorph.preservesOrientation_opposite hf
    exact geometrizes_of_orientedDiffeomorph (M := M.opposite) (N := N) ⟨f, hp⟩ ⟨C.opposite⟩

end DifferentialGeometry.Topology.ThreeManifold

section BoundaryOrientationReversal

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem torusMonodromyReversal_of_exchange (C : CompactCarrier.{u})
    (F : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hF : F.preservesOrientation C.orientation.opposite C.orientation)
    (l r0 : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hlSource : l.source = halfCollarSource) (hrSource : r0.source = halfCollarSource)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (hex : ∀ p ∈ halfCollarSource, F (l p) = r0 (f p.1, p.2)) :
    ReversesBoundaryOrientation C l (fun p => r0 (f p.1, p.2)) := by
  intro t
  let q : Torus × EuclideanHalfSpace 1 := (t, halfZero)
  let r : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ :=
    (f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans
      r0
  have hq : q ∈ halfCollarSource := by change (0 : ℝ) < 1; norm_num
  have hl : q ∈ l.source := by
    rw [hlSource]
    exact hq
  have hr : q ∈ r.source := by
    refine ⟨mem_univ _, ?_⟩
    change (f q.1, q.2) ∈ r0.source
    rw [hrSource]
    exact hq
  let L := ((l.isLocalDiffeomorphAt
    halfCollarModel C.model ∞ hl).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hRloc := r.isLocalDiffeomorphAt halfCollarModel C.model ∞ hr
  let R := (hRloc.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let D := ((F).mfderivToContinuousLinearEquiv
    (by simp) (l q)).toLinearEquiv
  refine ⟨L, R, fun v => rfl, fun v => rfl, ?_⟩
  have hevent : (F) ∘ l =ᶠ[𝓝 q] r := by
    filter_upwards [l.open_source.mem_nhds hl] with p hp
    exact hex p (by rwa [hlSource] at hp)
  have hLR : R = L.trans D := by
    apply LinearEquiv.ext
    intro v
    change mfderiv halfCollarModel C.model r q v =
      mfderiv C.model C.model (F)
        (l q)
        (mfderiv halfCollarModel C.model l q v)
    rw [← mfderiv_comp_apply q
      (F.contMDiff.mdifferentiableAt (by simp))
      (l.mdifferentiableAt (by simp) hl)]
    exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq hevent).symm v
  let O : ManifoldOrientation C.model C.Carrier 3 :=
    C.orientation
  have hpoint : F (l q) = r q :=
    hex q hq
  have hneg : Orientation.map (Fin 3) D (O.orientation (l q)) =
      -O.orientation (r q) := by
    have h := hF (l q)
    change Orientation.map (Fin 3) D (-O.orientation (l q)) =
      O.orientation (F (l q)) at h
    rw [Orientation.map_neg, hpoint] at h
    let a : Orientation ℝ (TangentSpace C.model (r q)) (Fin 3) :=
      Orientation.map (Fin 3) D (O.orientation (l q))
    let b : Orientation ℝ (TangentSpace C.model (r q)) (Fin 3) := O.orientation (r q)
    have hh : -a = b := h
    change a = -b
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -b := congrArg Neg.neg hh
  change Orientation.map (Fin 3) L.symm (O.orientation (l q)) =
    -Orientation.map (Fin 3) R.symm (O.orientation (r q))
  apply (Orientation.map (Fin 3) R).injective
  erw [Orientation.map_neg, ← Orientation.map_symm (Fin 3) R, Equiv.apply_symm_apply]
  erw [hLR, DifferentialGeometry.orientation_map_trans,
    ← Orientation.map_symm (Fin 3) L, Equiv.apply_symm_apply]
  exact hneg

theorem reversesBoundaryOrientation_opposite {C : CompactCarrier.{u}}
    {l r : Torus × EuclideanHalfSpace 1 → C.Carrier}
    (h : ReversesBoundaryOrientation C l r) : ReversesBoundaryOrientation C.opposite l r := by
  intro t
  obtain ⟨L, R, hL, hR, ho⟩ := h t
  refine ⟨L, R, hL, hR, ?_⟩
  change Orientation.map (Fin 3) L.symm (-C.orientation.orientation (l (t, halfZero))) =
    -Orientation.map (Fin 3) R.symm (-C.orientation.orientation (r (t, halfZero)))
  rw [Orientation.map_neg, Orientation.map_neg, ho]

end DifferentialGeometry.Topology.ThreeManifold
end

end BoundaryOrientationReversal
