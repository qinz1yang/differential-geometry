module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientationTransport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothTorusReconstruction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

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
