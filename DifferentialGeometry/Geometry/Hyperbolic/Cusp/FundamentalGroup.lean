/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Cover
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.CuspSliceTransport
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation
public import DifferentialGeometry.Topology.Covering.FundamentalGroup.CoveringSquareApplications

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold (halfSpaceOneLift)
open scoped Manifold

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

def continuousCuspMap (Tr : HyperbolicTruncation H) (i : Fin Tr.count) :
    C(CuspHalfSpace, H.Carrier) :=
  ⟨Tr.cuspMap i, (Tr.cuspEmbedding i).isEmbedding.continuous⟩

theorem continuousCuspMap_comp_cuspSlice_apply (Tr : HyperbolicTruncation H)
    (i : Fin Tr.count) (r : EuclideanHalfSpace 1) (x : DifferentialGeometry.Topology.Torus) :
    ((Tr.continuousCuspMap i).comp (cuspSlice r)) x = Tr.cuspMap i (x, r) :=
  rfl

theorem slice_injective_of_depth (Tr : HyperbolicTruncation H) (i : Fin Tr.count)
    (r s : EuclideanHalfSpace 1) (x : DifferentialGeometry.Topology.Torus)
    (h : Function.Injective
      (FundamentalGroup.map ((Tr.continuousCuspMap i).comp (cuspSlice r)) x)) :
    Function.Injective
      (FundamentalGroup.map ((Tr.continuousCuspMap i).comp (cuspSlice s)) x) :=
  (MonoidHom.ker_eq_bot_iff _).mp
    ((DifferentialGeometry.Geometry.Hyperbolic.cuspSlice_kernel_comp (Tr.continuousCuspMap i) r s x).symm.trans
      ((MonoidHom.ker_eq_bot_iff _).mpr h))

private theorem slice_injective_of_covering_square (Tr : HyperbolicTruncation H) (i : Fin Tr.count)
    (r : EuclideanHalfSpace 1) {L E : Type*} [TopologicalSpace L] [TopologicalSpace E]
    [SimplyConnectedSpace L] (q : C(L, DifferentialGeometry.Topology.Torus)) (p : C(E, H.Carrier))
    (j : C(L, E)) (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (hp : IsCoveringMap p) (comm : ∀ z, p (j z) = Tr.cuspMap i (q z, r))
    (hj : Function.Injective j) (x : DifferentialGeometry.Topology.Torus) :
    Function.Injective
      (FundamentalGroup.map ((Tr.continuousCuspMap i).comp (cuspSlice r)) x) :=
  DifferentialGeometry.Topology.fundamentalGroup_map_injective_of_covering_square_of_surjective
    q p ((Tr.continuousCuspMap i).comp (cuspSlice r)) j hq hp
    (fun z => (comm z).trans (Tr.continuousCuspMap_comp_cuspSlice_apply i r (q z)).symm)
    hj hqs x

private theorem slice_injective_of_covering (Tr : HyperbolicTruncation H) (i : Fin Tr.count)
    (r : EuclideanHalfSpace 1) {E : Type*} [TopologicalSpace E] (p : C(E, H.Carrier))
    (hp : IsCoveringMap p) (S : Set E)
    (hT : p '' S = Set.range ((Tr.continuousCuspMap i).comp (cuspSlice r)))
    (hS : ∀ y : p ⁻¹' Set.range ((Tr.continuousCuspMap i).comp (cuspSlice r)),
      (y : E) ∈ S → SimplyConnectedSpace (connectedComponent y))
    (x : DifferentialGeometry.Topology.Torus) :
    Function.Injective
      (FundamentalGroup.map ((Tr.continuousCuspMap i).comp (cuspSlice r)) x) :=
  DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_covering_image_eq_range
    p hp S ((Tr.continuousCuspMap i).comp (cuspSlice r))
    ((Tr.cuspEmbedding i).isEmbedding.comp (cuspSlice_isEmbedding r)) hT hS x

theorem boundaryMap_injective_of_zero_slice (Tr : HyperbolicTruncation H)
    (i : Fin Tr.count) (x : DifferentialGeometry.Topology.Torus)
    (h : Function.Injective (FundamentalGroup.map
      ((Tr.continuousCuspMap i).comp (cuspSlice DifferentialGeometry.Topology.ThreeManifold.halfZero)) x)) :
    Function.Injective (FundamentalGroup.map (Tr.boundary.boundaryMap i) x) :=
  DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_comp_eq
    (Tr.boundary.boundaryMap i) Tr.inclusion
    ((Tr.continuousCuspMap i).comp (cuspSlice DifferentialGeometry.Topology.ThreeManifold.halfZero))
    (fun y => (Tr.cusp_zero i y).symm) x h

theorem continuousCuspMap_fundamentalGroup_injective (Tr : HyperbolicTruncation H)
    (i : Fin Tr.count) (p : CuspHalfSpace) :
    Function.Injective (FundamentalGroup.map (Tr.continuousCuspMap i) p) := by
  rcases p with ⟨x, r⟩
  have hsec (y : H.Carrier) (v w : TangentSpace (𝓡 3) y) :
      Geometry.Curvature.metricRm04StandardAt H.metric y v w w v =
        -(1 / 4 : ℝ) * (H.metric.inner y v v * H.metric.inner y w w -
          H.metric.inner y v w * H.metric.inner y v w) :=
    Geometry.Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq
      H.metric (-(1 / 4 : ℝ)) y (H.curvature y) v w
  obtain ⟨q, P, hq, hqs, hP, hcomm⟩ :=
    exists_native_cover_square_of_curvature_identity Tr i hsec 1 (by norm_num)
  have hone := Tr.slice_injective_of_covering_square i (halfSpaceOneLift 1)
    q P (modelSlice 1 1) hq hqs hP (hcomm 1 (by norm_num))
    (modelSlice_injective 1 1) x
  have hr := Tr.slice_injective_of_depth i (halfSpaceOneLift 1) r x hone
  intro a b hab
  obtain ⟨a, rfl⟩ := (cuspSlice_fundamentalGroup_bijective r x).surjective a
  obtain ⟨b, rfl⟩ := (cuspSlice_fundamentalGroup_bijective r x).surjective b
  apply congrArg (FundamentalGroup.map (cuspSlice r) x)
  apply hr
  simp only [DifferentialGeometry.Topology.fundamentalGroup_map_comp, ContinuousMap.comp_apply,
    cuspSlice_apply]
  change FundamentalGroup.map (Tr.continuousCuspMap i) (x, r)
      (FundamentalGroup.map (cuspSlice r) x a) =
    FundamentalGroup.map (Tr.continuousCuspMap i) (x, r)
      (FundamentalGroup.map (cuspSlice r) x b)
  exact hab

end HyperbolicTruncation

end DifferentialGeometry.Geometry.Hyperbolic
