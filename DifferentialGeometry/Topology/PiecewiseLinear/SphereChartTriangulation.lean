/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Manifold.SphereCompactReduction
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PlanarJordan.StripExtension

@[expose] public section

section

open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N]

theorem exists_isSubdivision_closedStars_subset_chart_preimages
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (e : OpenPartialHomeomorph E N) (hK : K.space ⊆ e.source) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      ∀ s ∈ R.faces, ∃ y : N,
        (⋃ v ∈ s, closedStar R v) ⊆ e.source ∧
        e '' (⋃ v ∈ s, closedStar R v) ⊆
          (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source := by
  let U : N → Set E := fun y =>
    e.source ∩ e ⁻¹' (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source
  have hU (y : N) : IsOpen (((↑) : K.space → E) ⁻¹' U y) :=
    (e.isOpen_inter_preimage (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).open_source).preimage
      continuous_subtype_val
  have hcover : K.space ⊆ ⋃ y, U y := by
    intro z hz
    exact mem_iUnion.mpr ⟨e z, hK hz, mem_extChartAt_source (I := 𝓡 2) (e z)⟩
  obtain ⟨R, hR, hfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K U hU hcover
  refine ⟨R, hR, hfinite, fun s hs => ?_⟩
  obtain ⟨y, hy⟩ := hstars s hs
  refine ⟨y, fun z hz => (hy hz).1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hy hz).2

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

theorem isHPolytope_planeRect (a b c d : ℝ) : IsHPolytope (planeRect a b c d) := by
  let L : Plane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have heq : L.symm.toLinearEquiv.toAffineEquiv '' (Icc a b ×ˢ Icc c d) =
      planeRect a b c d := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h0 : (L.symm w) 0 = w.1 := congrArg Prod.fst (L.apply_symm_apply w)
      have h1 : (L.symm w) 1 = w.2 := congrArg Prod.snd (L.apply_symm_apply w)
      change a ≤ (L.symm w) 0 ∧ (L.symm w) 0 ≤ b ∧
        c ≤ (L.symm w) 1 ∧ (L.symm w) 1 ≤ d
      rw [h0, h1]
      exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
    · intro hv
      exact ⟨L v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩, L.symm_apply_apply v⟩
  rw [← heq]
  exact (isHPolytope_Icc.prod isHPolytope_Icc).image_affineEquiv _

theorem exists_simplicialComplex_planeRect (a b c d : ℝ) :
    ∃ K : Geometry.SimplicialComplex ℝ Plane,
      K.faces.Finite ∧ K.space = planeRect a b c d :=
  (isHPolytope_planeRect a b c d).isPolyhedron.exists_simplicialComplex

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PlanarJordan

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_finite_chart_triangulation_sphere
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S, g p = h p ∧
      ∃ a : PartialDiffeomorph (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Plane ∞,
        a.source = {p}ᶜ ∧ a.target = univ ∧ ∃ R > 0,
          IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g
            (a.symm '' planeOpenRect (-R) R (-R) R)ᶜ ∧
          ∃ K : Geometry.SimplicialComplex ℝ Plane,
            K.faces.Finite ∧ K.space = planeRect (-R) R (-R) R ∧
            ∀ s ∈ K.faces, ∃ y : S,
              g '' (a.symm '' (⋃ v ∈ s, closedStar K v)) ⊆
                (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source := by
  obtain ⟨g, hgp, a, has, hat, R, hR, hlocal⟩ :=
    h.exists_smooth_outside_rectangle_sphere p
  obtain ⟨K, hfinite, hspace⟩ := exists_simplicialComplex_planeRect (-R) R (-R) R
  let _ : Finite K.faces := hfinite.to_subtype
  let e := a.symm.toOpenPartialHomeomorph.trans g.toOpenPartialHomeomorph
  have hKe : K.space ⊆ e.source := by
    intro v _
    exact ⟨by change v ∈ a.target; rw [hat]; trivial, trivial⟩
  obtain ⟨L, hL, hLfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_chart_preimages K e hKe
  refine ⟨g, hgp, a, has, hat, R, hR, hlocal, L, hLfinite, hL.space_eq.trans hspace, ?_⟩
  intro s hs
  obtain ⟨y, -, hy⟩ := hstars s hs
  refine ⟨y, ?_⟩
  rintro z ⟨x, ⟨v, hv, rfl⟩, rfl⟩
  exact hy ⟨v, hv, rfl⟩

end Homeomorph
