/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Topology.PiecewiseLinear.Combinatorial
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.PLApproximationTopology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homotopy.ConvexPlaneExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology
public import Mathlib.Data.Nat.Find
public import DifferentialGeometry.Topology.Connected.SeparatingComponent
public import DifferentialGeometry.Topology.Connected.SeparatorLocation
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TwoSidedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceSeparationTopology

public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPiecewiseAffineOn_mapsTo_eqOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P Q : Set E} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hQP : Q ⊆ P)
    {U : Set F} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f P)
    (hfQ : IsPiecewiseAffineOn f Q) (hmap : MapsTo f P U) :
    ∃ g : E → F, IsPiecewiseAffineOn g P ∧ EqOn g f Q ∧ MapsTo g P U := by
  obtain ⟨ε, hε, hεU⟩ :=
    (hP.isCompact.image_of_continuousOn hf).exists_thickening_subset_open hU hmap.image_subset
  obtain ⟨g, hg, heq, hdist⟩ :=
    exists_isPiecewiseAffineOn_dist_lt_eqOn hP hQ hQP hP.isCompact hf hfQ hε
  refine ⟨g, hg, heq, fun x hx => hεU ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, hdist x hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_continuous_convex_disk_extension
    {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsCompact P) (hc : Convex ℝ P)
    (hi : (interior P).Nonempty) (f : C(frontier P, Q)) :
    ∃ F : C(P, Q), ∀ z : frontier P, F ⟨z.val, hP.isClosed.frontier_subset z.property⟩ = f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      Complex.equivRealProdCLM.symm
  have hfront : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  have hbd : ∀ z ∈ frontier (e '' P), e.symm z ∈ frontier P := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hfront.symm.subset hz
    simpa only [e.symm_apply_apply] using hw
  let f' : C(frontier (e '' P), Q) :=
    ⟨fun z => f ⟨e.symm z, hbd z z.property⟩,
      f.continuous.comp ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨F, hF⟩ := exists_convex_plane_boundary_extension
    (hc.linear_image e.toLinearMap) (hP.image e.continuous).isClosed
    (hP.image e.continuous).isBounded
    (e.toHomeomorph.image_interior P ▸ hi.image e) f'
  let G : C(P, Q) := ⟨fun z => F ⟨e z, mem_image_of_mem e z.property⟩,
    F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine ⟨G, fun z => ?_⟩
  have hz : e z ∈ frontier (e '' P) := hfront.subset (mem_image_of_mem e z.property)
  exact (hF ⟨e z, hz⟩).trans (congrArg f (Subtype.ext (e.symm_apply_apply z)))

private theorem exists_piecewise_affine_convex_disk_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (hc : Convex ℝ P)
    {U : Set E} (hU : IsOpen U) [SimplyConnectedSpace U]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsPiecewiseAffineOn f (frontier P))
    (hmap : MapsTo f (frontier P) U) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPiecewiseAffineOn g P ∧ EqOn g f (frontier P) ∧ MapsTo g P U := by
  classical
  have hbd : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  let b : C(frontier P, U) :=
    ⟨fun z => ⟨f z, hmap z.property⟩, hf.continuousOn.domRestrict.subtype_mk _⟩
  obtain ⟨F, hF⟩ := exists_continuous_convex_disk_extension
    hP.isPolyhedron.isCompact hc hP.interior_nonempty b
  let v : EuclideanSpace ℝ (Fin 2) → E :=
    fun z => if hz : z ∈ P then (F ⟨z, hz⟩ : E) else 0
  have hv (z : P) : v z = (F z : E) := by simp only [v, dite_eq_left z.property]
  have hvcont : ContinuousOn v P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr (fun z => (hv z).symm)
  have hvbd : EqOn v f (frontier P) := fun z hz =>
    (hv ⟨z, hbd hz⟩).trans (congrArg (fun w : U => (w : E)) (hF ⟨z, hz⟩))
  obtain ⟨g, hg, hgv, hgmap⟩ := exists_isPiecewiseAffineOn_mapsTo_eqOn
    hP.isPolyhedron hP.isPLSphere_frontier.isPolyhedron hbd hU hvcont (hf.congr hvbd)
    (fun z hz => by rw [hv ⟨z, hz⟩]; exact (F ⟨z, hz⟩).property)
  exact ⟨g, hg, hgv.trans hvbd, hgmap⟩

theorem IsPLBall.exists_isPiecewiseAffineOn_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {U : Set E} (hU : IsOpen U) [SimplyConnectedSpace U]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsPiecewiseAffineOn f (frontier P))
    (hmap : MapsTo f (frontier P) U) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPiecewiseAffineOn g P ∧ EqOn g f (frontier P) ∧ MapsTo g P U := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have he : IsPLHomeomorphOn e C (e '' C) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isPLBall_unit_square.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        isPLBall_unit_square.isPolyhedron (subset_univ _)) e.injective.injOn.bijOn_image
  have hQ : IsPLBall 2 (e '' C) := isPLBall_unit_square.of_isPLHomeomorphOn he
  have hQc : Convex ℝ (e '' C) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_image e.toLinearMap
  obtain ⟨r, hr⟩ := hP
  obtain ⟨s, hs⟩ := hQ
  let φ := r ∘ Function.invFunOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hφ : IsPLHomeomorphOn φ (e '' C) P := hs.symm.trans hr
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hQ : IsPLBall 2 (e '' C) := ⟨s, hs⟩
  have hbdQ := hQ.isPolyhedron.isClosed.frontier_subset
  have hbdP := hP.isPolyhedron.isClosed.frontier_subset
  have hfront := hφ.image_frontier rfl hQ.isPolyhedron.isClosed hP.isPolyhedron.isClosed
  have hfrontmap : MapsTo φ (frontier (e '' C)) (frontier P) :=
    fun z hz => hfront.subset (mem_image_of_mem φ hz)
  have hfφ : IsPiecewiseAffineOn (f ∘ φ) (frontier (e '' C)) := by
    have h := hf.comp (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron
      hQ.isPLSphere_frontier.isPolyhedron hbdQ)
    have hsub : frontier (e '' C) ⊆ φ ⁻¹' frontier P := hfrontmap
    rwa [inter_eq_self_of_subset_left hsub] at h
  obtain ⟨g, hg, hgeq, hgmap⟩ := exists_piecewise_affine_convex_disk_extension hQ hQc hU
    hfφ (hmap.comp hfrontmap)
  let ψ := Function.invFunOn φ (e '' C)
  have hψ : MapsTo ψ P (e '' C) := hφ.symm.bijOn.mapsTo
  have hψfront : MapsTo ψ (frontier P) (frontier (e '' C)) := by
    intro z hz
    exact (hφ.symm.image_frontier rfl hP.isPolyhedron.isClosed hQ.isPolyhedron.isClosed).subset
      (mem_image_of_mem ψ hz)
  refine ⟨g ∘ ψ, ?_, ?_, hgmap.comp hψ⟩
  · have h := hg.comp hφ.symm.isPiecewiseAffineOn
    change IsPiecewiseAffineOn (g ∘ ψ) (P ∩ ψ ⁻¹' (e '' C)) at h
    have hsub : P ⊆ ψ ⁻¹' (e '' C) := hψ
    rwa [inter_eq_self_of_subset_left hsub] at h
  · intro z hz
    change g (ψ z) = f z
    rw [hgeq (hψfront hz)]
    exact congrArg f (hφ.bijOn.invOn_invFunOn.2 (hbdP hz))

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_isPiecewiseAffineOn_filling_freeLoop_homotopic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U) [SimplyConnectedSpace U]
    (γ : freeLoop L.space) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPiecewiseAffineOn g P ∧ MapsTo g P U ∧
      ∃ (b : C(frontier P, L.space)) (e : loopCircle ≃ₜ frontier P),
        (∀ z : frontier P, g z = (b z : E)) ∧
        γ.Homotopic (b.comp (e : C(loopCircle, frontier P))) := by
  obtain ⟨J, hJfin, hJspace⟩ := hP.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  let _ : Finite J.faces := hJfin.to_subtype
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hP.isPLSphere_frontier
  let eJ : loopCircle ≃ₜ J.space := e.trans (Homeomorph.setCongr hJspace.symm)
  obtain ⟨f, hf, hfmap, hhom⟩ :=
    exists_isPiecewiseAffineOn_freeLoop_homotopic J L eJ γ zero_lt_one
  have hfbd : IsPiecewiseAffineOn f (frontier P) := hJspace ▸ hf
  have hfbdmap : MapsTo f (frontier P) L.space := hJspace ▸ hfmap
  let b : C(frontier P, L.space) :=
    ⟨fun z => ⟨f z, hfbdmap z.property⟩, hfbd.continuousOn.domRestrict.subtype_mk _⟩
  obtain ⟨g, hg, hgf, hgmap⟩ := hP.exists_isPiecewiseAffineOn_extension hU hfbd
    (fun z hz => hLU (hfbdmap hz))
  refine ⟨g, hg, hgmap, b, e, fun z => hgf z.property, ?_⟩
  exact hhom

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_neighborhood_fundamentalGroup_map_eq_one {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (x : S) (g : FundamentalGroup S x)
    (hg : FundamentalGroup.map (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ :
      C(S, U)) x g = 1) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 := by
  obtain ⟨g⟩ := g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  replace hg := congrArg CategoryTheory.End.asHom hg
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSU)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSU x)) at hg
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hg
  let C : Set E := S ∪ range (fun t : unitInterval × unitInterval => (H t : E))
  have hC : IsCompact C := hS.union
    (isCompact_range (continuous_subtype_val.comp H.continuous))
  have hCU : C ⊆ U := by
    rintro y (hy | ⟨t, rfl⟩)
    · exact hSU hy
    · exact (H t).property
  obtain ⟨N, hNfin, hN, hCN, hNU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  refine ⟨N, hNfin, hN, (subset_union_left : S ⊆ C).trans hCN, hNU, ?_⟩
  intro hSN
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSN)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSN x))
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun t => ⟨(H t : E), interior_subset (hCN (Or.inr ⟨t, rfl⟩))⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.apply_zero t))
    map_one_left := fun t => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.apply_one t))
    prop' := fun t y hy => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.eq_fst t hy))
  }⟩

theorem exists_connected_neighborhood_fundamentalGroup_map_eq_one {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hconn : IsConnected S) (hU : IsOpen U) (hSU : S ⊆ U)
    (x : S) (g : FundamentalGroup S x)
    (hg : FundamentalGroup.map (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ :
      C(S, U)) x g = 1) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧ IsConnected N.space ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 := by
  obtain ⟨g⟩ := g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  replace hg := congrArg CategoryTheory.End.asHom hg
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSU)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSU x)) at hg
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hg
  let f : unitInterval × unitInterval → E := fun t => (H t : E)
  have hf : Continuous f := continuous_subtype_val.comp H.continuous
  let C := S ∪ range f
  have hC : IsCompact C := hS.union (isCompact_range hf)
  have hCc : IsConnected C := hconn.union (by
    refine ⟨(p 0).val, (p 0).property, (0, 0), ?_⟩
    exact congrArg (fun z : U => z.val) (H.apply_zero 0)) (isConnected_range hf)
  have hCU : C ⊆ U := by
    rintro y (hy | ⟨t, rfl⟩)
    · exact hSU hy
    · exact (H t).property
  obtain ⟨M, hMfin, hM, hCM, _⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  let _ : Finite M.faces := hMfin.to_subtype
  obtain ⟨N, hNfin, hN, hNc, _, hNU, hCN⟩ :=
    hM.exists_connected_neighborhood hC hCc (hCM.trans interior_subset)
      (mem_nhdsSetWithin.mpr ⟨U, hU, hCU, inter_subset_left⟩)
  have hCNint : C ⊆ interior N.space := by
    intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    have h := hCN y hy
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hCM hy))] at h
  refine ⟨N, hNfin, hN, hNc, subset_union_left.trans hCNint, hNU, ?_⟩
  intro hSN
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSN)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSN x))
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun t => ⟨f t, interior_subset (hCNint (Or.inr ⟨t, rfl⟩))⟩
    continuous_toFun := hf.subtype_mk _
    map_zero_left := fun t => Subtype.ext
      (congrArg (fun z : U => z.val) (H.apply_zero t))
    map_one_left := fun t => Subtype.ext
      (congrArg (fun z : U => z.val) (H.apply_one t))
    prop' := fun t y hy => Subtype.ext
      (congrArg (fun z : U => z.val) (H.eq_fst t hy)) }⟩

theorem exists_neighborhood_fundamentalGroup_map_eq_one_of_simplyConnectedSpace {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) [SimplyConnectedSpace U]
    (x : S) (g : FundamentalGroup S x) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 :=
  exists_neighborhood_fundamentalGroup_map_eq_one hdim hS hU hSU x g
    (Subsingleton.elim _ _)

theorem exists_neighborhood_isPiecewiseAffineOn_filling {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U) [SimplyConnectedSpace U]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (γ : freeLoop L.space) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      L.space ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 2) → E,
        IsPiecewiseAffineOn f P ∧ MapsTo f P (interior N.space) ∧
        ∃ (b : C(frontier P, L.space)) (e : loopCircle ≃ₜ frontier P),
          (∀ z : frontier P, f z = (b z : E)) ∧
          γ.Homotopic (b.comp (e : C(loopCircle, frontier P))) := by
  obtain ⟨f, hf, hfU, b, e, htrace, hhom⟩ :=
    hP.exists_isPiecewiseAffineOn_filling_freeLoop_homotopic L hU hLU γ
  have hC : IsCompact (L.space ∪ f '' P) :=
    (isPolyhedron_space L).isCompact.union (hP.isPolyhedron.isCompact.image_of_continuousOn
      hf.continuousOn)
  have hCU : L.space ∪ f '' P ⊆ U := union_subset hLU hfU.image_subset
  obtain ⟨N, hNfin, hN, hCN, hNU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  exact ⟨N, hNfin, hN, subset_union_left.trans hCN, hNU, f, hf,
    fun z hz => hCN (Or.inr (mem_image_of_mem f hz)), b, e, htrace, hhom⟩

end DifferentialGeometry.Topology.PiecewiseLinear
