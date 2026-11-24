/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularPasting
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSingularLocalTopology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularNormalForm

@[expose] public section

open Set Topology Metric
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_small_isPL_homeomorph_generalPosition_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {U : Set X} (hU : IsOpen U) (hKU : K.space ⊆ e '' (e.source ∩ U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X ≃ₜ X) (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPL 3 3 h ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
        MapsTo h e.source e.source ∧
        IsPLHomeomorphOn (e ∘ h ∘ e.symm) K.space ((e ∘ h ∘ e.symm) '' K.space) ∧
        G.faces.Finite ∧ G.space = (e ∘ h ∘ e.symm) '' K.space ∩ L.space ∧
        IsCombinatorialManifoldWithBoundary 1 G ∧
          ∀ z ∈ G.space, HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z := by
  let V := e '' (e.source ∩ U)
  have hV : IsOpen V := e.isOpen_image_source_inter hU
  have hVt : V ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  have hcompact : IsCompact K.space := (isPolyhedron_space K).isCompact
  obtain ⟨r, hr, hrV⟩ := hcompact.exists_cthickening_subset_open hV hKU
  let C := cthickening r K.space
  let O := thickening r K.space
  have hC : IsCompact C := isCompact_of_isClosed_isBounded isClosed_cthickening
    hcompact.isBounded.cthickening
  have hCt : C ⊆ e.target := hrV.trans hVt
  have hOC : O ⊆ C := thickening_subset_cthickening r K.space
  obtain ⟨δ, hδ, hδbound⟩ := e.exists_uniform_conjugateMap_radius hC hCt hε
  obtain ⟨k, G, hk, hkclose, hkfix, hGfinite, hGspace, hGman, hGcross⟩ :=
    exists_small_homeomorph_generalPosition K L hK hL (by simp)
      (U := O) isOpen_thickening (self_subset_thickening hr K.space) hδ
  let k₀ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := k
      invFun := Function.invFunOn k univ
      left_inv := fun z => hk.bijOn.invOn_invFunOn.1 (mem_univ z)
      right_inv := fun z => hk.bijOn.invOn_invFunOn.2 (mem_univ z)
      continuous_toFun := continuousOn_univ.mp hk.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hk.isPiecewiseAffineOn_invFunOn.continuousOn }
  have hkC : EqOn k₀ id Cᶜ := fun z hz => hkfix (fun hzO => hz (hOC hzO))
  obtain ⟨hkmap, hclose⟩ := hδbound k₀ (fun z _ => hkclose z) hkC
  let h := e.conjugateHomeomorph k₀ hC hCt hkC
  have hmap : MapsTo h e.source e.source := by
    intro x hx
    rw [show h x = e.conjugateMap k₀ x from rfl, e.conjugateMap_of_mem k₀ hx]
    exact e.map_target (hkmap (e.map_source hx))
  have hcoord : EqOn (e ∘ h ∘ e.symm) k K.space := by
    intro z hz
    have hzt := hVt (hKU hz)
    change e (e.conjugateMap k₀ (e.symm z)) = k z
    rw [e.conjugateMap_of_mem k₀ (e.map_target hzt), e.right_inv hzt, e.right_inv (hkmap hzt)]
    rfl
  have himage : (e ∘ h ∘ e.symm) '' K.space = k '' K.space := hcoord.image_eq
  refine ⟨h, G, isPL_conjugateHomeomorph e he k₀ hk.isPiecewiseAffineOn hC hCt hkC,
    hclose, ?_, hmap, ?_, hGfinite, hGspace.trans ?_, hGman, ?_⟩
  · intro x hx
    apply e.conjugateMap_eqOn_compl hkC
    rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hrV hz
    have heq : e.symm z = w := by rw [← hwz, e.left_inv hw.1]
    exact hx (heq.symm ▸ hw.2)
  · rw [himage]
    exact (hk.restrict (isPolyhedron_space K) (subset_univ _)).congr hcoord
  · rw [himage]
  · intro z hz
    rw [himage]
    exact hGcross z (hGspace ▸ hz)

open Classical in
theorem exists_isOpen_forall_exists_small_isPLOn_crossing_in_chart
    {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (f : EuclideanSpace ℝ (Fin d) → X)
    (hf : IsPLOn d 3 f K.space) (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ z, (K.space ∩ f ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    {y : X} (hy : y ∈ doublePointSet f K.space) (hye : y ∈ e.source)
    {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (g : EuclideanSpace ℝ (Fin d) → X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        IsPLOn d 3 g K.space ∧ (∀ x, dist (g x) (f x) < ε) ∧
          IsLocallyInjective (K.space.domRestrict g) ∧ (∀ z, (K.space ∩ g ⁻¹' {z}).encard ≤ 2) ∧
          (∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) ∧
          G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
          (∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space) ∧
            ∀ z ∈ W ∩ doublePointSet g K.space,
              HasPLDoubleCrossingAt (e ∘ g) (K.space ∩ g ⁻¹' e.source) (e z) := by
  have hfc : ContinuousOn f K.space := fun x hx => (hf x hx).continuousWithinAt
  obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ := hy
  obtain ⟨P, Q, B₀, U, hPQ, hP, hQ, _, hB₀Q, hPB₀, hinjP, _, hU, hyU, hUV, hseam, hinjQ,
    _, houter, _, _, _, _, hPa, hB₀b⟩ := exists_isPLBall_patches_at_fiber_pair K hK f hfc hloc hcard
      ha hb hab hfa hfb (A₀ := univ) (B₀ := univ) Filter.univ_mem Filter.univ_mem
      (Filter.inter_mem hV (e.open_source.mem_nhds hye))
  obtain ⟨A, Q₁, B, U₁, _, hA, _, hB, _, hAB, hinjA, hinjB, hU₁, hyU₁, hU₁U, _, _,
    hinner, hmapsU, hAP, hBB₀, _, _, _, _⟩ := exists_isPLBall_patches_at_fiber_pair K hK f hfc
      hloc hcard ha hb hab hfa hfb hPa hB₀b (hU.mem_nhds hyU)
  have hPK : P ⊆ K.space := hPQ ▸ subset_union_left
  have hQK : Q ⊆ K.space := hPQ ▸ subset_union_right
  have hAK : A ⊆ K.space := hAP.trans hPK
  have hBQ : B ⊆ Q := hBB₀.trans hB₀Q
  have hBK : B ⊆ K.space := hBQ.trans hQK
  have hPe : MapsTo f P e.source := fun x hx => (houter (Or.inl hx)).2
  have hAe : MapsTo f A e.source := fun x hx => hPe (hAP hx)
  have hBe : MapsTo f B e.source := fun x hx => (houter (Or.inr (hBB₀ hx))).2
  obtain ⟨M, hMfinite, _, hfA, _⟩ :=
    (hf.mono_of_isPolyhedron hA.isPolyhedron hAK).exists_isPLHomeomorphOn_chart_image
      hA.isPolyhedron hinjA e he hAe
  obtain ⟨N, hNfinite, _, hfB, _⟩ :=
    (hf.mono_of_isPolyhedron hB.isPolyhedron hBK).exists_isPLHomeomorphOn_chart_image
      hB.isPolyhedron hinjB e he hBe
  have : Finite M.faces := hMfinite.to_subtype
  have : Finite N.faces := hNfinite.to_subtype
  have hMman : IsCombinatorialManifoldWithBoundary 2 M :=
    (hA.of_isPLHomeomorphOn hfA).isCombinatorialManifoldWithBoundary
  have hNman : IsCombinatorialManifoldWithBoundary 2 N :=
    (hB.of_isPLHomeomorphOn hfB).isCombinatorialManifoldWithBoundary
  have hMU : M.space ⊆ e '' (e.source ∩ U) := by
    rw [← hfA.image_eq]
    rintro z ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨hAe hx, hmapsU (Or.inl hx)⟩, rfl⟩
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU₁.mem_nhds hyU₁)
  let W := Metric.ball y (η / 2)
  have hW : IsOpen W := isOpen_ball
  have hyW : y ∈ W := mem_ball_self (half_pos hη)
  have hclWU₁ : closure W ⊆ U₁ := by
    intro z hz
    exact hηU ((mem_closedBall.mp (closure_ball_subset_closedBall hz)).trans_lt (half_lt_self hη))
  have hWU₁ : W ⊆ U₁ := subset_closure.trans hclWU₁
  have hWe : W ⊆ e.source := fun z hz =>
    (hUV (subset_closure (hU₁U (subset_closure (hWU₁ hz))))).2
  refine ⟨W, hW, hyW, ?_, hWe, fun ε hε => ?_⟩
  · exact fun z hz => (hUV (subset_closure (hU₁U (subset_closure (hclWU₁ hz))))).1
  obtain ⟨h, G, hh, hclose, hfix, hmap, hcoord, hGfinite, hGspace, hGman, hcross⟩ :=
    exists_small_isPL_homeomorph_generalPosition_in_chart e he M N hMman hNman hU hMU
      (lt_min hε (half_pos hη))
  have hfPQ : IsPLOn d 3 f (P ∪ Q) := by rwa [hPQ]
  have hlocPQ : IsLocallyInjective ((P ∪ Q).domRestrict f) := by rwa [hPQ]
  have hcardPQ : ∀ z, ((P ∪ Q) ∩ f ⁻¹' {z}).encard ≤ 2 := by rwa [hPQ]
  obtain ⟨g, hg, hgloc, hgcard, hgP, hgQ, hgOffP, hgfiber⟩ :=
    exists_isPLOn_postcomp_on_polyhedron_of_locallyInjective hfPQ hP.isPolyhedron hQ
      hlocPQ hcardPQ hinjP hh h.injective hfix hseam hinjQ
  rw [hPQ] at hg hgloc hgcard
  have hgAe : MapsTo g A e.source := by
    intro x hx
    rw [hgP (hAP hx)]
    exact hmap (hAe hx)
  have hgBe : MapsTo g B e.source := by
    intro x hx
    rw [hgQ (hBQ hx)]
    exact hBe hx
  have hgA : IsPLHomeomorphOn (e ∘ g) A ((e ∘ h ∘ e.symm) '' M.space) := by
    apply (hfA.trans hcoord).congr
    intro x hx
    change e (g x) = e (h (e.symm (e (f x))))
    rw [hgP (hAP hx), e.left_inv (hAe hx)]
    rfl
  have hgB : IsPLHomeomorphOn (e ∘ g) B N.space := by
    apply hfB.congr
    intro x hx
    exact congrArg e (hgQ (hBQ hx))
  have hpre : ∀ z ∈ W, h.symm z ∈ U₁ := by
    intro z hz
    apply hηU
    have hsmall : dist (h.symm z) z < η / 2 := by
      simpa only [h.apply_symm_apply, dist_comm] using
        (hclose (h.symm z)).trans_le (min_le_right _ _)
    have hdist := (dist_triangle (h.symm z) z y).trans_lt (add_lt_add hsmall hz)
    rwa [add_halves] at hdist
  have hcover : ∀ z ∈ W, K.space ∩ g ⁻¹' {z} ⊆ A ∪ B := by
    intro z hz x hx
    by_cases hxP : x ∈ P
    · have hfx : f x = h.symm z := by
        apply h.injective
        rw [h.apply_symm_apply]
        exact (hgP hxP).symm.trans hx.2
      have hxAB := hinner (h.symm z) (subset_closure (hpre z hz)) ⟨hx.1, hfx⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl hxA
      · exact False.elim (Set.disjoint_left.mp hPB₀ hxP (hBB₀ hxB))
    · have hfx : f x = z := (hgOffP hxP).symm.trans hx.2
      exact Or.inr ((hinner z (subset_closure (hWU₁ hz)) ⟨hx.1, hfx⟩).resolve_left
        (fun hxA => hxP (hAP hxA)))
  let S := K.space ∩ g ⁻¹' e.source
  have hAS : A ⊆ S := fun x hx => ⟨hAK hx, hgAe hx⟩
  have hBS : B ⊆ S := fun x hx => ⟨hBK hx, hgBe hx⟩
  have hdouble (z : X) (hz : z ∈ e.source) :
      e z ∈ doublePointSet (e ∘ g) S ↔ z ∈ doublePointSet g K.space := by
    constructor
    · rintro ⟨a, ha, b, hb, hab, hga, hgb⟩
      exact ⟨a, ha.1, b, hb.1, hab, e.injOn ha.2 hz hga, e.injOn hb.2 hz hgb⟩
    · rintro ⟨a, ha, b, hb, hab, hga, hgb⟩
      exact ⟨a, ⟨ha, show g a ∈ e.source from hga.symm ▸ hz⟩,
        b, ⟨hb, show g b ∈ e.source from hgb.symm ▸ hz⟩, hab,
        congrArg e hga, congrArg e hgb⟩
  have hcovercoord (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ e.target) (hzW : e.symm z ∈ W) :
      S ∩ (e ∘ g) ⁻¹' {z} ⊆ A ∪ B := by
    rintro x ⟨hx, hxe⟩
    apply hcover (e.symm z) hzW
    exact ⟨hx.1, e.injOn hx.2 (e.map_target hz) (hxe.trans (e.right_inv hz).symm)⟩
  have hGdouble : ∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space := by
    intro z hz
    rw [← hdouble z (hWe hz), hGspace, ← hgA.image_eq, ← hgB.image_eq]
    apply mem_doublePointSet_iff_mem_image_inter_of_injOn (e ∘ g) hAS hBS hAB
      hgA.bijOn.injOn hgB.bijOn.injOn
    exact hcovercoord (e z) (e.map_source (hWe hz)) (by rwa [e.left_inv (hWe hz)])
  refine ⟨g, G, hg, ?_, hgloc, hgcard, ?_, hGfinite, hGman, hGdouble, ?_⟩
  · intro x
    by_cases hxP : x ∈ P
    · rw [hgP hxP]
      exact (hclose (f x)).trans_le (min_le_left _ _)
    · rw [hgOffP hxP, dist_self]
      exact hε
  · intro z hz
    exact hgfiber z (fun hzU => hz (hUV (subset_closure hzU)).1)
  · intro z hz
    have hgcont : ContinuousOn (e ∘ g) S := e.continuousOn.comp
      (fun x hx => (hg x hx.1).continuousWithinAt.mono inter_subset_left) (fun _ hx => hx.2)
    have hcrossz := hcross (e z) ((hGdouble z hz.1).mp hz.2)
    rw [← hgA.image_eq, ← hgB.image_eq] at hcrossz
    apply hasPLDoubleCrossingAt_of_crossing_and_eventually_fiber_subset hgcont hAS hBS
      hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hAB
      (by rwa [hgA.image_eq]) (by rwa [hgB.image_eq]) ((hdouble z (hWe hz.1)).mpr hz.2) hcrossz
    have hsym : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source (hWe hz.1))
    have hWneigh : W ∈ 𝓝 (e.symm (e z)) := by
      rw [e.left_inv (hWe hz.1)]
      exact hW.mem_nhds hz.1
    filter_upwards [hsym.preimage_mem_nhds hWneigh,
      e.open_target.mem_nhds (e.map_source (hWe hz.1))] with w hw hwt
    exact hcovercoord w hwt hw

theorem exists_small_isPLOn_doublePointSet_crossing_neighborhood_in_chart
    {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (f : EuclideanSpace ℝ (Fin d) → X)
    (hf : IsPLOn d 3 f K.space) (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ z, (K.space ∩ f ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    {y : X} (hy : y ∈ doublePointSet f K.space) (hye : y ∈ e.source)
    {V : Set X} (hV : V ∈ 𝓝 y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : EuclideanSpace ℝ (Fin d) → X) (W : Set X)
      (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLOn d 3 g K.space ∧ (∀ x, dist (g x) (f x) < ε) ∧
        IsLocallyInjective (K.space.domRestrict g) ∧ (∀ z, (K.space ∩ g ⁻¹' {z}).encard ≤ 2) ∧
        (∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) ∧ IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧ W ⊆ e.source ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space) ∧
          ∀ z ∈ W ∩ doublePointSet g K.space,
            HasPLDoubleCrossingAt (e ∘ g) (K.space ∩ g ⁻¹' e.source) (e z) := by
  obtain ⟨W, hW, hyW, hWV, hWe, hsmall⟩ :=
    exists_isOpen_forall_exists_small_isPLOn_crossing_in_chart K hK f hf hloc hcard e he hy hye hV
  obtain ⟨g, G, hg, hclose, hgloc, hgcard, hfiber, hGfinite, hGman, hGspace, hcross⟩ := hsmall ε hε
  exact ⟨g, W, G, hg, hclose, hgloc, hgcard, hfiber, hW, hyW, hWV, hWe,
    hGfinite, hGman, hGspace, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem SingularTwoCell.exists_small_interior_doubleCrossing_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (D : SingularTwoCell X) {C : Set X}
    (hmap : MapsTo D D.domain C)
    (hproper : D.domain ∩ D ⁻¹' frontier C = frontier D.domain)
    (hloc : IsLocallyInjective (D.domain.domRestrict D))
    (hcard : ∀ z, (D.domain ∩ D ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    {y : X} (hy : y ∈ doublePointSet D D.domain) (hye : y ∈ e.source)
    (hyC : y ∈ interior C) {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∩ interior C ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (A : SingularTwoCell X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        A.domain = D.domain ∧ (∀ x, dist (A x) (D x) < ε) ∧
        EqOn A D (frontier D.domain) ∧
        EqOn A D (D ⁻¹' (V ∩ interior C)ᶜ) ∧ MapsTo A A.domain C ∧
        A.domain ∩ A ⁻¹' frontier C = frontier A.domain ∧
        A '' A.domain ∩ frontier C = range A.boundary ∧
        range A.boundary = range D.boundary ∧
        (∀ z ∉ V ∩ interior C, A ⁻¹' {z} = D ⁻¹' {z}) ∧
        IsLocallyInjective (A.domain.domRestrict A) ∧
        (∀ z, (A.domain ∩ A ⁻¹' {z}).encard ≤ 2) ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet A A.domain ↔ e z ∈ G.space) ∧
        ∀ z ∈ W ∩ doublePointSet A A.domain,
          HasPLDoubleCrossingAt (e ∘ A) (A.domain ∩ A ⁻¹' e.source) (e z) := by
  obtain ⟨K, hKfin, hKP⟩ := D.isPLBall_domain.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 2 K :=
    (hKP.symm ▸ D.isPLBall_domain).isCombinatorialManifoldWithBoundary
  obtain ⟨W, hW, hyW, hWV, hWe, hsmall⟩ :=
    exists_isOpen_forall_exists_small_isPLOn_crossing_in_chart K hK D (hKP.symm ▸ D.isPLOn)
      (hKP.symm ▸ hloc) (hKP.symm ▸ hcard) e he (hKP.symm ▸ hy) hye
      (Filter.inter_mem hV (isOpen_interior.mem_nhds hyC))
  refine ⟨W, hW, hyW, hWV, hWe, fun ε hε => ?_⟩
  obtain ⟨g, G, hg, hclose, hgloc, hgcard, hfiber, hGfin, hGman, hGspace, hcross⟩ := hsmall ε hε
  rw [hKP] at hg hgloc hgcard hGspace hcross
  let A : SingularTwoCell X :=
    { domain := D.domain
      isPLBall_domain := D.isPLBall_domain
      toFun := g
      isPLOn := hg }
  have hfix : EqOn A D (D ⁻¹' (V ∩ interior C)ᶜ) := fun x hx =>
    show x ∈ A ⁻¹' {D x} from (hfiber (D x) hx).symm ▸ rfl
  have hfrontnot (z : X) (hz : z ∈ frontier C) : z ∉ V ∩ interior C :=
    fun hin => hz.2 hin.2
  have hboundary : EqOn A D (frontier D.domain) := fun x hx =>
    hfix (hfrontnot (D x) (hproper.superset hx).2)
  have hmapA : MapsTo A A.domain C := by
    intro x hx
    by_contra hnot
    change g x ∉ C at hnot
    have hv : g x ∉ V ∩ interior C := fun hi => hnot (interior_subset hi.2)
    have heq : D x = g x := (hfiber (g x) hv).subset rfl
    exact hnot (heq ▸ hmap hx)
  have hpreA : A.domain ∩ A ⁻¹' frontier C = frontier A.domain := by
    apply Subset.antisymm
    · rintro x ⟨hx, hfront⟩
      apply hproper.subset
      refine ⟨hx, ?_⟩
      have heq : D x = g x := (hfiber (g x) (hfrontnot _ hfront)).subset rfl
      change D x ∈ frontier C
      rw [heq]
      exact hfront
    · intro x hx
      refine ⟨(hproper.superset hx).1, ?_⟩
      change A x ∈ frontier C
      rw [hboundary hx]
      exact (hproper.superset hx).2
  have hinter : A '' A.domain ∩ frontier C = range A.boundary := by
    rw [← image_inter_preimage, hpreA]
    exact Set.ext fun z => ⟨fun ⟨x, hx, hxz⟩ => ⟨⟨x, hx⟩, hxz⟩,
      fun ⟨x, hxz⟩ => ⟨x, x.2, hxz⟩⟩
  have hboundaryRange : range A.boundary = range D.boundary :=
    congrArg range (funext fun x : frontier D.domain => hboundary x.2)
  exact ⟨A, G, rfl, hclose, hboundary, hfix, hmapA, hpreA, hinter, hboundaryRange,
    hfiber, hgloc, hgcard, hGfin, hGman, hGspace, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_small_simplicialMap_transverse_on_subcomplex_mapsTo
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces)
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1)
    (φ₀ : E → F)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ₀ v) ∧
      ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {U : Set F} (hU : IsOpen U) (hmap : MapsTo (simplicialMap K φ₀) K.space U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ B.faces ⊆ K'.faces ∧
        IsPiecewiseAffineOn (simplicialMap K' φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap K' φ x) (simplicialMap K φ₀ x) < ε) ∧
        EqOn (simplicialMap K' φ) (simplicialMap K φ₀) B.space ∧
        MapsTo (simplicialMap K' φ) K.space U ∧
        ∀ s ∈ K'.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
          InjOn (simplicialMap K' φ) (convexHull ℝ (s : Set E)) ∧
          ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
  obtain ⟨δ, hδ, hδU⟩ :=
    ((isPolyhedron_space K).isCompact.image_of_continuousOn
      (isPiecewiseAffineOn_simplicialMap K φ₀).continuousOn).exists_cthickening_subset_open
        hU hmap.image_subset
  obtain ⟨K', φ, hK', hfinite, hB', hpl, hclose, hfix, hgood⟩ :=
    exists_small_simplicialMap_transverse_on_subcomplex K B L hBK hcard φ₀ hB (lt_min hε hδ)
  refine ⟨K', φ, hK', hfinite, hB', hpl,
    fun x hx => (hclose x hx).trans_le (min_le_left ε δ), hfix,
    fun x hx => hδU (mem_cthickening_of_dist_le _ _ δ _ ⟨x, hx, rfl⟩
      ((hclose x hx).trans_le (min_le_right ε δ)).le), hgood⟩

open Classical in
theorem exists_small_simplicialMap_doublePointSet_manifold_mapsTo
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdim : Module.finrank ℝ F = 3)
    (f : E → F) (hf : IsPiecewiseAffineOn f K.space)
    (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ y : F, (K.space ∩ f ⁻¹' {y}).encard ≤ 2)
    {U : Set F} (hU : IsOpen U) (hmap : MapsTo f K.space U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (φ : E → F) (G : Geometry.SimplicialComplex ℝ F),
      IsSubdivision R K ∧ R.faces.Finite ∧ IsPiecewiseAffineOn (simplicialMap R φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap R φ x) (f x) < ε) ∧
        MapsTo (simplicialMap R φ) K.space U ∧
        (∀ v ∈ R.vertices, IsPLHomeomorphOn (simplicialMap R φ) (starComplex R v).space
          (simplicialMap R φ '' (starComplex R v).space)) ∧
        IsLocallyInjective (K.space.domRestrict (simplicialMap R φ)) ∧
        (∀ y : F, (K.space ∩ (simplicialMap R φ) ⁻¹' {y}).encard ≤ 2) ∧
        G.faces.Finite ∧ G.space = doublePointSet (simplicialMap R φ) K.space ∧
        IsCombinatorialManifoldWithBoundary 1 G ∧
        ∀ y ∈ G.space, HasPLDoubleCrossingAt (simplicialMap R φ) K.space y := by
  obtain ⟨δ, hδ, hδU⟩ :=
    ((isPolyhedron_space K).isCompact.image_of_continuousOn hf.continuousOn).exists_cthickening_subset_open
      hU hmap.image_subset
  obtain ⟨R, φ, G, hR, hfinite, hpl, hclose, hstar, hlocal, hfiber,
    hGfinite, hGspace, hGman, hcross⟩ :=
    exists_small_simplicialMap_doublePointSet_manifold K hK hdim f hf hloc hcard (lt_min hε hδ)
  refine ⟨R, φ, G, hR, hfinite, hpl, fun x hx => (hclose x hx).trans_le (min_le_left ε δ),
    fun x hx => hδU (mem_cthickening_of_dist_le _ _ δ _ ⟨x, hx, rfl⟩
      ((hclose x hx).trans_le (min_le_right ε δ)).le),
    hstar, hlocal, hfiber, hGfinite, hGspace, hGman, hcross⟩

open Classical in
theorem exists_small_simplicialMap_doublePointSet_with_boundary_in_halfSpace_mapsTo
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdim : Module.finrank ℝ F = 3)
    (ℓ : F →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (f : E → F) (hf : IsPiecewiseAffineOn f K.space)
    (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ y : F, (K.space ∩ f ⁻¹' {y}).encard ≤ 2)
    (hnonneg : ∀ x ∈ K.space, 0 ≤ ℓ (f x))
    (hboundary : ∀ x ∈ (boundaryComplex 2 K).space, ℓ (f x) = 0)
    {U : Set F} (hU : ∀ x ∈ K.space, U ∈ 𝓝[{y : F | 0 ≤ ℓ y}] (f x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (φ : E → F) (G : Geometry.SimplicialComplex ℝ F),
      IsSubdivision R K ∧ R.faces.Finite ∧ IsPiecewiseAffineOn (simplicialMap R φ) K.space ∧
      (∀ x ∈ K.space, dist (simplicialMap R φ x) (f x) < ε) ∧
      MapsTo (simplicialMap R φ) K.space U ∧
      (∀ v ∈ R.vertices, IsPLHomeomorphOn (simplicialMap R φ) (starComplex R v).space
        (simplicialMap R φ '' (starComplex R v).space)) ∧
      IsLocallyInjective (K.space.domRestrict (simplicialMap R φ)) ∧
      (∀ y : F, (K.space ∩ (simplicialMap R φ) ⁻¹' {y}).encard ≤ 2) ∧
      (∀ x ∈ K.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
      (∀ x ∈ K.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ (boundaryComplex 2 K).space) ∧
      G.faces.Finite ∧ G.space = doublePointSet (simplicialMap R φ) K.space ∧
      IsCombinatorialManifoldWithBoundary 1 G ∧
      (∀ y ∈ G.space,
        (ℓ y = 0 ∧ HasPLBoundaryDoubleCrossingAt (simplicialMap R φ) K.space {z : F | 0 ≤ ℓ z} y) ∨
        (0 < ℓ y ∧ HasPLDoubleCrossingAt (simplicialMap R φ) K.space y)) ∧
      (∀ y, {y} ∈ G.faces → ℓ y = 0 → ∃ a, {z | z ≠ y ∧ {y, z} ∈ G.faces} = {a}) ∧
      (∀ y, {y} ∈ G.faces → ℓ y ≠ 0 →
        ∃ a b, a ≠ b ∧ {z | z ≠ y ∧ {y, z} ∈ G.faces} = {a, b}) ∧
      (boundaryComplex 1 G).space = G.space ∩ {y : F | ℓ y = 0} := by
  let V := interior (U ∪ {y : F | 0 ≤ ℓ y}ᶜ)
  have hcompact := (isPolyhedron_space K).isCompact.image_of_continuousOn hf.continuousOn
  have hsub : f '' K.space ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨W, hW, hWU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hU x hx)
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hW ?_)
    intro z hz
    by_cases hnonnegz : 0 ≤ ℓ z
    · exact Or.inl (hWU ⟨hz, hnonnegz⟩)
    · exact Or.inr hnonnegz
  obtain ⟨δ, hδ, hδV⟩ := hcompact.exists_cthickening_subset_open isOpen_interior hsub
  obtain ⟨R, φ, G, hR, hfinite, hpl, hclose, hstar, hlocal, hfiber, hnonneg', hboundary',
      hGfinite, hGspace, hGman, hcross, hdegree, hdegreeInterior, hGboundary⟩ :=
    exists_small_simplicialMap_doublePointSet_with_boundary_in_halfSpace
      K hK hdim ℓ hℓ f hf hloc hcard hnonneg hboundary (lt_min hε hδ)
  refine ⟨R, φ, G, hR, hfinite, hpl, fun x hx => (hclose x hx).trans_le (min_le_left ε δ),
    fun x hx => (interior_subset (hδV (mem_cthickening_of_dist_le _ _ δ _ ⟨x, hx, rfl⟩
      ((hclose x hx).trans_le (min_le_right ε δ)).le))).resolve_right
        (fun hnot => hnot (hnonneg' x hx)),
    hstar, hlocal, hfiber, hnonneg', hboundary', hGfinite, hGspace, hGman,
    hcross, hdegree, hdegreeInterior, hGboundary⟩
theorem exists_isOpen_forall_exists_small_isPLOn_crossing_in_chart_mapsTo
    {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (f : EuclideanSpace ℝ (Fin d) → X)
    (hf : IsPLOn d 3 f K.space) (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ z, (K.space ∩ f ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    {y : X} (hy : y ∈ doublePointSet f K.space) (hye : y ∈ e.source)
    {P : Set X} (hmap : MapsTo f K.space P) (hyP : y ∈ interior P)
    {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∩ interior P ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (g : EuclideanSpace ℝ (Fin d) → X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        IsPLOn d 3 g K.space ∧ (∀ x, dist (g x) (f x) < ε) ∧
        MapsTo g K.space P ∧
        IsLocallyInjective (K.space.domRestrict g) ∧ (∀ z, (K.space ∩ g ⁻¹' {z}).encard ≤ 2) ∧
        (∀ z ∉ V ∩ interior P, g ⁻¹' {z} = f ⁻¹' {z}) ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space) ∧
        ∀ z ∈ W ∩ doublePointSet g K.space,
          HasPLDoubleCrossingAt (e ∘ g) (K.space ∩ g ⁻¹' e.source) (e z) := by
  obtain ⟨W, hW, hyW, hWV, hWe, hsmall⟩ :=
    exists_isOpen_forall_exists_small_isPLOn_crossing_in_chart K hK f hf hloc hcard e he hy hye
      (Filter.inter_mem hV (isOpen_interior.mem_nhds hyP))
  refine ⟨W, hW, hyW, hWV, hWe, fun ε hε => ?_⟩
  obtain ⟨g, G, hg, hclose, hgloc, hgcard, hfiber, hGfinite, hGman, hGspace, hcross⟩ := hsmall ε hε
  exact ⟨g, G, hg, hclose, Topology.mapsTo_of_preimage_singleton_eq_off hmap
    (inter_subset_right.trans interior_subset) hfiber, hgloc, hgcard, hfiber,
    hGfinite, hGman, hGspace, hcross⟩

theorem SingularTwoCell.exists_compact_piece_with_perturbation_radius
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [HasGroupoid M (plGroupoid 3)] (D : SingularTwoCell M) :
    ∃ P : Set M, ∃ T : PLPiece 3 M P,
      IsCompact P ∧ IsCombinatorialManifoldWithBoundary 3 T.piece.complex ∧
      D '' D.domain ⊆ interior P ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ g : EuclideanSpace ℝ (Fin 2) → M,
          (∀ x ∈ D.domain, dist (g x) (D x) < δ) → MapsTo g D.domain (interior P) := by
  let _ : Nonempty M := ⟨D 0⟩
  obtain ⟨P, T, hP, hT, hDP⟩ := D.exists_compact_piece_neighborhood
  obtain ⟨δ, hδ, hδP⟩ :=
    (D.isPLBall_domain.isPolyhedron.isCompact.image_of_continuousOn D.continuousOn).exists_cthickening_subset_open
      isOpen_interior hDP
  refine ⟨P, T, hP, hT, hDP, δ, hδ, fun g hclose x hx =>
    hδP (mem_cthickening_of_dist_le _ _ δ _ ⟨x, hx, rfl⟩ (hclose x hx).le)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end
