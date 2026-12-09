/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Analysis.Convex.ConvexLevelSet
public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedronTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.FiberCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry
public import Mathlib.Analysis.Convex.Intrinsic

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsHPolytope.preimage_affineMap_of_injective {P : Set F} (hP : IsHPolytope P)
    (A : E →ᵃ[ℝ] F) (hA : Function.Injective A) : IsHPolytope (A ⁻¹' P) := by
  obtain ⟨ι, hι, l, c, hrepr⟩ := hP.2
  let _ : Finite ι := hι
  have hlinear : Function.Injective A.linear := A.linear_injective_iff.mpr hA
  have hemb : IsClosedEmbedding A := by
    have h := (Homeomorph.addRight (A 0)).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hlinear))
    convert h using 1
    ext x
    change A x = A.linear x + A 0
    simpa using A.map_vadd 0 x
  refine ⟨hemb.isCompact_preimage hP.isCompact, ι, inferInstance,
    fun i => (l i).comp A.linear, fun i => c i - l i (A 0), ?_⟩
  ext x
  have hAx : A x = A.linear x + A 0 := by simpa using A.map_vadd 0 x
  simp only [mem_preimage, hrepr, mem_ofPred_eq, LinearMap.comp_apply, hAx, map_add]
  exact forall_congr' fun i => le_sub_iff_add_le.symm

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_fiber {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : IsHPolytope C)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hinter : (interior C ∩ {x | ℓ x = r}).Nonempty) :
    IsPLBall n (C ∩ {x | ℓ x = r}) := by
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber hn ℓ hℓ r
  have hQ : IsHPolytope (e ⁻¹' C) := hC.preimage_affineMap_of_injective e hleft.injective
  obtain ⟨x, hx, hxr⟩ := hinter
  have hxQ : π x ∈ interior (e ⁻¹' C) :=
    preimage_interior_subset_interior_preimage e.continuous_of_finiteDimensional
      (by change e (π x) ∈ interior C; rwa [(hfixed x).mpr hxr])
  have hball : IsPLBall n (e ⁻¹' C) := by simpa using hQ.isPLBall ⟨π x, hxQ⟩
  apply hball.of_isPLHomeomorphOn
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
    ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron hQ.isPolyhedron
      (subset_univ _))
  refine ⟨fun y hy => ⟨hy, hheight y⟩, hleft.injective.injOn, ?_⟩
  rintro y ⟨hy, hyr⟩
  exact ⟨π y, by change e (π y) ∈ C; rwa [(hfixed y).mpr hyr], (hfixed y).mpr hyr⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_slab {C : Set E} (hC : IsHPolytope C)
    (a : E →ᵃ[ℝ] ℝ) {r s : ℝ}
    (hinter : (interior C ∩ {x | r < a x ∧ a x < s}).Nonempty) :
    IsPLBall (Module.finrank ℝ E) (C ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  have hpoly : IsHPolytope (C ∩ {x | r ≤ a x ∧ a x ≤ s}) :=
    hC.inter_preimage isHPolytope_Icc a
  apply hpoly.isPLBall
  obtain ⟨x, hx, hr, hs⟩ := hinter
  refine ⟨x, ?_⟩
  rw [interior_inter]
  refine ⟨hx, ?_⟩
  have ho : IsOpen {y | r < a y ∧ a y < s} :=
    (isOpen_lt continuous_const a.continuous_of_finiteDimensional).inter
      (isOpen_lt a.continuous_of_finiteDimensional continuous_const)
  have hsub : {y | r < a y ∧ a y < s} ⊆ {y | r ≤ a y ∧ a y ≤ s} :=
    fun _ hy => ⟨hy.1.le, hy.2.le⟩
  apply interior_mono hsub
  rw [ho.interior_eq]
  exact ⟨hr, hs⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem exists_mem_intrinsicInterior_fiber_of_convex
    {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} (hf : Continuous f) {r : ℝ}
    (hbelow : ∃ x ∈ C, f x < r) (habove : ∃ y ∈ C, r < f y) :
    ∃ x ∈ intrinsicInterior ℝ C, f x = r := by
  obtain ⟨p, hpC, hpr⟩ := hbelow
  let A : AffineSubspace ℝ E := affineSpan ℝ C
  have hpA : p ∈ A := subset_affineSpan ℝ C hpC
  let pA : A := ⟨p, hpA⟩
  have hAne : Nonempty A := ⟨pA⟩
  let V : Submodule ℝ E := A.direction
  let e : V ≃ᵃ[ℝ] A := AffineEquiv.vaddConst ℝ pA
  let e' : V ≃ᴬ[ℝ] A := by
    letI : Nonempty A := hAne
    exact AffineEquiv.toContinuousAffineEquiv e
  let h : V ≃ₜ A := e'.toHomeomorph
  have he : ∀ x, h x = e x := fun x => rfl
  have hes : ∀ x, h.symm x = e.symm x := fun x => rfl
  let s : V →ᵃ[ℝ] E := A.subtype.comp e.toAffineMap
  let C_V : Set V := s ⁻¹' C
  have hsV (v : V) : s v = (e v : E) := rfl
  have hCV : Convex ℝ C_V := hC.affine_preimage s
  have hCA : C_V = h.symm '' (A.subtype ⁻¹' C) := by
    ext v
    constructor
    · intro hv
      exact ⟨e v, hv, by rw [hes]; exact e.symm_apply_apply v⟩
    · rintro ⟨a, ha, rfl⟩
      change s (e.symm a) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact ha
  obtain ⟨z, hzint⟩ := Set.Nonempty.intrinsicInterior hC ⟨p, hpC⟩
  obtain ⟨zA, hzAint, -⟩ := mem_intrinsicInterior.mp hzint
  have hzVint : e.symm zA ∈ interior C_V := by
    rw [hCA]
    have hh := h.symm.image_interior (A.subtype ⁻¹' C)
    rw [← hh]
    refine ⟨zA, hzAint, ?_⟩
    simp only [hes]
  have hbelowV : ∃ x ∈ C_V, (f ∘ s) x < r := by
    refine ⟨e.symm ⟨p, hpA⟩, ?_, ?_⟩
    · change s (e.symm ⟨p, hpA⟩) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact hpC
    · change f (s (e.symm ⟨p, hpA⟩)) < r
      rw [hsV, e.apply_symm_apply]
      exact hpr
  have haboveV : ∃ y ∈ C_V, r < (f ∘ s) y := by
    obtain ⟨y, hy, hyr⟩ := habove
    have hyA : y ∈ A := subset_affineSpan ℝ C hy
    refine ⟨e.symm ⟨y, hyA⟩, ?_, ?_⟩
    · change s (e.symm ⟨y, hyA⟩) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact hy
    · change r < f (s (e.symm ⟨y, hyA⟩))
      rw [hsV, e.apply_symm_apply]
      exact hyr
  obtain ⟨v, hvint, hvr⟩ := Convex.exists_mem_interior_eq_of_exists_lt_of_lt hCV ⟨_, hzVint⟩
    (hf.comp s.continuous_of_finiteDimensional) hbelowV haboveV
  refine ⟨s v, ?_, hvr⟩
  rw [mem_intrinsicInterior]
  refine ⟨e v, ?_, rfl⟩
  rw [← he v]
  change h v ∈ interior (A.subtype ⁻¹' C)
  have hh := h.image_interior C_V
  rw [hCA, Set.image_image] at hh
  simp only [h.apply_symm_apply, Set.image_id'] at hh
  rw [← hh]
  exact ⟨v, by rwa [hCA] at hvint, rfl⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_fiber_of_affineDimension {C : Set E} (hC : IsHPolytope C) {n : ℕ}
    (hdim : Module.finrank ℝ (vectorSpan ℝ C) = n + 1) (l : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (hinter : (intrinsicInterior ℝ C ∩ {x | l x = r}).Nonempty)
    (hbelow : ∃ x ∈ C, l x < r) (habove : ∃ y ∈ C, r < l y) :
    IsPLBall n (C ∩ {x | l x = r}) := by
  obtain ⟨p, hpC, hpr⟩ := hbelow
  let A : AffineSubspace ℝ E := affineSpan ℝ C
  have hpA : p ∈ A := subset_affineSpan ℝ C hpC
  let pA : A := ⟨p, hpA⟩
  have hAne : Nonempty A := ⟨pA⟩
  let V : Submodule ℝ E := A.direction
  have hdimV : Module.finrank ℝ V = n + 1 := by
    change Module.finrank ℝ (affineSpan ℝ C).direction = n + 1
    rw [direction_affineSpan]
    exact hdim
  let e : V ≃ᵃ[ℝ] A := AffineEquiv.vaddConst ℝ pA
  let e' : V ≃ᴬ[ℝ] A := by
    letI : Nonempty A := hAne
    exact AffineEquiv.toContinuousAffineEquiv e
  let h : V ≃ₜ A := e'.toHomeomorph
  have he : ∀ x, h x = e x := fun x => rfl
  have hes : ∀ x, h.symm x = e.symm x := fun x => rfl
  let s : V →ᵃ[ℝ] E := A.subtype.comp e.toAffineMap
  let C₀ : Set V := s ⁻¹' C
  have hsV (v : V) : s v = (e v : E) := rfl
  have hs_inj : Function.Injective s := fun v w hvw => e.injective (Subtype.ext hvw)
  have hC₀ : IsHPolytope C₀ := hC.preimage_affineMap_of_injective s hs_inj
  have hC₀_eq : C₀ = h.symm '' (A.subtype ⁻¹' C) := by
    ext v
    constructor
    · intro hv
      exact ⟨e v, hv, by rw [hes]; exact e.symm_apply_apply v⟩
    · rintro ⟨a, ha, rfl⟩
      change s (e.symm a) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact ha
  let ℓ : V →ₗ[ℝ] ℝ := l.linear.comp V.subtype
  have hlev (a : A) : ℓ (e.symm a) = l a - l p := by
    change l.linear (((e.symm a : V) : E)) = l a - l p
    have hsymm : ((e.symm a : V) : E) = (a : E) -ᵥ (pA : E) := rfl
    rw [hsymm, l.linear_apply_vsub]
    rfl
  obtain ⟨z, hzint, hzr⟩ := hinter
  obtain ⟨zA, hzAint, hzAval⟩ := mem_intrinsicInterior.mp hzint
  have hzAlev : l zA = r := by
    rw [show (zA : E) = z from hzAval]
    exact hzr
  have hz₀int : e.symm zA ∈ interior C₀ := by
    rw [hC₀_eq]
    have hh := h.symm.image_interior (A.subtype ⁻¹' C)
    rw [← hh]
    refine ⟨zA, hzAint, ?_⟩
    simp only [hes]
  have hz₀lev : ℓ (e.symm zA) = r - l p := by
    rw [hlev, hzAlev]
  have hsv (v : V) : l (s v) = l p + ℓ v := by
    change l ((v : E) +ᵥ (pA : E)) = l p + l.linear (v : E)
    rw [l.map_vadd]
    change l.linear (v : E) + l (pA : E) = l p + l.linear (v : E)
    rw [show l (pA : E) = l p from rfl]
    ring
  have hbelow₀ : ∃ x ∈ C₀, ℓ x < r - l p := by
    refine ⟨e.symm pA, ?_, ?_⟩
    · change s (e.symm pA) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact hpC
    · rw [hlev]
      linarith
  have habove₀ : ∃ y ∈ C₀, r - l p < ℓ y := by
    obtain ⟨y, hy, hyr⟩ := habove
    have hyA : y ∈ A := subset_affineSpan ℝ C hy
    refine ⟨e.symm ⟨y, hyA⟩, ?_, ?_⟩
    · change s (e.symm ⟨y, hyA⟩) ∈ C
      rw [hsV, e.apply_symm_apply]
      exact hy
    · rw [hlev]
      linarith
  have hℓ : ℓ ≠ 0 := by
    intro hzero
    obtain ⟨y, hy, hyr⟩ := habove
    have hylev : ℓ (e.symm ⟨y, subset_affineSpan ℝ C hy⟩) = l y - l p := hlev _
    rw [hzero] at hylev
    simp only [LinearMap.zero_apply] at hylev
    linarith
  have hball₀ : IsPLBall n (C₀ ∩ {v | ℓ v = r - l p}) :=
    hC₀.isPLBall_inter_fiber hdimV ℓ hℓ ⟨e.symm zA, hz₀int, hz₀lev⟩
  have hsection : s '' (C₀ ∩ {v | ℓ v = r - l p}) = C ∩ {x | l x = r} := by
    ext x
    constructor
    · rintro ⟨v, ⟨hvC, hvlev⟩, rfl⟩
      refine ⟨hvC, ?_⟩
      change l (s v) = r
      rw [hsv, hvlev]
      ring
    · rintro ⟨hxC, hxr⟩
      have hxA : x ∈ A := subset_affineSpan ℝ C hxC
      refine ⟨e.symm ⟨x, hxA⟩, ⟨?_, ?_⟩, ?_⟩
      · change s (e.symm ⟨x, hxA⟩) ∈ C
        rw [hsV, e.apply_symm_apply]
        exact hxC
      · change ℓ (e.symm ⟨x, hxA⟩) = r - l p
        rw [hlev]
        change l x - l p = r - l p
        rw [hxr]
      · change (e (e.symm ⟨x, hxA⟩) : E) = x
        rw [e.apply_symm_apply]
  have hPL : IsPLHomeomorphOn s (C₀ ∩ {v | ℓ v = r - l p})
      (s '' (C₀ ∩ {v | ℓ v = r - l p})) := by
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hball₀.isPolyhedron ?_ ?_
    · exact (isPiecewiseAffineOn_of_affine s isOpen_univ).mono_of_isPolyhedron
        hball₀.isPolyhedron (subset_univ _)
    · exact hs_inj.injOn.bijOn_image
  rw [← hsection]
  exact hball₀.of_isPLHomeomorphOn hPL

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_fiber_of_lt_of_lt {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hbelow : ∃ x ∈ C, ℓ x < r) (habove : ∃ y ∈ C, r < ℓ y) :
    IsPLBall n (C ∩ {x | ℓ x = r}) := by
  have hℓ' : ℓ ≠ 0 := hℓ
  clear hℓ'
  have hdim : Module.finrank ℝ (vectorSpan ℝ C) = n + 1 := by
    rw [← direction_affineSpan,
      (hC.convex.interior_nonempty_iff_affineSpan_eq_top).mp hinter,
      AffineSubspace.direction_top]
    simpa using hn
  obtain ⟨x, hx, hxr⟩ := exists_mem_intrinsicInterior_fiber_of_convex hC.convex
    ℓ.continuous_of_finiteDimensional hbelow habove
  refine hC.isPLBall_inter_fiber_of_affineDimension hdim ℓ.toAffineMap ⟨x, hx, ?_⟩ ?_ ?_
  · simpa using hxr
  · simpa using hbelow
  · simpa using habove

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_slab_of_le_of_le {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) (a : E →ᵃ[ℝ] ℝ) {r s : ℝ} (hrs : r < s)
    (hbelow : ∃ x ∈ C, a x ≤ r) (habove : ∃ y ∈ C, s ≤ a y) :
    IsPLBall (Module.finrank ℝ E) (C ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  obtain ⟨x, hx, hxr⟩ := hbelow
  obtain ⟨y, hy, hsy⟩ := habove
  obtain ⟨z, hz, hzm⟩ := Convex.exists_mem_interior_eq_of_exists_lt_of_lt hC.convex hinter
    a.continuous_of_finiteDimensional
    (r := (r + s) / 2) ⟨x, hx, by linarith⟩ ⟨y, hy, by linarith⟩
  exact hC.isPLBall_inter_slab a ⟨z, hz, by rw [hzm]; linarith, by rw [hzm]; linarith⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPLBall_convexHull_inter_fiber {n : ℕ} (hn : Module.finrank ℝ E = n + 1)
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hbelow : ∃ x ∈ T, ℓ x < r) (habove : ∃ y ∈ T, r < ℓ y) :
    IsPLBall n (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set E))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT (by omega)]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hne⟩
  exact (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_fiber_of_lt_of_lt
    hn hinter ℓ hℓ
    (by obtain ⟨x, hx, hxr⟩ := hbelow; exact ⟨x, subset_convexHull ℝ _ hx, hxr⟩)
    (by obtain ⟨y, hy, hry⟩ := habove; exact ⟨y, subset_convexHull ℝ _ hy, hry⟩)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPLBall_convexHull_inter_slab (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = Module.finrank ℝ E + 1)
    (a : E →ᵃ[ℝ] ℝ) {r s : ℝ} (hrs : r < s)
    (hbelow : ∃ x ∈ T, a x ≤ r) (habove : ∃ y ∈ T, s ≤ a y) :
    IsPLBall (Module.finrank ℝ E) (convexHull ℝ (T : Set E) ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set E))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT hcard]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hne⟩
  exact (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_slab_of_le_of_le
    hinter a hrs
    (by obtain ⟨x, hx, hxr⟩ := hbelow; exact ⟨x, subset_convexHull ℝ _ hx, hxr⟩)
    (by obtain ⟨y, hy, hsy⟩ := habove; exact ⟨y, subset_convexHull ℝ _ hy, hsy⟩)
end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_lt_and_gt_of_mem_convexHull_fiber {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset E) (a : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (havoid : ∀ v ∈ s, a v ≠ r)
    (hne : (convexHull ℝ (s : Set E) ∩ {x | a x = r}).Nonempty) :
    (∃ x ∈ s, a x < r) ∧ ∃ y ∈ s, r < a y := by
  obtain ⟨p, hp, hpr⟩ := hne
  constructor
  · by_contra hno
    push Not at hno
    have hsub : (s : Set E) ⊆ a ⁻¹' Ioi r := by
      intro v hv
      exact lt_of_le_of_ne (hno v hv) (havoid v hv).symm
    have hpgt := convexHull_min hsub ((convex_Ioi r).affine_preimage a) hp
    exact (show r < a p from hpgt).ne hpr.symm
  · by_contra hno
    push Not at hno
    have hsub : (s : Set E) ⊆ a ⁻¹' Iio r := by
      intro v hv
      exact lt_of_le_of_ne (hno v hv) (havoid v hv)
    have hplt := convexHull_min hsub ((convex_Iio r).affine_preimage a) hp
    exact (show a p < r from hplt).ne hpr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLBall_convexHull_inter_fiber_of_affineIndependent {n : ℕ}
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 2)
    (a : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (hbelow : ∃ x ∈ s, a x < r) (habove : ∃ y ∈ s, r < a y) :
    IsPLBall n (convexHull ℝ (s : Set E) ∩ {x | a x = r}) := by
  obtain ⟨T, hT, hTcard, -⟩ := exists_affineIndependent_openSimplex_superset (n + 1)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 by simp)
    (show Bornology.IsBounded (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
        Bornology.isBounded_empty)
  obtain ⟨A, hA⟩ := exists_isPLHomeomorphOn_affine_of_card_eq hT hs (by omega)
  let g := (a.comp A).linear
  let c := a (A 0)
  have hheight (x : EuclideanSpace ℝ (Fin (n + 1))) : a (A x) = g x + c := by
    simpa only [vadd_eq_add, add_zero, AffineMap.comp_apply] using (a.comp A).map_vadd 0 x
  have hlow : ∃ x ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x < r - c := by
    obtain ⟨x, hx, hxr⟩ := hbelow
    obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn (subset_convexHull ℝ _ hx)
    refine ⟨y, hy, ?_⟩
    rw [← hyx, hheight] at hxr
    linarith
  have hhigh : ∃ y ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))), r - c < g y := by
    obtain ⟨x, hx, hrx⟩ := habove
    obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn (subset_convexHull ℝ _ hx)
    refine ⟨y, hy, ?_⟩
    rw [← hyx, hheight] at hrx
    linarith
  have hg : g ≠ 0 := by
    intro hz
    obtain ⟨x, -, hx⟩ := hlow
    obtain ⟨y, -, hy⟩ := hhigh
    rw [hz, LinearMap.zero_apply] at hx hy
    exact (hx.trans hy).false
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hTne⟩
  have hball := (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_fiber_of_lt_of_lt
    (n := n) (by simp) hinter g hg hlow hhigh
  have himage : A '' (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      {x | g x = r - c}) = convexHull ℝ (s : Set E) ∩ {x | a x = r} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyr⟩, rfl⟩
      refine ⟨hA.bijOn.mapsTo hy, ?_⟩
      change a (A y) = r
      rw [hheight, hyr, sub_add_cancel]
    · rintro ⟨hx, hxr⟩
      obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn hx
      refine ⟨y, ⟨hy, ?_⟩, hyx⟩
      change g y = r - c
      have hh := hheight y
      rw [hyx, hxr] at hh
      linarith
  exact himage ▸ hball.of_isPLHomeomorphOn (hA.restrict hball.isPolyhedron inter_subset_left)

theorem isPLBall_convexHull_inter_fiber_of_ne_vertex_heights {n : ℕ}
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 2)
    (a : E →ᵃ[ℝ] ℝ) {r : ℝ} (havoid : ∀ v ∈ s, a v ≠ r)
    (hne : (convexHull ℝ (s : Set E) ∩ {x | a x = r}).Nonempty) :
    IsPLBall n (convexHull ℝ (s : Set E) ∩ {x | a x = r}) := by
  obtain ⟨hbelow, habove⟩ := exists_lt_and_gt_of_mem_convexHull_fiber s a havoid hne
  exact isPLBall_convexHull_inter_fiber_of_affineIndependent s hs hcard a hbelow habove

omit [FiniteDimensional ℝ E] in
theorem convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E))
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) {r : ℝ}
    (hne : (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Nonempty) :
    (∃ v ∈ s, convexHull ℝ (s : Set E) ∩ {x | ℓ x = r} = {v}) ∨
      ((∃ v ∈ s, ℓ v < r) ∧ ∃ w ∈ s, r < ℓ w) := by
  let K := simplexComplex s hs
  let _ : Finite K.faces := (simplexComplex_faces_finite s hs).to_subtype
  have hsne : s.Nonempty := by
    by_contra hno
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
    simp only [he, Finset.coe_empty, convexHull_empty, empty_inter, Set.not_nonempty_empty] at hne
  have hspace : K.space = convexHull ℝ (s : Set E) := simplexComplex_space s hs hsne
  have hverts : K.vertices ⊆ (s : Set E) :=
    fun v hv => hv.2 (Finset.mem_singleton_self v)
  obtain ⟨p, hp, hpr⟩ := hne
  have hpK : p ∈ K.space := hspace.symm.subset hp
  obtain ⟨v, hv, w, hw, hbounds, hmin, hmax⟩ :=
    exists_extreme_height_fibers K ⟨p, hpK⟩ ℓ (hinj.mono hverts)
  by_cases hvr : ℓ v = r
  · refine Or.inl ⟨v, hverts hv, ?_⟩
    rwa [hspace, hvr] at hmin
  by_cases hwr : ℓ w = r
  · refine Or.inl ⟨w, hverts hw, ?_⟩
    rwa [hspace, hwr] at hmax
  have hbd := hbounds p hpK
  rw [show ℓ p = r from hpr] at hbd
  exact Or.inr ⟨⟨v, hverts hv, lt_of_le_of_ne hbd.1 hvr⟩,
    ⟨w, hverts hw, lt_of_le_of_ne hbd.2 (Ne.symm hwr)⟩⟩

theorem isPLBall_zero_or_isPLBall_convexHull_inter_fiber
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E))
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) {r : ℝ}
    (hne : (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Nonempty) :
    IsPLBall 0 (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∨
      IsPLBall (s.card - 2) (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) := by
  rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt s hs ℓ hinj hne with
    ⟨v, -, heq⟩ | ⟨hbelow, habove⟩
  · exact Or.inl (isPLBall_zero_iff.mpr ⟨v, heq⟩)
  · have hcard : 2 ≤ s.card := by
      obtain ⟨v, hv, hvr⟩ := hbelow
      obtain ⟨w, hw, hrw⟩ := habove
      by_contra hno
      have hle : s.card ≤ 1 := by omega
      have hvw := Finset.card_le_one.mp hle v hv w hw
      exact (hvr.trans hrw).ne (congrArg ℓ hvw)
    exact Or.inr (isPLBall_convexHull_inter_fiber_of_affineIndependent s hs
      (Nat.sub_add_cancel hcard).symm ℓ.toAffineMap hbelow habove)

open Classical in
theorem isPLBall_zero_or_one_inter_face_fibers
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hscard : s.card ≤ 4) (htcard : t.card ≤ 4)
    (hne : s ≠ t) (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hinter : ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})).Nonempty) :
    IsPLBall 0 ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) ∨
    IsPLBall 1 ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) := by
  have hcard : (s ∩ t).card ≤ 3 := by
    by_contra! hbig
    have hsEq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have htEq : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsEq.symm.trans htEq)
  have heq : ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) =
      convexHull ℝ ((s ∩ t : Finset E) : Set E) ∩ {x | ℓ x = r} := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hxr⟩, hxt, -⟩
      exact ⟨by simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩, hxr⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left) hx, hxr⟩,
        convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) hx, hxr⟩
  have hverts : ((s ∩ t : Finset E) : Set E) ⊆ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1)
      (Finset.singleton_nonempty v)
  rw [heq] at hinter ⊢
  rcases isPLBall_zero_or_isPLBall_convexHull_inter_fiber (s ∩ t)
    (affineIndependent_of_subset (K.indep hs) Finset.inter_subset_left) ℓ (hinj.mono hverts) hinter
        with h | h
  · exact Or.inl h
  · have hdim : (s ∩ t).card - 2 = 0 ∨ (s ∩ t).card - 2 = 1 := by omega
    exact hdim.elim (fun hz => Or.inl (hz ▸ h)) (fun hz => Or.inr (hz ▸ h))
end DifferentialGeometry.Topology.PiecewiseLinear

end
