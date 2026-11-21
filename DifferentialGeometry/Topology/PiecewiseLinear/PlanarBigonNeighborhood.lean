/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskArcNeighborhood

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem HasPLCurveCrossingOnAt.of_openPartialHomeomorph_of_finrank_eq
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S A B : Set F} {S' A' B' : Set E} {x : F} (e : OpenPartialHomeomorph F E)
    (he : IsPiecewiseAffineOn e e.source) (hx : x ∈ e.source)
    (hcross : HasPLCurveCrossingOnAt S' A' B' (e x))
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ S')
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A ↔ e y ∈ A')
    (hB : ∀ᶠ y in 𝓝 x, y ∈ B ↔ e y ∈ B') : HasPLCurveCrossingOnAt S A B x := by
  obtain ⟨U, V, φ, T, P, Q, hU, hV, hxU, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ,
    hlocal⟩ := hcross
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq E F hdim
  let l := L.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  let k₀ := e.trans (hφ.toOpenPartialHomeomorph hU hV)
  let k := k₀.trans l
  have hLpa : IsPiecewiseAffineOn l l.source :=
    isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap isOpen_univ
  have hkpa : IsPiecewiseAffineOn k k.source := hLpa.comp (hφ.isPiecewiseAffineOn.comp he)
  have hxk : x ∈ k.source := ⟨⟨hx, hxU⟩, mem_univ _⟩
  have hdimR : ∀ R : Submodule ℝ E,
      Module.finrank ℝ (R.map L.toLinearMap) = Module.finrank ℝ R :=
    fun R => (Submodule.equivMapOfInjective L.toLinearMap L.injective R).finrank_eq.symm
  have hmem : ∀ (R : Submodule ℝ E) (z : E), L z ∈ R.map L.toLinearMap ↔ z ∈ R := by
    intro R z
    exact ⟨fun ⟨y, hy, hyz⟩ => L.injective hyz ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
  have hinf : P.map L.toLinearMap ⊓ Q.map L.toLinearMap = ⊥ := by
    rw [← Submodule.map_inf L.toLinearMap L.injective, hPQ, Submodule.map_bot]
  refine ⟨k.source, k.target, k, T.map L.toLinearMap, P.map L.toLinearMap,
    Q.map L.toLinearMap, k.open_source, k.open_target, hxk,
    isPLHomeomorphOn_openPartialHomeomorph k hkpa, ?_, (hdimR T).trans hT,
    (hdimR P).trans hP, (hdimR Q).trans hQ, Submodule.map_mono hPT,
    Submodule.map_mono hQT, hinf, ?_⟩
  · change L (φ (e x)) = 0
    rw [hφx, map_zero]
  · filter_upwards [(e.continuousAt hx).tendsto.eventually hlocal, hS, hA, hB]
      with y hy hyS hyA hyB
    change (y ∈ S ↔ L (φ (e y)) ∈ T.map L.toLinearMap) ∧
      (y ∈ A ↔ L (φ (e y)) ∈ P.map L.toLinearMap) ∧
      (y ∈ B ↔ L (φ (e y)) ∈ Q.map L.toLinearMap)
    rw [hmem, hmem, hmem]
    exact ⟨hyS.trans hy.1, hyA.trans hy.2.1, hyB.trans hy.2.2⟩

theorem HasPLCurveCrossingOnAt.preimage_linearMap
    {S A B : Set E} {x : F} (ι : F →ₗ[ℝ] E) (hι : Function.Injective ι)
    (hF : Module.finrank ℝ F = 2) (hcross : HasPLCurveCrossingOnAt S A B (ι x))
    (hS : ∀ᶠ y in 𝓝 (ι x), y ∈ S ↔ y ∈ LinearMap.range ι) :
    HasPLCurveCrossingOnAt univ (ι ⁻¹' A) (ι ⁻¹' B) x := by
  classical
  obtain ⟨U, V, φ, T, P, Q, hU, hV, hxU, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ,
    hlocal⟩ := hcross
  obtain ⟨O, hOsub, hO, hxO⟩ := _root_.mem_nhds_iff.mp (hlocal.and hS)
  let e₀ := hφ.toOpenPartialHomeomorph hU hV
  let e := e₀.restrOpen O hO
  have hxe : ι x ∈ e.source := ⟨hxU, hxO⟩
  have he : IsPiecewiseAffineOn e e.source :=
    hφ.isPiecewiseAffineOn.mono e.open_source inter_subset_left
  have hei : IsPiecewiseAffineOn e.symm e.target :=
    hφ.isPiecewiseAffineOn_invFunOn.mono e.open_target inter_subset_left
  have hplane : ∀ y ∈ e.source, y ∈ LinearMap.range ι ↔ e y ∈ T := by
    intro y hy
    exact (hOsub hy.2).2.symm.trans (hOsub hy.2).1.1
  have hcurves : ∀ y ∈ e.source, (y ∈ A ↔ e y ∈ P) ∧ (y ∈ B ↔ e y ∈ Q) :=
    fun y hy => (hOsub hy.2).1.2
  obtain ⟨π, hπι⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hι)
  have hπι' : ∀ y, π (ι y) = y := fun y => LinearMap.congr_fun hπι y
  have hιπ : ∀ y ∈ LinearMap.range ι, ι (π y) = y := by
    rintro _ ⟨y, rfl⟩
    rw [hπι']
  let L : T ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ (hT.trans hF.symm)
  obtain ⟨r, hr⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  let j : F →ₗ[ℝ] E := T.subtype.comp L.symm.toLinearMap
  let ρ : E →ₗ[ℝ] F := L.toLinearMap.comp r
  have hρj : ∀ y, ρ (j y) = y := by
    intro y
    change L (r (T.subtype (L.symm y))) = y
    have hry : r (T.subtype (L.symm y)) = L.symm y := LinearMap.congr_fun hr (L.symm y)
    rw [hry, L.apply_symm_apply]
  have hjρ : ∀ y ∈ T, j (ρ y) = y := by
    intro y hy
    change (L.symm (L (r y)) : E) = y
    rw [L.symm_apply_apply]
    have hry : r y = ⟨y, hy⟩ := LinearMap.congr_fun hr ⟨y, hy⟩
    rw [hry]
  have hjT : ∀ y, j y ∈ T := fun y => (L.symm y).2
  have hji : Function.Injective j := Function.LeftInverse.injective hρj
  have hjrange : LinearMap.range j = T := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact hjT y
    · exact fun y hy => ⟨ρ y, hjρ y hy⟩
  let U₂ : Set F := ι ⁻¹' e.source
  let V₂ : Set F := j ⁻¹' e.target
  let f : F → F := ρ ∘ e ∘ ι
  let g : F → F := π ∘ e.symm ∘ j
  have hU₂ : IsOpen U₂ := e.open_source.preimage ι.continuous_of_finiteDimensional
  have hV₂ : IsOpen V₂ := e.open_target.preimage j.continuous_of_finiteDimensional
  have hfplane : ∀ y ∈ U₂, e (ι y) ∈ T := fun y hy =>
    (hplane (ι y) hy).mp ⟨y, rfl⟩
  have hgplane : ∀ y ∈ V₂, e.symm (j y) ∈ LinearMap.range ι := by
    intro y hy
    apply (hplane _ (e.map_target hy)).mpr
    rw [e.right_inv hy]
    exact hjT y
  have hfm : MapsTo f U₂ V₂ := by
    intro y hy
    change j (ρ (e (ι y))) ∈ e.target
    rw [hjρ _ (hfplane y hy)]
    exact e.map_source hy
  have hgm : MapsTo g V₂ U₂ := by
    intro y hy
    change ι (π (e.symm (j y))) ∈ e.source
    rw [hιπ _ (hgplane y hy)]
    exact e.map_target hy
  have hgf : ∀ y ∈ U₂, g (f y) = y := by
    intro y hy
    change π (e.symm (j (ρ (e (ι y))))) = y
    rw [hjρ _ (hfplane y hy), e.left_inv hy, hπι']
  have hfg : ∀ y ∈ V₂, f (g y) = y := by
    intro y hy
    change ρ (e (ι (π (e.symm (j y))))) = y
    rw [hιπ _ (hgplane y hy), e.right_inv hy, hρj]
  have hfbij : BijOn f U₂ V₂ := by
    refine ⟨hfm, ?_, ?_⟩
    · intro y hy z hz hyz
      exact (hgf y hy).symm.trans ((congrArg g hyz).trans (hgf z hz))
    · exact fun y hy => ⟨g y, hgm hy, hfg y hy⟩
  have hpa : IsPiecewiseAffineOn f U₂ := by
    have hιpa := isPiecewiseAffineOn_of_affine ι.toAffineMap hU₂
    have hρpa := isPiecewiseAffineOn_of_affine ρ.toAffineMap isOpen_univ
    have h := hρpa.comp (he.comp hιpa)
    rw [preimage_univ, inter_univ] at h
    change IsPiecewiseAffineOn f (U₂ ∩ U₂) at h
    simpa only [inter_self] using h
  have hgpa : IsPiecewiseAffineOn g V₂ := by
    have hjpa := isPiecewiseAffineOn_of_affine j.toAffineMap hV₂
    have hπpa := isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ
    have h := hπpa.comp (hei.comp hjpa)
    rw [preimage_univ, inter_univ] at h
    change IsPiecewiseAffineOn g (V₂ ∩ V₂) at h
    simpa only [inter_self] using h
  have hf : IsPLHomeomorphOn f U₂ V₂ := by
    refine ⟨hfbij, hpa, hgpa.congr ?_⟩
    intro y hy
    apply hfbij.injOn (hfbij.surjOn.mapsTo_invFunOn hy) (hgm hy)
    exact (hfbij.invOn_invFunOn.2 hy).trans (hfg y hy).symm
  have hdim : ∀ R : Submodule ℝ E, R ≤ T →
      Module.finrank ℝ (R.comap j) = Module.finrank ℝ R := by
    intro R hRT
    have hmap : (R.comap j).map j = R :=
      Submodule.map_comap_eq_of_le (by rw [hjrange]; exact hRT)
    have hd := (Submodule.equivMapOfInjective j hji (R.comap j)).finrank_eq
    rwa [hmap] at hd
  have hinf : P.comap j ⊓ Q.comap j = ⊥ := by
    rw [← Submodule.comap_inf, hPQ, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact hji
  refine ⟨U₂, V₂, f, ⊤, P.comap j, Q.comap j, hU₂, hV₂, hxe, hf, ?_,
    ?_, (hdim P hPT).trans hP, (hdim Q hQT).trans hQ, le_top, le_top, hinf, ?_⟩
  · change ρ (φ (ι x)) = 0
    rw [hφx, map_zero]
  · simpa only [finrank_top] using hF
  · filter_upwards [hU₂.mem_nhds hxe] with y hy
    have hjf : j (f y) = e (ι y) := hjρ _ (hfplane y hy)
    refine ⟨iff_of_true (mem_univ y) (Submodule.mem_top), ?_, ?_⟩
    · change ι y ∈ A ↔ j (f y) ∈ P
      rw [hjf]
      exact (hcurves (ι y) hy).1
    · change ι y ∈ B ↔ j (f y) ∈ Q
      rw [hjf]
      exact (hcurves (ι y) hy).2

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.exists_isPLBall_neighborhood_with_crosscut_traces
    {ι : Type*} [Finite ι] {D U : Set Plane} (hD : IsPLBall 2 D)
    (hU : IsOpen U) (hDU : D ⊆ U) (A : ι → Set Plane)
    (q : ι → (Fin 2 → ℝ) → Plane)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (A i))
    (hDA : ∀ i, IsPLBall 1 (D ∩ A i))
    (hends : ∀ i, Disjoint D (q i '' stdSimplexBoundary 1)) :
    ∃ (Q : Set Plane) (γ : ι → ℝ → Plane),
      IsPLBall 2 Q ∧ D ⊆ interior Q ∧ Q ⊆ U ∧
      ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i ∩ Q) ∧
        Schoenflies.IsCrosscut (frontier Q) (A i ∩ Q) (γ i 0) (γ i 1) := by
  classical
  obtain ⟨Q, hQ, hDQ, hQU, htr⟩ :=
    hD.exists_isPLBall_neighborhood_with_arc_traces hU hDU A q hq hDA hends
  have hparam (i : ι) : ∃ γ : ℝ → Plane,
      IsPLHomeomorphOn γ (Icc 0 1) (A i ∩ Q) ∧
        Schoenflies.IsCrosscut (frontier Q) (A i ∩ Q) (γ 0) (γ 1) := by
    obtain ⟨r, hr⟩ := (htr i).1
    have hbd : r '' stdSimplexBoundary 1 = (A i ∩ Q) ∩ frontier Q := by
      rw [(htr i).2 r hr]
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, hQ.isPolyhedron.isClosed.frontier_subset hx.2⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    obtain ⟨γ, hγ, he⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hr hbd
    refine ⟨γ, hγ, hγ.isCrosscut_of_image_Ioo_subset_interior hQ ?_ ?_ ?_⟩
    · exact (he.subset (Or.inl rfl)).2
    · exact (he.subset (Or.inr rfl)).2
    · rw [hγ.image_Ioo_eq_sdiff_endpoints (by norm_num), he]
      intro x hx
      rw [← closure_sdiff_frontier, hQ.isPolyhedron.isClosed.closure_eq]
      exact ⟨hx.1.2, fun hxf => hx.2 ⟨hx.1, hxf⟩⟩
  choose γ hγ using hparam
  exact ⟨Q, γ, hQ, hDQ, hQU, hγ⟩

theorem isPLHomeomorphOn_fst_openPartialHomeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : OpenPartialHomeomorph E (F × ℝ))
    (he : IsPiecewiseAffineOn e e.source) {T : Set E} (hT : IsPolyhedron T)
    (hTs : T ⊆ e.source) (hTz : ∀ x ∈ T, (e x).2 = 0) :
    IsPLHomeomorphOn (fun x => (e x).1) T ((fun x => (e x).1) '' T) := by
  have hp : IsPiecewiseAffineOn (Prod.fst : F × ℝ → F) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ F ℝ).toAffineMap isOpen_univ
  have hpa : IsPiecewiseAffineOn (fun x => (e x).1) e.source := by
    simpa only [preimage_univ, inter_univ, Function.comp_def] using hp.comp he
  have hinj : InjOn (fun x => (e x).1) T := by
    intro x hx y hy hxy
    apply e.injOn (hTs hx) (hTs hy)
    exact Prod.ext hxy ((hTz x hx).trans (hTz y hy).symm)
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hT
    (hpa.mono_of_isPolyhedron hT hTs) hinj.bijOn_image

theorem IsPLBall.exists_isPLBall_neighborhood_with_chart_crosscuts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (e : OpenPartialHomeomorph E (Plane × ℝ))
    (he : IsPiecewiseAffineOn e e.source) {D : Set E} (hD : IsPLBall 2 D)
    (hDs : D ⊆ e.source) (hDz : ∀ x ∈ D, (e x).2 = 0)
    (A : ι → Set E) (q : ι → (Fin 2 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (A i))
    (hAs : ∀ i, A i ⊆ e.source) (hAz : ∀ i, ∀ x ∈ A i, (e x).2 = 0)
    (hDA : ∀ i, IsPLBall 1 (D ∩ A i))
    (hends : ∀ i, Disjoint D (q i '' stdSimplexBoundary 1))
    {U : Set Plane} (hU : IsOpen U) (hDU : (fun x => (e x).1) '' D ⊆ U) :
    ∃ (Q : Set Plane) (γ : ι → ℝ → Plane),
      IsPLBall 2 Q ∧ (fun x => (e x).1) '' D ⊆ interior Q ∧ Q ⊆ U ∧
      ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (((fun x => (e x).1) '' A i) ∩ Q) ∧
        Schoenflies.IsCrosscut (frontier Q) (((fun x => (e x).1) '' A i) ∩ Q)
          (γ i 0) (γ i 1) := by
  let f : E → Plane := fun x => (e x).1
  have hfD : IsPLHomeomorphOn f D (f '' D) :=
    isPLHomeomorphOn_fst_openPartialHomeomorph e he hD.isPolyhedron hDs hDz
  have hA (i : ι) : IsPLBall 1 (A i) := ⟨q i, hq i⟩
  have hfA (i : ι) : IsPLHomeomorphOn f (A i) (f '' A i) :=
    isPLHomeomorphOn_fst_openPartialHomeomorph e he (hA i).isPolyhedron (hAs i) (hAz i)
  have hinj (i : ι) {x y : E} (hx : x ∈ D) (hy : y ∈ A i) (hxy : f x = f y) :
      x = y :=
    e.injOn (hDs hx) (hAs i hy) (Prod.ext hxy ((hDz x hx).trans (hAz i y hy).symm))
  have hinter (i : ι) : f '' (D ∩ A i) = (f '' D) ∩ (f '' A i) :=
    image_inter_on fun x hx y hy hxy => (hinj i hy hx hxy.symm).symm
  have hDA' (i : ι) : IsPLBall 1 ((f '' D) ∩ (f '' A i)) := by
    rw [← hinter i]
    exact (hDA i).of_isPLHomeomorphOn
      (isPLHomeomorphOn_fst_openPartialHomeomorph e he (hDA i).isPolyhedron
        (inter_subset_left.trans hDs) (fun x hx => hDz x hx.1))
  have he' (i : ι) : Disjoint (f '' D) ((f ∘ q i) '' stdSimplexBoundary 1) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨t, ht, htx⟩
    have htA : q i t ∈ A i := (hq i).bijOn.mapsTo ht.1
    have hxt : x = q i t := hinj i hx htA htx.symm
    exact (disjoint_left.mp (hends i)) hx (hxt ▸ mem_image_of_mem (q i) ht)
  exact (hD.of_isPLHomeomorphOn hfD).exists_isPLBall_neighborhood_with_crosscut_traces
    hU hDU (fun i => f '' A i) (fun i => f ∘ q i)
      (fun i => (hq i).trans (hfA i)) hDA' he'

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.exists_isPLBall_neighborhood_with_two_crossings
    {D U A C : Set Plane} {p q : Plane} (hD : IsPLBall 2 D)
    (hU : IsOpen U) (hDU : D ⊆ U)
    {r s : (Fin 2 → ℝ) → Plane}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A)
    (hs : IsPLHomeomorphOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) C)
    (hDA : IsPLBall 1 (D ∩ A)) (hDC : IsPLBall 1 (D ∩ C))
    (hrends : Disjoint D (r '' stdSimplexBoundary 1))
    (hsends : Disjoint D (s '' stdSimplexBoundary 1))
    (hfinite : (A ∩ C).Finite) (hpair : D ∩ (A ∩ C) = {p, q})
    (hp : HasPLCurveCrossingOnAt univ A C p)
    (hq : HasPLCurveCrossingOnAt univ A C q) :
    ∃ (Q : Set Plane) (α β : ℝ → Plane),
      IsPLBall 2 Q ∧ D ⊆ interior Q ∧ Q ⊆ U ∧
      IsPLHomeomorphOn α (Icc 0 1) (A ∩ Q) ∧
      IsPLHomeomorphOn β (Icc 0 1) (C ∩ Q) ∧
      Schoenflies.IsCrosscut (frontier Q) (A ∩ Q) (α 0) (α 1) ∧
      Schoenflies.IsCrosscut (frontier Q) (C ∩ Q) (β 0) (β 1) ∧
      (A ∩ Q) ∩ (C ∩ Q) = {p, q} ∧ p ∈ interior Q ∧ q ∈ interior Q ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) p ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) q := by
  classical
  let V := U \ ((A ∩ C) \ {p, q})
  have hV : IsOpen V := hU.sdiff (hfinite.subset sdiff_subset).isClosed
  have hDV : D ⊆ V := by
    intro x hx
    exact ⟨hDU hx, fun hxc => hxc.2 (hpair ▸ ⟨hx, hxc.1⟩)⟩
  let T : Fin 2 → Set Plane := ![A, C]
  let t : Fin 2 → (Fin 2 → ℝ) → Plane := ![r, s]
  have ht (i : Fin 2) : IsPLHomeomorphOn (t i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (T i) := by
    fin_cases i
    · exact hr
    · exact hs
  have hDT (i : Fin 2) : IsPLBall 1 (D ∩ T i) := by
    fin_cases i
    · exact hDA
    · exact hDC
  have hte (i : Fin 2) : Disjoint D (t i '' stdSimplexBoundary 1) := by
    fin_cases i
    · exact hrends
    · exact hsends
  obtain ⟨Q, γ, hQ, hDQ, hQV, hγ⟩ :=
    hD.exists_isPLBall_neighborhood_with_crosscut_traces hV hDV T t ht hDT hte
  have hpD : p ∈ D := (hpair.symm ▸ (mem_insert p {q})).1
  have hqD : q ∈ D := (hpair.symm ▸ (mem_insert_of_mem p (mem_singleton q))).1
  have hpQ := hDQ hpD
  have hqQ := hDQ hqD
  refine ⟨Q, γ 0, γ 1, hQ, hDQ, hQV.trans sdiff_subset,
    (hγ 0).1, (hγ 1).1, (hγ 0).2, (hγ 1).2, ?_, hpQ, hqQ, ?_, ?_⟩
  · apply subset_antisymm
    · intro x hx
      by_contra hxp
      exact (hQV hx.1.2).2 ⟨⟨hx.1.1, hx.2.1⟩, hxp⟩
    · intro x hx
      have hxp := hpair.symm ▸ hx
      exact ⟨⟨hxp.2.1, interior_subset (hDQ hxp.1)⟩,
        hxp.2.2, interior_subset (hDQ hxp.1)⟩
  · refine hp.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_ ?_
    · filter_upwards [isOpen_interior.mem_nhds hpQ] with x hx
      exact ⟨fun h => ⟨h, interior_subset hx⟩, And.left⟩
    · filter_upwards [isOpen_interior.mem_nhds hpQ] with x hx
      exact ⟨fun h => ⟨h, interior_subset hx⟩, And.left⟩
  · refine hq.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_ ?_
    · filter_upwards [isOpen_interior.mem_nhds hqQ] with x hx
      exact ⟨fun h => ⟨h, interior_subset hx⟩, And.left⟩
    · filter_upwards [isOpen_interior.mem_nhds hqQ] with x hx
      exact ⟨fun h => ⟨h, interior_subset hx⟩, And.left⟩

theorem HasPLCurveCrossingOnAt.fst_openPartialHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {S A C : Set E} {x : E}
    (e : OpenPartialHomeomorph E (Plane × ℝ))
    (hei : IsPiecewiseAffineOn e.symm e.target) (hx : x ∈ e.source)
    (hxz : (e x).2 = 0) (hcross : HasPLCurveCrossingOnAt S A C x)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hAs : A ⊆ e.source) (hCs : C ⊆ e.source)
    (hAz : ∀ y ∈ A, (e y).2 = 0) (hCz : ∀ y ∈ C, (e y).2 = 0) :
    HasPLCurveCrossingOnAt univ ((fun y => (e y).1) '' A)
      ((fun y => (e y).1) '' C) (e x).1 := by
  let S' := e '' (S ∩ e.source)
  have hmem (T : Set E) : ∀ᶠ z in 𝓝 (e x),
      z ∈ e '' (T ∩ e.source) ↔ e.symm z ∈ T := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    constructor
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      rwa [e.left_inv hys]
    · intro hzt
      exact ⟨e.symm z, ⟨hzt, e.map_target hz⟩, e.right_inv hz⟩
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (Plane × ℝ) := by
    simpa using hdim
  have hcross' : HasPLCurveCrossingOnAt S' (e '' A) (e '' C) (e x) := by
    refine HasPLCurveCrossingOnAt.of_openPartialHomeomorph_of_finrank_eq hdim'
      e.symm hei (e.map_source hx) (e.left_inv hx ▸ hcross) (hmem S) ?_ ?_
    · simpa only [inter_eq_left.mpr hAs] using hmem A
    · simpa only [inter_eq_left.mpr hCs] using hmem C
  let ι : Plane →ₗ[ℝ] (Plane × ℝ) := LinearMap.inl ℝ Plane ℝ
  have hι : Function.Injective ι := fun _ _ h => congrArg Prod.fst h
  have hrange (z : Plane × ℝ) : z ∈ LinearMap.range ι ↔ z.2 = 0 := by
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hz
      exact ⟨z.1, Prod.ext rfl hz.symm⟩
  have hplane : ∀ᶠ z in 𝓝 (e x), z ∈ S' ↔ z ∈ LinearMap.range ι := by
    filter_upwards [hmem S, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt
    rw [hz, hrange, hS (e.symm z) (e.map_target hzt), e.right_inv hzt]
  have hix : ι (e x).1 = e x := Prod.ext rfl hxz.symm
  have hpre (T : Set E) (hTz : ∀ y ∈ T, (e y).2 = 0) :
      ι ⁻¹' (e '' T) = (fun y => (e y).1) '' T := by
    ext z
    constructor
    · rintro ⟨y, hy, hyz⟩
      exact ⟨y, hy, congrArg Prod.fst hyz⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, Prod.ext rfl (hTz y hy)⟩
  have hresult := (hix.symm ▸ hcross').preimage_linearMap ι hι
    (by simp) (hix.symm ▸ hplane)
  simpa only [hpre A hAz, hpre C hCz] using hresult

end DifferentialGeometry.Topology.PiecewiseLinear
