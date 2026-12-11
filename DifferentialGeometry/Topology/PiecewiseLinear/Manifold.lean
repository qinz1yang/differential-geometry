/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import DifferentialGeometry.Topology.PiecewiseLinear.Groupoid
public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn

@[expose] public section

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

def piecewiseAffineProperty (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) → Set (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → Prop :=
  fun g t y => IsPiecewiseAffineWithinAt g t y

variable {n m : ℕ}

theorem piecewiseAffineProperty_id (y : EuclideanSpace ℝ (Fin n)) :
    piecewiseAffineProperty n n id univ y :=
  isPiecewiseAffineOn_id isOpen_univ y (mem_univ y)

theorem piecewiseAffineProperty_localInvariantProp :
    (plGroupoid n).LocalInvariantProp (plGroupoid m) (piecewiseAffineProperty n m) where
  is_local hu hx :=
    ⟨fun h => IsPiecewiseAffineWithinAt.inter_of_mem_nhds h (hu.mem_nhds hx),
      fun h => IsPiecewiseAffineWithinAt.of_inter_of_mem_nhds h (hu.mem_nhds hx)⟩
  right_invariance' := by
    intro s x f e he hx hf
    have hsymm : IsPiecewiseAffineWithinAt e.symm e.target (e x) :=
      (mem_plGroupoid_iff.mp he).2 (e x) (e.map_source hx)
    have hf' : IsPiecewiseAffineWithinAt f s (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hf
    have hcomp := hf'.comp hsymm
    rw [inter_comm] at hcomp
    exact hcomp.of_inter_of_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
  congr_of_forall := by
    intro s x f g hfg _ hf
    exact IsPiecewiseAffineWithinAt.congr hf fun y hy => (hfg y hy).symm
  left_invariance' := by
    intro s x f e' he' hs hx hf
    have he'' : IsPiecewiseAffineWithinAt e' e'.source (f x) :=
      (mem_plGroupoid_iff.mp he').1 (f x) hx
    have hcomp := he''.comp hf
    rw [inter_eq_left.mpr hs] at hcomp
    exact hcomp

variable (n m) {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

def IsPLWithinAt (f : M → N) (s : Set M) (x : M) : Prop :=
  ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty n m) f s x

def IsPLAt (f : M → N) (x : M) : Prop :=
  ChartedSpace.LiftPropAt (piecewiseAffineProperty n m) f x

def IsPLOn (f : M → N) (s : Set M) : Prop :=
  ChartedSpace.LiftPropOn (piecewiseAffineProperty n m) f s

def IsPL (f : M → N) : Prop :=
  ChartedSpace.LiftProp (piecewiseAffineProperty n m) f

variable {n m}

theorem isPL_id : IsPL n n (id : M → M) :=
  piecewiseAffineProperty_localInvariantProp.liftProp_id piecewiseAffineProperty_id

theorem isPLOn_chart [HasGroupoid M (plGroupoid n)] (x : M) :
    IsPLOn n n (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source :=
  piecewiseAffineProperty_localInvariantProp.liftPropOn_chart piecewiseAffineProperty_id

theorem isPLOn_chart_symm [HasGroupoid M (plGroupoid n)] (x : M) :
    IsPLOn n n (chartAt (EuclideanSpace ℝ (Fin n)) x).symm
      (chartAt (EuclideanSpace ℝ (Fin n)) x).target :=
  piecewiseAffineProperty_localInvariantProp.liftPropOn_chart_symm piecewiseAffineProperty_id

theorem isPLWithinAt_iff_of_mem_maximalAtlas
    {f : M → N} {s : Set M} {x : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ (plGroupoid n).maximalAtlas M) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))}
    (he' : e' ∈ (plGroupoid m).maximalAtlas N) (hfx : f x ∈ e'.source) :
    IsPLWithinAt n m f s x ↔
      ContinuousWithinAt f s x ∧
        IsPiecewiseAffineWithinAt (e' ∘ f ∘ e.symm) (e.symm ⁻¹' s) (e x) :=
  piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_indep_chart he hx he' hfx

theorem isPLAt_iff_of_mem_maximalAtlas
    {f : M → N} {x : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ (plGroupoid n).maximalAtlas M) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))}
    (he' : e' ∈ (plGroupoid m).maximalAtlas N) (hfx : f x ∈ e'.source) :
    IsPLAt n m f x ↔
      ContinuousAt f x ∧ IsPiecewiseAffineWithinAt (e' ∘ f ∘ e.symm) univ (e x) := by
  have h := isPLWithinAt_iff_of_mem_maximalAtlas (s := univ) he hx he' hfx
  rw [continuousWithinAt_univ, preimage_univ] at h
  exact h

theorem isPL_symm_of_homeomorph [HasGroupoid M (plGroupoid n)] {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [HasGroupoid P (plGroupoid n)]
    {f : M ≃ₜ P} (hf : IsPL n n f) : IsPL n n f.symm := by
  intro y
  set x := f.symm y with hx_def
  have hfx : f x = y := f.apply_symm_apply y
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) y with he'_def
  have hmax₁ : e ∈ (plGroupoid n).maximalAtlas M :=
    StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x
  have hmax₂ : e' ∈ (plGroupoid n).maximalAtlas P :=
    StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) y
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hye : y ∈ e'.source := mem_chart_source _ y
  let F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    e.symm ≫ₕ f.toOpenPartialHomeomorph ≫ₕ e'
  have hFsrc : ∀ z, z ∈ F.source ↔ z ∈ e.target ∧ f (e.symm z) ∈ e'.source := by
    intro z
    constructor
    · rintro ⟨hz, -, hz'⟩
      exact ⟨hz, hz'⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, trivial, hz'⟩
  have hF : IsPiecewiseAffineOn F F.source := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := (hFsrc z).mp hz
    have hz1' : e.symm z ∈ e.source := e.map_target hz1
    obtain ⟨-, hPA⟩ := (isPLAt_iff_of_mem_maximalAtlas hmax₁ hz1' hmax₂ hz2).mp (hf (e.symm z))
    rw [e.right_inv hz1] at hPA
    have hPA' := hPA.inter_of_mem_nhds (F.open_source.mem_nhds hz)
    rw [univ_inter] at hPA'
    exact hPA'.congr fun _ _ => rfl
  have hFsymm : IsPiecewiseAffineOn F.symm F.target := hF.symm
  have hyF : e' y ∈ F.target := by
    have hxF : e x ∈ F.source := (hFsrc (e x)).mpr ⟨e.map_source hxe, by
      rw [e.left_inv hxe, hfx]
      exact hye⟩
    have hFx : F (e x) = e' y := by
      change e' (f (e.symm (e x))) = e' y
      rw [e.left_inv hxe, hfx]
    rw [← hFx]
    exact F.map_source hxF
  change IsPLAt n n f.symm y
  rw [isPLAt_iff_of_mem_maximalAtlas (f := ⇑f.symm) hmax₂ hye hmax₁ hxe]
  refine ⟨f.symm.continuous.continuousAt, ?_⟩
  have hPA := (hFsymm (e' y) hyF).congr (g := e ∘ f.symm ∘ e'.symm) fun _ _ => rfl
  have hPA' : IsPiecewiseAffineWithinAt (e ∘ f.symm ∘ e'.symm) (univ ∩ F.target) (e' y) := by
    rwa [univ_inter]
  exact hPA'.of_inter_of_mem_nhds (F.open_target.mem_nhds hyF)

universe u

def PLApproximationManifold (n : ℕ) : Prop :=
  ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [HasGroupoid M₁ (plGroupoid n)] [HasGroupoid M₂ (plGroupoid n)] (h : M₁ ≃ₜ M₂)
    (φ : M₁ → ℝ), Continuous φ → (∀ x, 0 < φ x) →
    ∃ f : M₁ ≃ₜ M₂, IsPL n n f ∧ ∀ x, dist (f x) (h x) < φ x

end DifferentialGeometry.Topology.PiecewiseLinear

section ChartConjugate

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isPiecewiseAffineOn_conjugateMap [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E F) (he : IsPiecewiseAffineOn e e.source)
    (hei : IsPiecewiseAffineOn e.symm e.target) {h : F → F}
    (hh : IsPiecewiseAffineOn h e.target) (hmap : MapsTo h e.target e.target)
    {C : Set F} (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) :
    IsPiecewiseAffineOn (e.conjugateMap h) univ := by
  have hhe : IsPiecewiseAffineOn (h ∘ e) e.source := by
    have hc := hh.comp he
    have hdom : e.source ∩ e ⁻¹' e.target = e.source :=
      inter_eq_left.mpr (fun x hx => e.map_source hx)
    rwa [hdom] at hc
  have heh : IsPiecewiseAffineOn (e.symm ∘ h ∘ e) e.source := by
    have hc := hei.comp hhe
    have hdom : e.source ∩ (h ∘ e) ⁻¹' e.target = e.source :=
      inter_eq_left.mpr (fun x hx => hmap (e.map_source hx))
    rw [hdom] at hc
    exact hc
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  apply isPiecewiseAffineOn_of_locally
  intro x _
  by_cases hx : x ∈ e.source
  · refine ⟨e.source, e.open_source, hx, ?_⟩
    rw [univ_inter]
    exact heh.congr (fun z hz => e.conjugateMap_of_mem h hz)
  · have hxC : x ∉ e.symm '' C := by
      rintro ⟨y, hy, rfl⟩
      exact hx (e.map_target (hCt hy))
    refine ⟨(e.symm '' C)ᶜ, hclosed.isOpen_compl, hxC, ?_⟩
    rw [univ_inter]
    exact (isPiecewiseAffineOn_id hclosed.isOpen_compl).congr (e.conjugateMap_eqOn_compl hfix)

theorem isPLHomeomorphOn_conjugateHomeomorph [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) (he : IsPiecewiseAffineOn e e.source)
    (h : E ≃ₜ E) (hh : IsPiecewiseAffineOn h univ)
    {C : Set E} (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) :
    IsPLHomeomorphOn (e.conjugateHomeomorph h hC hCt hfix) univ univ := by
  have hmap : MapsTo h e.target e.target := by
    intro y hy
    by_contra hnot
    have hyC : h y ∉ C := fun hhy => hnot (hCt hhy)
    have heq : h y = y := h.injective (hfix hyC)
    exact hnot (by rwa [heq])
  have hpl : IsPiecewiseAffineOn (e.conjugateMap h) univ :=
    isPiecewiseAffineOn_conjugateMap e he he.symm
      (hh.mono e.open_target (subset_univ _)) hmap hC hCt hfix
  exact isPLHomeomorphOn_openPartialHomeomorph
    (e.conjugateHomeomorph h hC hCt hfix).toOpenPartialHomeomorph hpl

theorem isPL_conjugateHomeomorph {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ (plGroupoid n).maximalAtlas X)
    (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hh : IsPiecewiseAffineOn h univ) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) :
    IsPL n n (e.conjugateHomeomorph h hC hCt hfix) := by
  let g := e.conjugateHomeomorph h hC hCt hfix
  have hmap : MapsTo h e.target e.target := by
    intro y hy
    by_contra hnot
    have hyC : h y ∉ C := fun hhy => hnot (hCt hhy)
    have heq : h y = y := h.injective (hfix hyC)
    exact hnot (by rwa [heq])
  have hgsource : MapsTo g e.source e.source := by
    intro x hx
    rw [show g x = e.conjugateMap h x from rfl, e.conjugateMap_of_mem h hx]
    exact e.map_target (hmap (e.map_source hx))
  have hcoord : EqOn (e ∘ g ∘ e.symm) h e.target := by
    intro z hz
    change e (g (e.symm z)) = h z
    rw [show g (e.symm z) = e.conjugateMap h (e.symm z) from rfl,
      e.conjugateMap_of_mem h (e.map_target hz), e.right_inv hz, e.right_inv (hmap hz)]
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  intro x
  by_cases hx : x ∈ e.source
  · apply (isPLAt_iff_of_mem_maximalAtlas he hx he (hgsource hx)).mpr
    refine ⟨g.continuous.continuousAt, ?_⟩
    have hneigh : e.target ∈ 𝓝 (e x) := e.open_target.mem_nhds (e.map_source hx)
    have hlocal := (hh (e x) (mem_univ _)).inter_of_mem_nhds hneigh
    exact (hlocal.congr (fun z hz => hcoord hz.2)).of_inter_of_mem_nhds hneigh
  · have hxC : x ∉ e.symm '' C := by
      rintro ⟨y, hy, rfl⟩
      exact hx (e.map_target (hCt hy))
    apply piecewiseAffineProperty_localInvariantProp.liftPropAt_congr_of_eventuallyEq
      (isPL_id (M := X) x)
    filter_upwards [hclosed.isOpen_compl.mem_nhds hxC] with z hz
    exact e.conjugateMap_eqOn_compl hfix hz

end DifferentialGeometry.Topology.PiecewiseLinear

end ChartConjugate

section PieceMap

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPieceIn.isPLOn_comp {Y : Set X} (T : PLPieceIn E n X Y)
    {f : EuclideanSpace ℝ (Fin m) → E} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hf : IsPiecewiseAffineOn f P) (hmap : MapsTo f P T.complex.space) :
    IsPLOn m n (T.map ∘ f) P := by
  have hcont := T.continuousOn.comp hf.continuousOn hmap
  intro x hx
  apply (StructureGroupoid.liftPropWithinAt_self_source).mpr
  refine ⟨hcont x hx, ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (T.map (f x))
  have hfx : f x ∈ T.complex.space ∩ T.map ⁻¹' e.source :=
    ⟨hmap hx, mem_chart_source _ _⟩
  have hpl := (T.isPiecewiseAffineOn_chart e (chart_mem_atlas _ _) (f x) hfx).comp (hf x hx)
  have hnhds : P ∩ f ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source) ∈ 𝓝[P] x := by
    have hevent := (hcont x hx).preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [self_mem_nhdsWithin, hevent] with y hy hye
    exact ⟨hy, hmap hy, hye⟩
  have hfilter : 𝓝[P] x = 𝓝[P ∩ f ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source)] x := by
    rw [← nhdsWithin_inter_of_mem' hnhds, inter_eq_right.mpr inter_subset_left]
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hpl
  refine ⟨ι, hι, C, A, fun i =>
    ⟨(hC i).1, (hC i).2.1.trans inter_subset_left, (hC i).2.2⟩, ?_⟩
  rwa [hfilter]

end DifferentialGeometry.Topology.PiecewiseLinear

end PieceMap

section PieceTransition

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem PLPieceIn.isPiecewiseAffineOn_invFunOn_comp {Y : Set X} (T : PLPieceIn E n X Y)
    {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → X}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hf : IsPLOn m n f S) :
    IsPiecewiseAffineOn (Function.invFunOn T.map T.complex.space ∘ f) (S ∩ f ⁻¹' Y) := by
  intro x hx
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X := chart_mem_atlas _ _
  have hxe : f x ∈ e.source := mem_chart_source _ _
  have h₁ := (hf x hx.1).prop
  change IsPiecewiseAffineWithinAt (e ∘ f) S x at h₁
  have h₂ := T.isPiecewiseAffineOn_chart_symm e he (e (f x))
    ⟨e.map_source hxe, by
      change e.symm (e (f x)) ∈ Y
      rw [e.left_inv hxe]
      exact hx.2⟩
  have hcomp := h₂.comp (f := e ∘ f) (x := x) h₁
  have hfcont : ContinuousOn f S := fun z hz => (hf z hz).continuousWithinAt
  obtain ⟨O, hO, hpre⟩ := continuousOn_iff'.mp hfcont e.source e.open_source
  have hxO : x ∈ O := (hpre ▸ (show x ∈ f ⁻¹' e.source ∩ S from ⟨hxe, hx.1⟩)).1
  have hlocal := hcomp.inter_of_mem_nhds (hO.mem_nhds hxO)
  have hdomain :
      (S ∩ (e ∘ f) ⁻¹' (e.target ∩ e.symm ⁻¹' Y)) ∩ O = (S ∩ f ⁻¹' Y) ∩ O := by
    ext z
    constructor
    · rintro ⟨⟨hzS, hztarget, hzY⟩, hzO⟩
      have hzsource : f z ∈ e.source := by
        have hz : z ∈ f ⁻¹' e.source ∩ S := by
          rw [hpre]
          exact ⟨hzO, hzS⟩
        exact hz.1
      refine ⟨⟨hzS, ?_⟩, hzO⟩
      change e.symm (e (f z)) ∈ Y at hzY
      change f z ∈ Y
      simpa only [e.left_inv hzsource] using hzY
    · rintro ⟨⟨hzS, hzY⟩, hzO⟩
      have hzsource : f z ∈ e.source := by
        have hz : z ∈ f ⁻¹' e.source ∩ S := by
          rw [hpre]
          exact ⟨hzO, hzS⟩
        exact hz.1
      refine ⟨⟨hzS, e.map_source hzsource, ?_⟩, hzO⟩
      change f z ∈ Y at hzY
      change e.symm (e (f z)) ∈ Y
      simpa only [e.left_inv hzsource] using hzY
  rw [hdomain] at hlocal
  apply (hlocal.congr fun z hz => ?_).of_inter_of_mem_nhds (hO.mem_nhds hxO)
  have hzsource : f z ∈ e.source := by
    have hz' : z ∈ f ⁻¹' e.source ∩ S := by
      rw [hpre]
      exact ⟨hz.2, hz.1.1⟩
    exact hz'.1
  simp only [Function.comp_apply, e.left_inv hzsource]

omit [FiniteDimensional ℝ F] in
theorem PLPieceIn.isPiecewiseAffineOn_transition_of_subset {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁)
    (T₂ : PLPieceIn F n X Y₂) (hY : Y₁ ⊆ Y₂) :
    IsPiecewiseAffineOn (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map)
      T₁.complex.space := by
  intro x hx
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (T₁.map x)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X := chart_mem_atlas _ _
  have hxe : T₁.map x ∈ e.source := mem_chart_source _ _
  have h₁ := T₁.isPiecewiseAffineOn_chart e he x ⟨hx, hxe⟩
  have h₂ := T₂.isPiecewiseAffineOn_chart_symm e he (e (T₁.map x))
    ⟨e.map_source hxe, by
      change e.symm (e (T₁.map x)) ∈ Y₂
      rw [e.left_inv hxe]
      exact hY (T₁.bijOn.mapsTo hx)⟩
  have h := h₂.comp (f := e ∘ T₁.map) (x := x) h₁
  have hsub : T₁.complex.space ∩ T₁.map ⁻¹' e.source ⊆
      (e ∘ T₁.map) ⁻¹' (e.target ∩ e.symm ⁻¹' Y₂) := by
    intro z hz
    refine ⟨e.map_source hz.2, ?_⟩
    change e.symm (e (T₁.map z)) ∈ Y₂
    rw [e.left_inv hz.2]
    exact hY (T₁.bijOn.mapsTo hz.1)
  rw [inter_eq_left.mpr hsub] at h
  have hlocal : IsPiecewiseAffineWithinAt
      (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map)
      (T₁.complex.space ∩ T₁.map ⁻¹' e.source) x := h.congr fun z hz => by
    simp only [Function.comp_apply]
    rw [e.left_inv hz.2]
  obtain ⟨O, hO, hpre⟩ := continuousOn_iff'.mp T₁.continuousOn e.source e.open_source
  have hset : T₁.complex.space ∩ T₁.map ⁻¹' e.source = T₁.complex.space ∩ O := by
    rw [inter_comm, hpre, inter_comm]
  have hxO : x ∈ O := (hpre ▸ (show x ∈ T₁.map ⁻¹' e.source ∩ T₁.complex.space from
    ⟨hxe, hx⟩)).1
  rw [hset] at hlocal
  exact hlocal.of_inter_of_mem_nhds (hO.mem_nhds hxO)

omit [FiniteDimensional ℝ F] in
theorem PLPieceIn.isPiecewiseAffineOn_transition {Y : Set X} (T₁ : PLPieceIn E n X Y)
    (T₂ : PLPieceIn F n X Y) :
    IsPiecewiseAffineOn (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map)
      T₁.complex.space := T₁.isPiecewiseAffineOn_transition_of_subset T₂ Subset.rfl

theorem PLPieceIn.isPLHomeomorphOn_transition_of_subset {Y₁ Y₂ : Set X}
    (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂) (hY : Y₁ ⊆ Y₂) :
    IsPLHomeomorphOn (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map)
      T₁.complex.space (T₂.complex.space ∩ T₂.map ⁻¹' Y₁) := by
  let g := Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map
  have hgK : MapsTo g T₁.complex.space T₂.complex.space := fun _ hx =>
    T₂.bijOn.surjOn.mapsTo_invFunOn (hY (T₁.bijOn.mapsTo hx))
  have hcancel : ∀ x ∈ T₁.complex.space, T₂.map (g x) = T₁.map x := fun _ hx =>
    T₂.bijOn.invOn_invFunOn.2 (hY (T₁.bijOn.mapsTo hx))
  have hbij : BijOn g T₁.complex.space (T₂.complex.space ∩ T₂.map ⁻¹' Y₁) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨hgK hx, ?_⟩
      change T₂.map (g x) ∈ Y₁
      rw [hcancel x hx]
      exact T₁.bijOn.mapsTo hx
    · intro x hx y hy hxy
      apply T₁.bijOn.injOn hx hy
      exact (hcancel x hx).symm.trans ((congrArg T₂.map hxy).trans (hcancel y hy))
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := T₁.bijOn.surjOn hy.2
      refine ⟨x, hx, ?_⟩
      change Function.invFunOn T₂.map T₂.complex.space (T₁.map x) = y
      rw [hxy, T₂.bijOn.invOn_invFunOn.1 hy.1]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn T₁.isPolyhedron_space
    (T₁.isPiecewiseAffineOn_transition_of_subset T₂ hY) hbij

theorem PLPieceIn.isPLHomeomorphOn_transition {Y : Set X} (T₁ : PLPieceIn E n X Y)
    (T₂ : PLPieceIn F n X Y) :
    IsPLHomeomorphOn (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map)
      T₁.complex.space T₂.complex.space := by
  have h₂ : BijOn (Function.invFunOn T₂.map T₂.complex.space) Y T₂.complex.space :=
    T₂.bijOn.invOn_invFunOn.symm.bijOn T₂.bijOn.surjOn.mapsTo_invFunOn T₂.bijOn.mapsTo
  have hbij := h₂.comp T₁.bijOn
  refine ⟨hbij, T₁.isPiecewiseAffineOn_transition T₂, ?_⟩
  refine (T₂.isPiecewiseAffineOn_transition T₁).congr fun z hz => ?_
  have h₁ : Function.invFunOn
      (Function.invFunOn T₂.map T₂.complex.space ∘ T₁.map) T₁.complex.space z ∈
      T₁.complex.space := hbij.surjOn.mapsTo_invFunOn hz
  have h₃ : Function.invFunOn T₁.map T₁.complex.space (T₂.map z) ∈ T₁.complex.space :=
    T₁.bijOn.surjOn.mapsTo_invFunOn (T₂.bijOn.mapsTo hz)
  apply hbij.injOn h₁ h₃
  rw [hbij.invOn_invFunOn.2 hz]
  change z = Function.invFunOn T₂.map T₂.complex.space
    (T₁.map (Function.invFunOn T₁.map T₁.complex.space (T₂.map z)))
  rw [T₁.bijOn.invOn_invFunOn.2 (T₂.bijOn.mapsTo hz), T₂.bijOn.invOn_invFunOn.1 hz]

theorem IsPolyhedralBall.isPLBall_of_piece {m : ℕ} {P : Set X}
    (hB : IsPolyhedralBall (n := n) m P) (T : PLPiece n X P) :
    IsPLBall m T.piece.complex.space := by
  obtain ⟨T₀, hT₀⟩ := hB
  exact hT₀.of_isPLHomeomorphOn (T₀.piece.isPLHomeomorphOn_transition T.piece)

theorem IsPolyhedralSphere.isPLSphere_of_piece {m : ℕ} {P : Set X}
    (hS : IsPolyhedralSphere (n := n) m P) (T : PLPiece n X P) :
    IsPLSphere m T.piece.complex.space := by
  obtain ⟨T₀, hT₀⟩ := hS
  exact hT₀.of_isPLHomeomorphOn (T₀.piece.isPLHomeomorphOn_transition T.piece)

theorem isPolyhedralBall_of_pieceIn {m : ℕ} {P : Set X} (T : PLPieceIn E n X P)
    (hT : IsPLBall m T.complex.space) : IsPolyhedralBall (n := n) m P := by
  obtain ⟨T'⟩ := T.exists_pLPiece
  exact ⟨T', hT.of_isPLHomeomorphOn (T.isPLHomeomorphOn_transition T'.piece)⟩

theorem isPolyhedralSphere_of_pieceIn {m : ℕ} {P : Set X} (T : PLPieceIn E n X P)
    (hT : IsPLSphere m T.complex.space) : IsPolyhedralSphere (n := n) m P := by
  obtain ⟨T'⟩ := T.exists_pLPiece
  exact ⟨T', hT.of_isPLHomeomorphOn (T.isPLHomeomorphOn_transition T'.piece)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end PieceTransition
