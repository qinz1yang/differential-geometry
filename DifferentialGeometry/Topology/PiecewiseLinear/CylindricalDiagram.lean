/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PrismDiskPair
public import DifferentialGeometry.Topology.PiecewiseLinear.BallIntersectionBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure IsCylindricalDiagram (f : E × ℝ → F) (P : Set E) (S : Set F) : Prop where
  isPiecewiseAffineOn : IsPiecewiseAffineOn f (P ×ˢ Icc 0 1)
  image_eq : f '' (P ×ˢ Icc 0 1) = S
  image_top_eq_bottom : f '' (P ×ˢ {1}) = f '' (P ×ˢ {0})
  eq_or_endpoints : ∀ x ∈ P ×ˢ Icc 0 1, ∀ y ∈ P ×ˢ Icc 0 1, f x = f y →
    x = y ∨ (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0)

open Classical in
theorem isCylindricalDiagram_piecewise [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolyhedron P) {A B D₀ D₁ : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc 0 (1 / 2)) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (1 / 2) 1) B)
    (hf₀ : f '' (P ×ˢ {0}) = D₀) (hg₁ : g '' (P ×ˢ {1}) = D₀)
    (hfm : f '' (P ×ˢ {1 / 2}) = D₁)
    (hfg : EqOn f g (P ×ˢ {1 / 2})) (hinter : A ∩ B = D₀ ∪ D₁) :
    IsCylindricalDiagram ((P ×ˢ Icc 0 (1 / 2)).piecewise f g) P (A ∪ B) := by
  classical
  let Q₀ := P ×ˢ Icc (0 : ℝ) (1 / 2)
  let Q₁ := P ×ˢ Icc (1 / 2 : ℝ) 1
  let φ := Q₀.piecewise f g
  have hcover : Q₀ ∪ Q₁ = P ×ˢ Icc 0 1 := by
    ext x
    simp only [Q₀, Q₁, mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (⟨hx, h0, hm⟩ | ⟨hx, hm, h1⟩)
      · exact ⟨hx, h0, by linarith⟩
      · exact ⟨hx, by linarith, h1⟩
    · rintro ⟨hx, h0, h1⟩
      by_cases hm : x.2 ≤ 1 / 2
      · exact Or.inl ⟨hx, h0, hm⟩
      · exact Or.inr ⟨hx, by linarith, h1⟩
  have hφf : EqOn φ f Q₀ := Q₀.piecewise_eqOn f g
  have hφg : EqOn φ g Q₁ := by
    intro x hx
    by_cases hx₀ : x ∈ Q₀
    · exact (hφf hx₀).trans (hfg ⟨hx.1, le_antisymm hx₀.2.2 hx.2.1⟩)
    · exact Q₀.piecewise_eq_of_notMem f g hx₀
  have hzero : P ×ˢ {0} ⊆ Q₀ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hone : P ×ˢ {1} ⊆ Q₁ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hmid₀ : P ×ˢ {1 / 2} ⊆ Q₀ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hmid₁ : P ×ˢ {1 / 2} ⊆ Q₁ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hcross {x y : E × ℝ} (hx : x ∈ Q₀) (hy : y ∈ Q₁) (hxy : f x = g y) :
      x = y ∨ (x.2 = 0 ∧ y.2 = 1) := by
    have hxI : f x ∈ D₀ ∪ D₁ := hinter ▸ ⟨hf.bijOn.mapsTo hx, hxy.symm ▸ hg.bijOn.mapsTo hy⟩
    rcases hxI with hxD | hxD
    · obtain ⟨u, hu, huf⟩ := hf₀.symm ▸ hxD
      obtain ⟨v, hv, hvg⟩ := hg₁.symm ▸ hxD
      have hux := hf.bijOn.injOn (hzero hu) hx huf
      have hvy := hg.bijOn.injOn (hone hv) hy (hvg.trans hxy)
      exact Or.inr ⟨(congrArg Prod.snd hux).symm.trans hu.2,
        (congrArg Prod.snd hvy).symm.trans hv.2⟩
    · obtain ⟨z, hz, hzf⟩ := hfm.symm ▸ hxD
      have hzx := hf.bijOn.injOn (hmid₀ hz) hx hzf
      have hzy := hg.bijOn.injOn (hmid₁ hz) hy ((hfg hz).symm.trans (hzf.trans hxy))
      exact Or.inl (hzx.symm.trans hzy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcover]
    exact (hf.isPiecewiseAffineOn.congr hφf).union_of_isClosed
      (hg.isPiecewiseAffineOn.congr hφg) (hP.isClosed.prod isClosed_Icc) (hP.isClosed.prod
          isClosed_Icc)
  · rw [← hcover, image_union, hφf.image_eq, hφg.image_eq, hf.image_eq, hg.image_eq]
  · exact ((hφg.mono hone).image_eq.trans hg₁).trans ((hφf.mono hzero).image_eq.trans hf₀).symm
  · intro x hx y hy hxy
    change φ x = φ y at hxy
    rw [← hcover] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hφf hx, hφf hy] at hxy
      exact Or.inl (hf.bijOn.injOn hx hy hxy)
    · rw [hφf hx, hφg hy] at hxy
      exact (hcross hx hy hxy).imp_right Or.inl
    · rw [hφg hx, hφf hy] at hxy
      rcases hcross hy hx hxy.symm with heq | hend
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hend.2, hend.1⟩)
    · rw [hφg hx, hφg hy] at hxy
      exact Or.inl (hg.bijOn.injOn hx hy hxy)

open Classical in
theorem exists_cylindricalDiagram_of_ball_pair
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsPLBall 2 P)
    (K L : Geometry.SimplicialComplex ℝ F) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 3 K.space) (hL : IsPLBall 3 L.space)
    {D₀ D₁ : Set F} (hD₁ : IsPLBall 2 D₁) (hdis : Disjoint D₀ D₁)
    (hD₀K : D₀ ⊆ (boundaryComplex 3 K).space) (hD₁K : D₁ ⊆ (boundaryComplex 3 K).space)
    (hD₀L : D₀ ⊆ (boundaryComplex 3 L).space) (hD₁L : D₁ ⊆ (boundaryComplex 3 L).space)
    (hinter : K.space ∩ L.space = D₀ ∪ D₁)
    {g₀ : E → F} (hg₀ : IsPLHomeomorphOn g₀ P D₀) :
    ∃ φ : E × ℝ → F, IsCylindricalDiagram φ P (K.space ∪ L.space) ∧
      ∀ x ∈ P, φ (x, 0) = g₀ x := by
  let _ : DecidableEq F := Classical.decEq _
  obtain ⟨f, hf, hf₀, hfm⟩ := exists_isPLHomeomorphOn_prism_map_ends hP
    (by norm_num : (0 : ℝ) < 1 / 2) K hK hD₀K hD₁ hD₁K hdis hg₀
  have hmidpoly : IsPolyhedron (P ×ˢ {(1 / 2 : ℝ)}) :=
    (hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2))).isPolyhedron
  have hfmid : IsPLHomeomorphOn f (P ×ˢ {1 / 2}) D₁ := by
    have h := hf.restrict hmidpoly (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩)
    rwa [hfm] at h
  let g₁ : E → F := fun x => f (x, 1 / 2)
  have hg₁ : IsPLHomeomorphOn g₁ P D₁ :=
    (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2)).trans hfmid
  obtain ⟨g, hg, hgm, hg₁⟩ := exists_isPLHomeomorphOn_prism_map_ends hP
    (by norm_num : (1 / 2 : ℝ) < 1) L hL hD₁L (hP.of_isPLHomeomorphOn hg₀) hD₀L hdis.symm hg₁
  have hfzero : f '' (P ×ˢ {0}) = D₀ := by
    have heq : EqOn (f ∘ fun x : E => (x, (0 : ℝ))) g₀ P := hf₀
    rw [← (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0).image_eq, image_image]
    exact heq.image_eq.trans hg₀.image_eq
  have hfg : EqOn f g (P ×ˢ {1 / 2}) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = 1 / 2 at ht
    subst t
    exact (hgm x hx).symm
  refine ⟨(P ×ˢ Icc 0 (1 / 2)).piecewise f g,
    isCylindricalDiagram_piecewise hP.isPolyhedron hf hg hfzero hg₁ hfm hfg hinter, ?_⟩
  intro x hx
  rw [piecewise_eq_of_mem _ _ _ (show (x, (0 : ℝ)) ∈ P ×ˢ Icc 0 (1 / 2) from ⟨hx, by norm_num⟩)]
  exact hf₀ x hx

end DifferentialGeometry.Topology.PiecewiseLinear

section CapPreservingCylinderUntwisting

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.precomp_preserving_caps [FiniteDimensional ℝ E]
    {g : E × ℝ → F} {P : Set E} {S : Set F} (hg : IsCylindricalDiagram g P S)
    {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hcap : ∀ a ∈ ({0, 1} : Set ℝ), H '' (P ×ˢ {a}) = P ×ˢ {a}) :
    IsCylindricalDiagram (g ∘ H) P S := by
  have hlevel (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) {x : E × ℝ}
      (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) (hxa : (H x).2 = a) : x.2 = a := by
    have hmem : H x ∈ P ×ˢ {a} := ⟨(hH.bijOn.mapsTo hx).1, hxa⟩
    obtain ⟨z, hz, heq⟩ := (hcap a ha).symm.subset hmem
    have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
    have hzI : z ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.symm ▸ haI⟩
    exact (congrArg Prod.snd (hH.bijOn.injOn hx hzI heq.symm)).trans hz.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hg.isPiecewiseAffineOn.comp hH.isPiecewiseAffineOn
    rwa [inter_eq_left.mpr (show P ×ˢ Icc (0 : ℝ) 1 ⊆ H ⁻¹' (P ×ˢ Icc 0 1) from
      hH.bijOn.mapsTo)] at h
  · rw [image_comp, hH.image_eq, hg.image_eq]
  · rw [image_comp, image_comp, hcap 0 (by simp), hcap 1 (by simp)]
    exact hg.image_top_eq_bottom
  · intro x hx y hy hxy
    rcases hg.eq_or_endpoints (H x) (hH.bijOn.mapsTo hx) (H y) (hH.bijOn.mapsTo hy) hxy
      with heq | hends | hends
    · exact Or.inl (hH.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl
        ⟨hlevel 0 (by simp) hx hends.1, hlevel 1 (by simp) hy hends.2⟩)
    · exact Or.inr (Or.inr
        ⟨hlevel 1 (by simp) hx hends.1, hlevel 0 (by simp) hy hends.2⟩)

theorem IsCylindricalDiagram.untwist_with_marked_pseudoisotopy [FiniteDimensional ℝ E]
    {g : E × ℝ → F} {P : Set E} {S : Set F} (hg : IsCylindricalDiagram g P S)
    {u : E → E} (hu : IsPLHomeomorphOn u P P)
    (hends : ∀ x ∈ P, g (x, 0) = g (u x, 1)) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hzero : ∀ x ∈ P, H (x, 0) = (x, 0))
    (hone : ∀ x ∈ P, H (x, 1) = (u x, 1)) :
    IsCylindricalDiagram (g ∘ H) P S ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = (g ∘ H) (x, 1)) ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = g (x, 0)) ∧
      ∀ X : Set E, H '' (X ×ˢ Icc (0 : ℝ) 1) = X ×ˢ Icc (0 : ℝ) 1 →
        (g ∘ H) '' (X ×ˢ Icc (0 : ℝ) 1) = g '' (X ×ˢ Icc (0 : ℝ) 1) := by
  have hcap : ∀ a ∈ ({0, 1} : Set ℝ), H '' (P ×ˢ {a}) = P ×ˢ {a} := by
    intro a ha
    rcases ha with rfl | rfl
    · have heq : EqOn H id (P ×ˢ ({0} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, rfl⟩
        exact hzero x hx
      exact heq.image_eq.trans (image_id _)
    · have heq : EqOn H (Prod.map u id) (P ×ˢ ({1} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, rfl⟩
        exact hone x hx
      rw [heq.image_eq, prodMap_image_prod, hu.image_eq, image_id]
  refine ⟨hg.precomp_preserving_caps hH hcap, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Function.comp_apply, hzero x hx, hone x hx, hends x hx]
  · intro x hx
    rw [Function.comp_apply, hzero x hx]
  · intro X hX
    rw [image_comp, hX]

end DifferentialGeometry.Topology.PiecewiseLinear

end CapPreservingCylinderUntwisting

section CylinderCut

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsCylindricalDiagram

variable {f : E × ℝ → F} {P : Set E} {S : Set F} (h : IsCylindricalDiagram f P S)

include h

theorem injOn_strip {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 0 < a ∨ b < 1) :
    InjOn f (P ×ˢ Icc a b) := by
  intro x hx y hy hxy
  rcases h.eq_or_endpoints x ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩
    y ⟨hy.1, ha.trans hy.2.1, hy.2.2.trans hb⟩ hxy with heq | hends | hends
  · exact heq
  · rcases hab with ha | hb
    · exfalso
      linarith [hx.2.1, hends.1]
    · exfalso
      linarith [hy.2.2, hends.2]
  · rcases hab with ha | hb
    · exfalso
      linarith [hy.2.1, hends.2]
    · exfalso
      linarith [hx.2.2, hends.1]

theorem isPLHomeomorphOn_strip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hP : IsPolyhedron P)
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 0 < a ∨ b < 1) :
    IsPLHomeomorphOn f (P ×ˢ Icc a b) (f '' (P ×ˢ Icc a b)) := by
  have hpoly := hP.prod (isHPolytope_Icc (a := a) (b := b)).isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    (h.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly
      (fun _ hx => ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩))
    (h.injOn_strip ha hb hab).bijOn_image

theorem image_strip_union {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    f '' (P ×ˢ Icc 0 a) ∪ f '' (P ×ˢ Icc a 1) = S := by
  rw [← image_union, ← h.image_eq]
  congr 1
  ext x
  simp only [mem_union, mem_prod, mem_Icc]
  constructor
  · rintro (⟨hx, h0, hxa⟩ | ⟨hx, hax, h1⟩)
    · exact ⟨hx, h0, hxa.trans ha.2⟩
    · exact ⟨hx, ha.1.trans hax, h1⟩
  · rintro ⟨hx, h0, h1⟩
    rcases le_total x.2 a with hxa | hax
    · exact Or.inl ⟨hx, h0, hxa⟩
    · exact Or.inr ⟨hx, hax, h1⟩

theorem image_strip_inter {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    f '' (P ×ˢ Icc 0 a) ∩ f '' (P ×ˢ Icc a 1) =
      f '' (P ×ˢ {0}) ∪ f '' (P ×ˢ {a}) := by
  apply Subset.antisymm
  · rintro z ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
    rcases h.eq_or_endpoints x ⟨hx.1, hx.2.1, hx.2.2.trans ha.2.le⟩
      y ⟨hy.1, ha.1.le.trans hy.2.1, hy.2.2⟩ hyx.symm with hxy | hends | hends
    · have hxya : x.2 = a := le_antisymm hx.2.2 (hxy.symm ▸ hy.2.1)
      exact Or.inr ⟨x, ⟨hx.1, hxya⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx.1, hends.1⟩, rfl⟩
    · exfalso
      linarith [hx.2.2, hends.1, ha.2]
  · intro z hz
    rcases hz with hz | ⟨x, hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨⟨x, ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, ha.1.le⟩⟩, rfl⟩, ?_⟩
      have htop : f x ∈ f '' (P ×ˢ {1}) := h.image_top_eq_bottom.symm ▸ ⟨x, hx, rfl⟩
      have hsub : P ×ˢ {(1 : ℝ)} ⊆ P ×ˢ Icc a 1 :=
        fun _ hy => ⟨hy.1, hy.2.symm ▸ ⟨ha.2.le, le_rfl⟩⟩
      exact image_mono hsub htop
    · exact ⟨⟨x, ⟨hx.1, hx.2.symm ▸ ⟨ha.1.le, le_rfl⟩⟩, rfl⟩,
        ⟨x, ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, ha.2.le⟩⟩, rfl⟩⟩

theorem disjoint_image_bottom_slice {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Disjoint (f '' (P ×ˢ {0})) (f '' (P ×ˢ {a})) := by
  apply disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy := h.injOn_strip (a := 0) (b := a) le_rfl ha.2.le (Or.inr ha.2)
    ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, ha.1.le⟩⟩
    ⟨hy.1, hy.2.symm ▸ ⟨ha.1.le, le_rfl⟩⟩ hyx.symm
  have hs := congrArg Prod.snd hxy
  exact ha.1.ne (hx.2.symm.trans (hs.trans hy.2))

end IsCylindricalDiagram

open Classical in
private theorem image_prism_ends_subset_boundaryComplex
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsPLBall 2 P) {a b : ℝ} (hab : a < b)
    (K : Geometry.SimplicialComplex ℝ F) [Finite K.faces]
    {f : E × ℝ → F} (hf : IsPLHomeomorphOn f (P ×ˢ Icc a b) K.space) :
    f '' (P ×ˢ {a}) ⊆ (boundaryComplex 3 K).space ∧
      f '' (P ×ˢ {b}) ⊆ (boundaryComplex 3 K).space := by
  let _ : DecidableEq E := Classical.decEq _
  let _ : DecidableEq F := Classical.decEq _
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 2 Q.space := hQspace.symm ▸ hP
  have hprod := isPLBall_three_prod hP (isPLBall_Icc hab)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hbd := boundaryComplex_space_prism Q hQ hab R (hQspace.symm ▸ hRspace)
  rw [hQspace] at hbd
  have hfR : IsPLHomeomorphOn f R.space K.space := hRspace.symm ▸ hf
  rw [boundaryComplex_space_of_isPLHomeomorphOn R K hR.isCombinatorialManifoldWithBoundary hfR, hbd]
  exact ⟨image_mono (fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩),
    image_mono (fun _ hx => Or.inl ⟨hx.1, Or.inr hx.2⟩)⟩

open Classical in
theorem IsCylindricalDiagram.exists_ball_pair_with_boundary
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (h : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ A B : Geometry.SimplicialComplex ℝ F,
      A.faces.Finite ∧ B.faces.Finite ∧ IsPLBall 3 A.space ∧ IsPLBall 3 B.space ∧
      A.space = f '' (P ×ˢ Icc 0 a) ∧ B.space = f '' (P ×ˢ Icc a 1) ∧
      A.space ∪ B.space = S ∧
      A.space ∩ B.space = f '' (P ×ˢ {0}) ∪ f '' (P ×ˢ {a}) ∧
      IsPLBall 2 (f '' (P ×ˢ {0})) ∧ IsPLBall 2 (f '' (P ×ˢ {a})) ∧
      Disjoint (f '' (P ×ˢ {0})) (f '' (P ×ˢ {a})) ∧
      f '' (P ×ˢ {0}) ⊆ (boundaryComplex 3 A).space ∧
      f '' (P ×ˢ {a}) ⊆ (boundaryComplex 3 A).space ∧
      f '' (P ×ˢ {0}) ⊆ (boundaryComplex 3 B).space ∧
      f '' (P ×ˢ {a}) ⊆ (boundaryComplex 3 B).space := by
  let _ : DecidableEq F := Classical.decEq _
  have hf := h.isPLHomeomorphOn_strip hP.isPolyhedron le_rfl ha.2.le (Or.inr ha.2)
  have hg := h.isPLHomeomorphOn_strip hP.isPolyhedron ha.1.le le_rfl (Or.inl ha.1)
  have hA := (isPLBall_three_prod hP (isPLBall_Icc ha.1)).of_isPLHomeomorphOn hf
  have hB := (isPLBall_three_prod hP (isPLBall_Icc ha.2)).of_isPLHomeomorphOn hg
  obtain ⟨A, hAfin, hAsp⟩ := hA.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBsp⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hPA := image_prism_ends_subset_boundaryComplex hP ha.1 A (hAsp.symm ▸ hf)
  have hPB := image_prism_ends_subset_boundaryComplex hP ha.2 B (hBsp.symm ▸ hg)
  rw [h.image_top_eq_bottom] at hPB
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : IsPLBall 2 (f '' (P ×ˢ {t})) := by
    have hPt := hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const t)
    exact hPt.of_isPLHomeomorphOn (hf.restrict hPt.isPolyhedron
      (fun _ hx => ⟨hx.1, hx.2.symm ▸ ht⟩))
  refine ⟨A, B, hAfin, hBfin, hAsp.symm ▸ hA, hBsp.symm ▸ hB, hAsp, hBsp, ?_, ?_,
    hslice 0 ⟨le_rfl, ha.1.le⟩, hslice a ⟨ha.1.le, le_rfl⟩,
    h.disjoint_image_bottom_slice ha, hPA.1, hPA.2, hPB.2, hPB.1⟩
  · rw [hAsp, hBsp]
    exact h.image_strip_union ⟨ha.1.le, ha.2.le⟩
  · rw [hAsp, hBsp]
    exact h.image_strip_inter ha

open Classical in
theorem exists_cylindricalDiagram_iff_ball_pair
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsPLBall 2 P) {S : Set F} :
    (∃ f : E × ℝ → F, IsCylindricalDiagram f P S) ↔
      ∃ (A B : Geometry.SimplicialComplex ℝ F) (D₀ D₁ : Set F),
        A.faces.Finite ∧ B.faces.Finite ∧ IsPLBall 3 A.space ∧ IsPLBall 3 B.space ∧
        IsPLBall 2 D₀ ∧ IsPLBall 2 D₁ ∧ Disjoint D₀ D₁ ∧
        A.space ∪ B.space = S ∧ A.space ∩ B.space = D₀ ∪ D₁ ∧
        D₀ ⊆ (boundaryComplex 3 A).space ∧ D₁ ⊆ (boundaryComplex 3 A).space ∧
        D₀ ⊆ (boundaryComplex 3 B).space ∧ D₁ ⊆ (boundaryComplex 3 B).space := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨A, B, hAfin, hBfin, hA, hB, _, _, hcover, hinter, hD₀, hD₁,
      hdis, hD₀A, hD₁A, hD₀B, hD₁B⟩ :=
      hf.exists_ball_pair_with_boundary hP (a := 1 / 2) (by norm_num)
    exact ⟨A, B, f '' (P ×ˢ {0}), f '' (P ×ˢ {1 / 2}), hAfin, hBfin, hA, hB,
      hD₀, hD₁, hdis, hcover, hinter, hD₀A, hD₁A, hD₀B, hD₁B⟩
  · rintro ⟨A, B, D₀, D₁, hAfin, hBfin, hA, hB, hD₀, hD₁, hdis,
      hcover, hinter, hD₀A, hD₁A, hD₀B, hD₁B⟩
    let _ : Finite A.faces := hAfin.to_subtype
    let _ : Finite B.faces := hBfin.to_subtype
    obtain ⟨p, hp⟩ := hP
    obtain ⟨d, hd⟩ := hD₀
    obtain ⟨f, hf, _⟩ := exists_cylindricalDiagram_of_ball_pair ⟨p, hp⟩ A B hA hB
      hD₁ hdis hD₀A hD₁A hD₀B hD₁B hinter (hp.symm.trans hd)
    exact ⟨f, hcover ▸ hf⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CylinderCut

section CylindricalReparametrization

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.precomp_fixed_caps
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {S : Set F}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P S) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn H id (P ×ˢ ({0, 1} : Set ℝ))) :
    IsCylindricalDiagram (g ∘ H) P S := by
  have himage (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) :
      H '' (P ×ˢ {a}) = P ×ˢ {a} := by
    have heq : EqOn H id (P ×ˢ {a}) := fun x hx => hfix ⟨hx.1, hx.2.symm ▸ ha⟩
    exact heq.image_eq.trans (image_id _)
  have hlevel (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) {x : E × ℝ}
      (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) (hxa : (H x).2 = a) : x.2 = a := by
    have hmem := hH.bijOn.mapsTo hx
    have hfx : H (H x) = H x := hfix ⟨hmem.1, hxa.symm ▸ ha⟩
    exact (congrArg Prod.snd (hH.bijOn.injOn hx hmem hfx.symm)).trans hxa
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hg.isPiecewiseAffineOn.comp hH.isPiecewiseAffineOn
    rwa [inter_eq_left.mpr (show P ×ˢ Icc (0 : ℝ) 1 ⊆ H ⁻¹' (P ×ˢ Icc 0 1) from
      hH.bijOn.mapsTo)] at h
  · rw [image_comp, hH.image_eq, hg.image_eq]
  · rw [image_comp, image_comp, himage 0 (by simp), himage 1 (by simp)]
    exact hg.image_top_eq_bottom
  · intro x hx y hy hxy
    rcases hg.eq_or_endpoints (H x) (hH.bijOn.mapsTo hx) (H y) (hH.bijOn.mapsTo hy) hxy
      with heq | hends | hends
    · exact Or.inl (hH.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl
        ⟨hlevel 0 (by simp) hx hends.1, hlevel 1 (by simp) hy hends.2⟩)
    · exact Or.inr (Or.inr
        ⟨hlevel 1 (by simp) hx hends.1, hlevel 0 (by simp) hy hends.2⟩)

theorem IsCylindricalDiagram.precomp_fixed_caps_with_ends
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {S : Set F}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P S)
    (hends : ∀ x ∈ P, g (x, 0) = g (x, 1)) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn H id (P ×ˢ ({0, 1} : Set ℝ))) :
    IsCylindricalDiagram (g ∘ H) P S ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = (g ∘ H) (x, 1)) ∧
      (g ∘ H) '' (P ×ˢ ({0} : Set ℝ)) = g '' (P ×ˢ ({0} : Set ℝ)) := by
  have heq : EqOn (g ∘ H) g (P ×ˢ ({0, 1} : Set ℝ)) :=
    fun x hx => congrArg g (hfix hx)
  refine ⟨hg.precomp_fixed_caps hH hfix, ?_, ?_⟩
  · intro x hx
    have h0 : (x, (0 : ℝ)) ∈ P ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inl rfl⟩
    have h1 : (x, (1 : ℝ)) ∈ P ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inr rfl⟩
    exact (heq h0).trans ((hends x hx).trans (heq h1).symm)
  · have hsub : P ×ˢ ({0} : Set ℝ) ⊆ P ×ˢ ({0, 1} : Set ℝ) :=
      fun x hx => ⟨hx.1, Or.inl hx.2⟩
    exact (heq.mono hsub).image_eq

end DifferentialGeometry.Topology.PiecewiseLinear

end CylindricalReparametrization

section NeighborhoodCylinder

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_ball_pair_with_boundary_cover_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (D₀ D₁ : Set E),
      A.faces.Finite ∧ B.faces.Finite ∧ IsPLBall 3 A.space ∧ IsPLBall 3 B.space ∧
      IsPLBall 2 D₀ ∧ IsPLBall 2 D₁ ∧ Disjoint D₀ D₁ ∧
      A.space ∪ B.space = (derivedNeighborhood K L).space ∧ A.space ∩ B.space = D₀ ∪ D₁ ∧
      D₀ ⊆ (boundaryComplex 3 A).space ∧ D₁ ⊆ (boundaryComplex 3 A).space ∧
      D₀ ⊆ (boundaryComplex 3 B).space ∧ D₁ ⊆ (boundaryComplex 3 B).space := by
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨A, B, D₀, D₁, hA, hB, hD₀, hD₁, hdis, hcover, hinter, Q, hQfin, hQB, hD₀Q, hD₁Q⟩ :=
    exists_isPLBall_pair_cover_derivedNeighborhood_circle_with_boundary K L hK hLK hL hconn
  obtain ⟨R, hRfin, hRA⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hR : IsPLBall 3 R.space := hRA.symm ▸ hA
  have hQ : IsPLBall 3 Q.space := hQB.symm ▸ hB
  have hRK : R.space ⊆ K.space := hRA.subset.trans
    (subset_union_left.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hQK : Q.space ⊆ K.space := hQB.subset.trans
    (subset_union_right.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hmeet : R.space ∩ Q.space = D₀ ∪ D₁ := by rwa [hRA, hQB]
  have hmeetQ : R.space ∩ Q.space ⊆ (boundaryComplex 3 Q).space :=
    hmeet.subset.trans (union_subset hD₀Q hD₁Q)
  have hD₀R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₀ (subset_union_left.trans hmeet.symm.subset)
  have hD₁R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₁ (subset_union_right.trans hmeet.symm.subset)
  refine ⟨R, Q, D₀, D₁, hRfin, hQfin, hR, hQ, hD₀, hD₁, hdis, ?_, hmeet,
    hD₀R, hD₁R, hD₀Q, hD₁Q⟩
  rwa [hRA, hQB]

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsCylindricalDiagram φ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (derivedNeighborhood K L).space := by
  classical
  obtain ⟨A, B, D₀, D₁, hAfin, hBfin, hA, hB, hD₀, hD₁, hdis, hcover, hinter,
    hD₀A, hD₁A, hD₀B, hD₁B⟩ :=
    exists_ball_pair_with_boundary_cover_derivedNeighborhood_circle K L hK hLK hL hconn
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  obtain ⟨g₀, hg₀⟩ := hD₀
  have hP : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
    ⟨id, (isHPolytope_stdSimplex (Fin 3)).isPolyhedron.isPLHomeomorphOn_id⟩
  obtain ⟨φ, hφ, _⟩ := exists_cylindricalDiagram_of_ball_pair hP A B hA hB hD₁ hdis
    hD₀A hD₁A hD₀B hD₁B hinter hg₀
  exact ⟨φ, hcover ▸ hφ⟩

open Classical in
theorem exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 3 K) :
    let _ : Finite (derivedNeighborhood K L).faces :=
      (derivedNeighborhood_faces_finite K L).to_subtype
    IsOrientable 3 (derivedNeighborhood K L) ∧
      ∃ φ : (Fin 3 → ℝ) × ℝ → E,
        IsCylindricalDiagram φ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (derivedNeighborhood K L).space := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  have hN := IsOrientable.of_le (secondDerived K) (derivedNeighborhood K L)
    (derivedNeighborhood_faces_subset K L) hK.secondDerived (hK.derivedNeighborhood L)
    (hor.barycentricSubdivision hK |>.barycentricSubdivision hK.barycentricSubdivision)
  exact ⟨hN, exists_cylindricalDiagram_derivedNeighborhood_circle K L hK hLK hL hconn⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end NeighborhoodCylinder
