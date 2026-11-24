module

public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveHeightLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

section CylindricalCurveLevels

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPiecewiseAffineOn.exists_graph_image
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) {f : E → F}
    (hf : IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' K.space ∧
      ∀ s ∈ L.faces, s.card ≤ 2 := by
  obtain ⟨R, hR, hRfin, hAff⟩ := hf.exists_isSubdivision_affineOn_faces K
  let _ : Finite R.faces := hRfin.to_subtype
  have hRcard : ∀ s ∈ R.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
    exact ((R.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans
      (hcard t ht)
  obtain ⟨L, hLfin, hLspace, hfaces, -⟩ := exists_simplicialComplex_image_of_affineOn_faces R
    hAff (hR.space_eq.symm ▸ hinj)
  refine ⟨L, hLfin, by rw [hLspace, hR.space_eq], ?_⟩
  intro s hs
  obtain ⟨t, ht, rfl⟩ := (hfaces s).mp hs
  exact Finset.card_image_le.trans (hRcard t ht)

open Classical in
theorem IsPLHomeomorphOn.exists_graph_preimage_of_isPLSphere_one
    {P : Set E} {Q J : Set F} {f : E → F} (hf : IsPLHomeomorphOn f P Q)
    (hP : IsPolyhedron P) (hJ : IsPLSphere 1 J) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = P ∩ f ⁻¹' J ∧ ∀ s ∈ L.faces, s.card ≤ 2 := by
  obtain ⟨K, hKfin, hKspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifold 1 K :=
    (hKspace.symm ▸ hJ).isCombinatorialManifold
  have hQ : IsPolyhedron Q := hf.image_eq ▸
    hP.image_of_isPiecewiseAffineOn hf.isPiecewiseAffineOn hf.bijOn.injOn
  obtain ⟨A, hAfin, hAspace⟩ := hQ.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  obtain ⟨R, hRfin, hRspace, hRfaces⟩ := exists_triangulation_inter K A
  let _ : Finite R.faces := hRfin.to_subtype
  have hRQ : R.space ⊆ Q := by rw [hRspace, hAspace]; exact inter_subset_right
  have hRcard : ∀ s ∈ R.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨t, ht, u, hu, hst⟩ := hRfaces s hs
    exact ((R.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans
        ((hst.trans inter_subset_left).trans (convexHull_subset_affineSpan _)))).trans
      (hK.card_le K ht)
  have hτ := hf.symm
  obtain ⟨L, hLfin, hLspace, hLcard⟩ :=
    (hτ.isPiecewiseAffineOn.mono_of_isPolyhedron (isPolyhedron_space R) hRQ).exists_graph_image
      R hRcard (hτ.bijOn.injOn.mono hRQ)
  refine ⟨L, hLfin, ?_, hLcard⟩
  rw [hLspace, hRspace, hKspace, hAspace]
  ext x
  constructor
  · rintro ⟨y, ⟨hyJ, hyQ⟩, rfl⟩
    exact ⟨hτ.bijOn.mapsTo hyQ, by
      change f (Function.invFunOn f P y) ∈ J
      rw [hf.bijOn.invOn_invFunOn.2 hyQ]
      exact hyJ⟩
  · intro hx
    exact ⟨f x, ⟨hx.2, hf.bijOn.mapsTo hx.1⟩, hf.bijOn.invOn_invFunOn.1 hx.1⟩

open Classical in
theorem IsCylindricalDiagram.exists_finite_regular_slice
    {P : Set E} {S J : Set F} {f : E × ℝ → F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P) (hJ : IsPLSphere 1 J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hstrip : 0 < a ∨ b < 1) :
    ∃ (r : ℝ) (L : Geometry.SimplicialComplex ℝ (E × ℝ)),
      r ∈ Ioo a b ∧ L.faces.Finite ∧ L.space = (P ×ˢ Icc a b) ∩ f ⁻¹' J ∧
      (∀ s ∈ L.faces, s.card ≤ 2) ∧ r ∉ Prod.snd '' L.vertices ∧
      (J ∩ f '' (P ×ˢ {r})).Finite ∧
      ∀ x ∈ L.space ∩ {y | y.2 = r},
        ∃ p q : E × ℝ, p ≠ q ∧ ({p, q} : Finset (E × ℝ)) ∈ L.faces ∧ p.2 ≠ q.2 ∧
          x ∈ Analysis.Convex.openSimplex ({p, q} : Finset (E × ℝ)) ∧
          ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ ∃ t : ℝ, y = x + t • (q - p) := by
  obtain ⟨L, hLfin, hLspace, hLcard⟩ :=
    (hf.isPLHomeomorphOn_strip hP ha hb hstrip).exists_graph_preimage_of_isPLSphere_one
      (hP.prod isHPolytope_Icc.isPolyhedron) hJ
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨r, hr, hrv, hfin, hlocal⟩ :=
    exists_regular_height_of_card_le_two L hLcard (LinearMap.snd ℝ E ℝ) hab
  refine ⟨r, L, hr, hLfin, hLspace, hLcard, hrv, ?_, ?_⟩
  · apply (hfin.image f).subset
    rintro y ⟨hyJ, x, ⟨hxP, hxr⟩, rfl⟩
    refine ⟨x, ⟨?_, hxr⟩, rfl⟩
    rw [hLspace]
    exact ⟨⟨hxP, hxr.symm ▸ ⟨hr.1.le, hr.2.le⟩⟩, hyJ⟩
  · intro x hx
    obtain ⟨p, q, hpq, hpqL, hpqheight, hxs, hgerm⟩ := hlocal x hx
    refine ⟨p, q, hpq, ?_, hpqheight, ?_, hgerm⟩
    · convert hpqL using 1
      ext v
      simp
    · convert hxs using 1
      congr 1
      ext v
      simp

end DifferentialGeometry.Topology.PiecewiseLinear
end CylindricalCurveLevels

section CylindricalFibers

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.isPLSphere_fiber {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {x : E} (hx : x ∈ P) :
    IsPLSphere 1 (f '' ({x} ×ˢ Icc (0 : ℝ) 1)) := by
  let a : ℝ →ᵃ[ℝ] E × ℝ := (AffineMap.const ℝ ℝ x).prod ((1 / 2 : ℝ) • AffineMap.id ℝ ℝ)
  let b : ℝ →ᵃ[ℝ] E × ℝ := (AffineMap.const ℝ ℝ x).prod
    (AffineMap.const ℝ ℝ (1 : ℝ) - (1 / 2 : ℝ) • AffineMap.id ℝ ℝ)
  let α := f ∘ a
  let β := f ∘ b
  have ha (t : ℝ) : a t = (x, t / 2) := by simp [a, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hb (t : ℝ) : b t = (x, 1 - t / 2) := by
    simp [b, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hmapa : MapsTo a (Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1) := by
    intro t ht
    rw [ha]
    exact ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩
  have hmapb : MapsTo b (Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1) := by
    intro t ht
    rw [hb]
    exact ⟨hx, by linarith [ht.2], by linarith [ht.1]⟩
  have hαpl : IsPiecewiseAffineOn α (Icc 0 1) := by
    have h := hf.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_of_affine_of_isHPolytope a (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)))
    have heq : Icc (0 : ℝ) 1 ∩ a ⁻¹' (P ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 :=
      inter_eq_left.mpr hmapa
    rwa [heq] at h
  have hβpl : IsPiecewiseAffineOn β (Icc 0 1) := by
    have h := hf.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_of_affine_of_isHPolytope b (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)))
    have heq : Icc (0 : ℝ) 1 ∩ b ⁻¹' (P ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 :=
      inter_eq_left.mpr hmapb
    rwa [heq] at h
  have hαinj : InjOn α (Icc 0 1) := by
    intro s hs t ht hst
    have h := hf.injOn_strip (a := 0) (b := 1 / 2) le_rfl (by norm_num)
      (Or.inr (by norm_num))
      (x₁ := a s) (x₂ := a t)
      (by rw [ha]; exact ⟨hx, by linarith [hs.1], by linarith [hs.2]⟩)
      (by rw [ha]; exact ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩) hst
    have ht' := congrArg Prod.snd h
    rw [ha, ha] at ht'
    dsimp at ht'
    linarith
  have hβinj : InjOn β (Icc 0 1) := by
    intro s hs t ht hst
    have h := hf.injOn_strip (a := 1 / 2) (b := 1) (by norm_num) le_rfl
      (Or.inl (by norm_num))
      (x₁ := b s) (x₂ := b t)
      (by rw [hb]; exact ⟨hx, by linarith [hs.2], by linarith [hs.1]⟩)
      (by rw [hb]; exact ⟨hx, by linarith [ht.2], by linarith [ht.1]⟩) hst
    have ht' := congrArg Prod.snd h
    rw [hb, hb] at ht'
    dsimp at ht'
    linarith
  have hα := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    hαpl hαinj.bijOn_image
  have hβ := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    hβpl hβinj.bijOn_image
  have hzero : β 0 = α 0 := by
    change f (b 0) = f (a 0)
    rw [ha, hb]
    simpa using (hends x hx).symm
  have hone : β 1 = α 1 := by
    change f (b 1) = f (a 1)
    rw [ha, hb]
    norm_num
  have hmeet : (α '' Icc 0 1) ∩ (β '' Icc 0 1) = {α 0, α 1} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t, ht, rfl⟩, s, hs, hst⟩
      rcases hf.eq_or_endpoints _ (hmapa ht) _ (hmapb hs) hst.symm with h | h | h
      · have heq := congrArg Prod.snd h
        rw [ha, hb] at heq
        have ht1 : t = 1 := by dsimp at heq; linarith [ht.2, hs.2]
        exact Or.inr (congrArg α ht1)
      · have ht0 : t = 0 := by rw [ha] at h; dsimp at h; linarith [h.1]
        exact Or.inl (congrArg α ht0)
      · rw [ha] at h
        dsimp at h
        linarith [ht.2, h.1]
    · rintro z (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, 0, by norm_num, hzero⟩
      · exact ⟨⟨1, by norm_num, rfl⟩, 1, by norm_num, hone⟩
  have hcover : (α '' Icc 0 1) ∪ (β '' Icc 0 1) = f '' ({x} ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨a t, by rw [ha]; exact ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      · exact ⟨b t, by rw [hb]; exact ⟨rfl, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hyx : y = x := hy
      subst y
      by_cases hhalf : t ≤ 1 / 2
      · left
        refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        change f (a (2 * t)) = f (x, t)
        rw [ha]
        congr 2
        ring
      · right
        refine ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, ?_⟩
        change f (b (2 - 2 * t)) = f (x, t)
        rw [hb]
        congr 2
        ring
  exact hcover ▸ isPLSphere_one_union_of_isPLHomeomorphOn_Icc hα hβ hzero hone hmeet

end DifferentialGeometry.Topology.PiecewiseLinear
end CylindricalFibers

section CylindricalMotion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.precomp_base_equivalence
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : E × ℝ → F} {P : Set E} {P' : Set E'} {S : Set F}
    (hf : IsCylindricalDiagram f P S) {φ : E' → E} (hφ : IsPLHomeomorphOn φ P' P) :
    IsCylindricalDiagram (f ∘ Prod.map φ id) P' S := by
  have hprod := hφ.prodMap
    (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron.isPLHomeomorphOn_id
  have hc := hf.isPiecewiseAffineOn.comp hprod.isPiecewiseAffineOn
  have heq : (P' ×ˢ Icc (0 : ℝ) 1) ∩ (Prod.map φ id) ⁻¹' (P ×ˢ Icc (0 : ℝ) 1) =
      P' ×ˢ Icc (0 : ℝ) 1 := inter_eq_left.mpr hprod.bijOn.mapsTo
  rw [heq] at hc
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [image_comp, prodMap_image_prod, hφ.image_eq, image_id, hf.image_eq]
  · rw [image_comp, image_comp, prodMap_image_prod, prodMap_image_prod, hφ.image_eq,
      image_id, image_id]
    exact hf.image_top_eq_bottom
  · intro x hx y hy hxy
    rcases hf.eq_or_endpoints _ (hprod.bijOn.mapsTo hx) _ (hprod.bijOn.mapsTo hy) hxy with
      heq | hend | hend
    · exact Or.inl (hprod.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl hend)
    · exact Or.inr (Or.inr hend)

theorem IsCylindricalDiagram.precomp_base [FiniteDimensional ℝ E]
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) {φ : E → E} (hφ : IsPLHomeomorphOn φ P P) :
    IsCylindricalDiagram (f ∘ Prod.map φ id) P S :=
  hf.precomp_base_equivalence hφ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem image_cylindrical_region_of_conjugacy {f : E × ℝ → F} {P A : Set E}
    {φ : E → E} {H : F → F} (hA : A ⊆ P)
    (hconj : ∀ x ∈ P ×ˢ Icc (0 : ℝ) 1, H (f x) = f (φ x.1, x.2)) :
    H '' (f '' (A ×ˢ Icc (0 : ℝ) 1)) = f '' ((φ '' A) ×ˢ Icc (0 : ℝ) 1) := by
  rw [image_image]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(φ x.1, x.2), ⟨⟨x.1, hx.1, rfl⟩, hx.2⟩, (hconj x ⟨hA hx.1, hx.2⟩).symm⟩
  · rintro _ ⟨⟨y, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, hconj (x, t) ⟨hA hx, ht⟩⟩

theorem IsCylindricalDiagram.exists_supported_base_motion
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P L : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hLP : L ⊆ P)
    (hfront : frontier S ⊆ f '' (L ×ˢ Icc (0 : ℝ) 1))
    {φ : E → E} (hφ : IsPLHomeomorphOn φ P P) (hfix : EqOn φ id L) :
    ∃ H : F ≃ₜ F, IsPLHomeomorphOn H univ univ ∧ EqOn H id Sᶜ ∧
      (∀ x ∈ P ×ˢ Icc (0 : ℝ) 1, H (f x) = f (φ x.1, x.2)) ∧
      ∀ A ⊆ P, H '' (f '' (A ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((φ '' A) ×ˢ Icc (0 : ℝ) 1) := by
  let g := f ∘ Prod.map φ id
  have hg : IsCylindricalDiagram g P S := hf.precomp_base hφ
  have hgends (x : E) (hx : x ∈ P) : g (x, 0) = g (x, 1) :=
    hends (φ x) (hφ.bijOn.mapsTo hx)
  obtain ⟨H, hH, hconj⟩ := exists_isPLHomeomorphOn_of_eq_endMap hP hf hg
    hP.isPLHomeomorphOn_id hends hgends
  have hS : IsPolyhedron S := by
    rw [← hf.image_strip_union (a := 1 / 2) (by norm_num)]
    have h₀ := hf.isPLHomeomorphOn_strip hP (a := 0) (b := 1 / 2) le_rfl
      (by norm_num) (Or.inr (by norm_num))
    have h₁ := hf.isPLHomeomorphOn_strip hP (a := 1 / 2) (b := 1)
      (by norm_num) le_rfl (Or.inl (by norm_num))
    exact ((hP.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      h₀.isPiecewiseAffineOn h₀.bijOn.injOn).union
      ((hP.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
        h₁.isPiecewiseAffineOn h₁.bijOn.injOn)
  have hHfix : EqOn H id (frontier S) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hfront hz
    rw [hconj x ⟨hLP hx.1, hx.2⟩]
    change f (φ x.1, x.2) = f x
    rw [hfix hx.1]
    rfl
  obtain ⟨Ψ, hΨ, hΨH, hoff⟩ := hH.exists_extension_of_eqOn_frontier hS hHfix
  have hΨconj (x : E × ℝ) (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) :
      Ψ (f x) = f (φ x.1, x.2) :=
    (hΨH (hf.image_eq ▸ ⟨x, hx, rfl⟩)).trans (hconj x hx)
  exact ⟨Ψ, hΨ, hoff, hΨconj, fun A hA => image_cylindrical_region_of_conjugacy hA hΨconj⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CylindricalMotion
