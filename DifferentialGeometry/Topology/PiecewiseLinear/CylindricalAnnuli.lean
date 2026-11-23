module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularBandComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCylindricalTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCancellation
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalFrontier

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.restrict_base_of_eq_ends
    {f : E × ℝ → F} {P Q : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hQ : IsPolyhedron Q) (hQP : Q ⊆ P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) :
    IsCylindricalDiagram f Q (f '' (Q ×ˢ Icc (0 : ℝ) 1)) := by
  refine ⟨hf.isPiecewiseAffineOn.mono_of_isPolyhedron
    (hQ.prod isHPolytope_Icc.isPolyhedron) (prod_mono_left hQP), rfl, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨(x, 0), ⟨hx, rfl⟩, hends x (hQP hx)⟩
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(x, 1), ⟨hx, rfl⟩, (hends x (hQP hx)).symm⟩
  · exact fun x hx y hy hxy => hf.eq_or_endpoints x ⟨hQP hx.1, hx.2⟩ y ⟨hQP hy.1, hy.2⟩ hxy

theorem IsCylindricalDiagram.exists_annulus_chart_of_base_arc
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P B : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P) :
    ∃ ρ : (Fin 3 → ℝ) × ℝ → F,
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (B ×ˢ Icc (0 : ℝ) 1)) ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ {0}) = f '' ({γ 0} ×ˢ Icc (0 : ℝ) 1) ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ {1}) = f '' ({γ 1} ×ˢ Icc (0 : ℝ) 1) := by
  have hB : IsPolyhedron B :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron
  have hg := (hf.restrict_base_of_eq_ends hB hBP hends).precomp_base_equivalence hγ
  obtain ⟨ρ, hρ, hconj⟩ := hg.exists_isPLHomeomorphOn_annulus_of_eq_ends
    (fun x hx => hends (γ x) (hBP (hγ.bijOn.mapsTo hx)))
  have hlevel (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ '' (stdSimplexBoundary 2 ×ˢ {s}) = f '' ({γ s} ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have hts : t = s := ht
      subst t
      obtain ⟨r, hr, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨(γ s, r), ⟨rfl, hr⟩, (hconj s hs r hr).symm⟩
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have hzs : z = γ s := hz
      subst z
      exact ⟨(stdTriangleLoop t, s),
        ⟨stdTriangleLoop_image.subset ⟨t, ht, rfl⟩, rfl⟩, hconj s hs t ht⟩
  exact ⟨ρ, hρ, hlevel 0 (by norm_num), hlevel 1 (by norm_num)⟩

theorem IsCylindricalDiagram.isAnnulusOn_base_arc
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P B : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P) :
    IsAnnulusOn (f '' (B ×ˢ Icc (0 : ℝ) 1))
      (f '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) (f '' ({γ 1} ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨ρ, hρ, hzero, hone⟩ := hf.exists_annulus_chart_of_base_arc hends hγ hBP
  have h := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn.injOn
  rwa [hρ.image_eq, hzero, hone] at h

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_base_arc_annulus_complex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P A : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {δ : ℝ → E} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hAP : A ⊆ P) :
    ∃ H : Geometry.SimplicialComplex ℝ F, H.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 H ∧ IsConnected H.space ∧
      H.space = f '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      (boundaryComplex 2 H).space = f '' ({δ 0} ×ˢ Icc (0 : ℝ) 1) ∪
        f '' ({δ 1} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨ρ, hρ, hzero, hone⟩ := hf.exists_annulus_chart_of_base_arc hends hδ hAP
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  obtain ⟨H, hHfin, hH, hconn, hspace, hboundary⟩ :=
    hρ.exists_annulus_complex hcircle (by norm_num)
  refine ⟨H, hHfin, hH, hconn, hspace, ?_⟩
  rw [hboundary, ← singleton_union, prod_union, image_union, hzero, hone]

open Classical in
theorem IsCylindricalDiagram.exists_filling_face_annuli
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hdim : Module.finrank ℝ E = 3)
    {f : (ℝ × ℝ) × ℝ → E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hends : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (x, 0) = f (x, 1))
    {A : Fin 2 → Set (ℝ × ℝ)} {δ : Fin 2 → ℝ → ℝ × ℝ} {p : Fin 2 → ℝ × ℝ}
    (hδ : ∀ k, IsPLHomeomorphOn (δ k) (Icc 0 1) (A k))
    (hzero : ∀ k, δ k 0 = p 0) (hone : ∀ k, δ k 1 = p 1)
    (hcover : A 0 ∪ A 1 = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinter : A 0 ∩ A 1 = {p 0, p 1}) :
    ∃ H : Fin 2 → Geometry.SimplicialComplex ℝ E,
      (∀ k, (H k).faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 (H k) ∧
        IsConnected (H k).space ∧ (H k).space = f '' (A k ×ˢ Icc (0 : ℝ) 1) ∧
        (boundaryComplex 2 (H k)).space = f '' ({p 0} ×ˢ Icc (0 : ℝ) 1) ∪
          f '' ({p 1} ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ k, (H k).space ⊆ (boundaryComplex 3 R).space) ∧
      (H 0).space ∪ (H 1).space = (boundaryComplex 3 R).space ∧
      (H 0).space ∩ (H 1).space = f '' ({p 0} ×ˢ Icc (0 : ℝ) 1) ∪
        f '' ({p 1} ×ˢ Icc (0 : ℝ) 1) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hAfront (k : Fin 2) : A k ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hcover]
    fin_cases k
    · exact subset_union_left
    · exact subset_union_right
  have hAP (k : Fin 2) : A k ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (hAfront k).trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  choose H hHfin hH hconn hspace hboundary using
    fun k => hf.exists_base_arc_annulus_complex hends (hδ k) (hAP k)
  obtain ⟨B, hBfin, hBspace⟩ := isPLBall_unit_square.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ isPLBall_unit_square
  have hfB : IsCylindricalDiagram f B.space R.space := hBspace.symm ▸ hf
  have hside := hfB.frontier_eq_image_side B R hB hR hdim
  have hBfront := frontier_space_eq_boundaryComplex_space_of_finrank
    (by simp : Module.finrank ℝ (ℝ × ℝ) = 2) B hB.isCombinatorialManifoldWithBoundary
  rw [← hBfront, hBspace, frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR] at hside
  have hfull : (H 0).space ∪ (H 1).space = (boundaryComplex 3 R).space := by
    rw [hspace 0, hspace 1, ← image_union, ← union_prod, hcover, ← hside]
  refine ⟨H, ?_, ?_, hfull, ?_⟩
  · intro k
    exact ⟨hHfin k, hH k, hconn k, hspace k, by simpa only [hzero, hone] using hboundary k⟩
  · intro k
    rw [← hfull]
    fin_cases k
    · exact subset_union_left
    · exact subset_union_right
  · rw [hspace 0, hspace 1, hf.inter_images_base_regions hends (hAP 0) (hAP 1),
      hinter, ← singleton_union, union_prod, image_union]

open Classical in
theorem boundary_rim_tube_interiors_mem_nhdsSetWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Geometry.SimplicialComplex ℝ E) {J C : Fin 2 → Set E}
    (hboundary : (boundaryComplex 2 H).space = J 0 ∪ J 1)
    (hJC : ∀ k, J k ⊆ interior (C k)) :
    H.space ∩ (interior (C 0) ∪ interior (C 1)) ∈
      𝓝ˢ[H.space] (boundaryComplex 2 H).space := by
  refine mem_nhdsSetWithin.mpr ⟨interior (C 0) ∪ interior (C 1),
    isOpen_interior.union isOpen_interior, ?_, fun _ hx => ⟨hx.2, hx.1⟩⟩
  rw [hboundary]
  exact union_subset_union (hJC 0) (hJC 1)

end DifferentialGeometry.Topology.PiecewiseLinear

end
