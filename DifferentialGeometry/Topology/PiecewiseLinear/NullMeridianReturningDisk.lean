module

public import DifferentialGeometry.Topology.PiecewiseLinear.MeridianSeam
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.MeridianBigonArc
public import DifferentialGeometry.Topology.PiecewiseLinear.MeridianBigonLift
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightLevelTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.MeridianLocalHeightSides
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitCenteredPrism

public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_returning_crosscut_disk_avoiding_hole
    {D C A : Set E2} (hD : IsPLBall 2 D) (hC : IsPLBall 2 C) (hCD : C ⊆ D)
    (hA : IsPLBall 1 A) {p q : E2} (hcut : Schoenflies.IsCrosscut (frontier D) A p q)
    (hCA : Disjoint C A) :
    ∃ F B : Set E2, IsPLBall 2 F ∧ IsPLBall 1 B ∧ F ⊆ D ∧ Disjoint F C ∧
      frontier F = A ∪ B ∧ F ∩ frontier D = B := by
  obtain ⟨U, V, hU, hV, hcover, hmeet, hUF, hVF, hAU, hAV, hUB, hVB, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA hcut
  have hUD : U ⊆ D := subset_union_left.trans hcover.subset
  have hVD : V ⊆ D := subset_union_right.trans hcover.subset
  have hfront (F : Set E2) (hF : IsPLBall 2 F) (hFD : F ⊆ D)
      (hFA : frontier F ⊆ frontier D ∪ A) (hAF : A ⊆ frontier F) :
      frontier F = A ∪ (F ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      rcases hFA hx with hxD | hxA
      · exact Or.inr ⟨hF.isPolyhedron.isClosed.frontier_subset hx, hxD⟩
      · exact Or.inl hxA
    · rintro x (hxA | hxD)
      · exact hAF hxA
      · exact ⟨subset_closure hxD.1, fun hx => hxD.2.2 (interior_mono hFD hx)⟩
  rcases hside C hC hCD (hCA.mono_left interior_subset) with hCU | hCV
  · refine ⟨V, V ∩ frontier D, hV, hVB, hVD, ?_, hfront V hV hVD hVF hAV, rfl⟩
    exact disjoint_left.mpr fun x hxV hxC =>
      disjoint_left.mp hCA hxC (hmeet.subset ⟨hCU hxC, hxV⟩)
  · refine ⟨U, U ∩ frontier D, hU, hUB, hUD, ?_, hfront U hU hUD hUF hAU, rfl⟩
    exact disjoint_left.mpr fun x hxU hxC =>
      disjoint_left.mp hCA hxC (hmeet.subset ⟨hxU, hCV hxC⟩)

theorem IsPLHomeomorphOn.exists_returning_crosscut_disk_avoiding_hole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D C A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hC : IsPLBall 2 C) (hCD : C ⊆ D) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hAD : A ⊆ D)
    (hends : A ∩ r '' stdSimplexBoundary 2 = {γ 0, γ 1}) (hCA : Disjoint C A) :
    ∃ (F B : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ D ∧ Disjoint F C ∧ q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ r '' stdSimplexBoundary 2 = B := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_disk_coordinates hD
  let R := closure (Schoenflies.inside J)
  have hR : IsPLBall 2 R := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hrimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = J := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary.trans
      (frontier_closure_inside_of_isPLSphere_one hJ)
  have hσC := hσ.restrict hC.isPolyhedron hCD
  have hσA := hσ.restrict hA.isPolyhedron hAD
  have hC' : IsPLBall 2 (σ '' C) := hC.of_isPLHomeomorphOn hσC
  have hA' : IsPLBall 1 (σ '' A) := hA.of_isPLHomeomorphOn hσA
  have hC'R : σ '' C ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hCD)
  have hdis : Disjoint (σ '' C) (σ '' A) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hσ.bijOn.injOn (hAD hy) (hCD hx) hyx
    exact disjoint_left.mp hCA hx (hxy ▸ hy)
  have hcut := isCrosscut_image_of_disk_arc hJ hσ hσrim hrimD hγ hAD hends
  rw [← frontier_closure_inside_of_isPLSphere_one hJ] at hcut
  obtain ⟨F, B, hF, hB, hFR, hFC, hfrontF, hFB⟩ :=
    DifferentialGeometry.Topology.PiecewiseLinear.exists_returning_crosscut_disk_avoiding_hole
      hR hC' hC'R hA' hcut hdis
  have hBR : B ⊆ R := hFB ▸ (inter_subset_left.trans hFR)
  let τ := Function.invFunOn σ D
  have hτ : IsPLHomeomorphOn τ R D := hσ.symm
  have hτF := hτ.restrict hF.isPolyhedron hFR
  have hτB := hτ.restrict hB.isPolyhedron hBR
  have hτimage (S : Set E) (hSD : S ⊆ D) : τ '' (σ '' S) = S := by
    rw [← image_comp]
    exact (show EqOn (τ ∘ σ) id S from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.1 (hSD hx)).image_eq.trans (image_id S)
  have hτrim : τ '' frontier R = r '' stdSimplexBoundary 2 := by
    rw [frontier_closure_inside_of_isPLSphere_one hJ, ← hσrim]
    exact hτimage _ hrimD
  obtain ⟨q, hq⟩ := hF
  refine ⟨τ '' F, τ '' B, τ ∘ q, hq.trans hτF, hB.of_isPLHomeomorphOn hτB,
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hFR), ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxC
    have hσx := hσ.bijOn.invOn_invFunOn.2 (hFR hx)
    exact disjoint_left.mp hFC hx ⟨τ x, hxC, hσx⟩
  · rw [image_comp, hq.image_stdSimplexBoundary, hfrontF, image_union, hτimage A hAD]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hFR hR.isPolyhedron.isClosed.frontier_subset,
      hFB]

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_disk_of_lateral_returning_arc
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {A : Set (E × ℝ)} {γ : ℝ → E × ℝ} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hAside : A ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hends : A ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {γ 0, γ 1})
    (hbase : Disjoint A (P ×ˢ ({a} : Set ℝ))) :
    ∃ (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc a b ∧
      q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space := hKP.symm ▸ hr
  have hJ : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKP).symm
  have hD := isPLBall_prism_bottom_union_side K hK hab
  rw [hKP, hJ] at hD
  obtain ⟨d, hd⟩ := hD
  have hrim : d '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ) := by
    apply IsPLHomeomorphOn.image_stdSimplexBoundary_prism_bottom_union_side_of_complex K hK hrK hab
    rwa [hKP]
  have hAD : A ⊆ P ×ˢ ({a} : Set ℝ) ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b :=
    hAside.trans subset_union_right
  have hC : IsPLBall 2 (P ×ˢ ({a} : Set ℝ)) :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  obtain ⟨F, B, q, hq, hB, hFD, hFC, hqbd, hFB⟩ :=
    hd.exists_returning_crosscut_disk_avoiding_hole hC subset_union_left hγ hAD
      (hrim.symm ▸ hends) hbase.symm
  refine ⟨F, B, q, hq, hB, ?_, hqbd, hrim ▸ hFB⟩
  intro z hz
  have hzC := disjoint_left.mp hFC hz
  have hzside := (hFD hz).resolve_left hzC
  refine ⟨hzside.1, lt_of_le_of_ne hzside.2.1 ?_, hzside.2.2⟩
  intro heq
  exact hzC ⟨(image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset hzside.1, heq.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_returning_disk_of_upper_height_arc
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F} {r : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {β : ℝ → F} (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1))
    (hβside : β '' Icc 0 1 ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    {g : F → ℝ} (hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ht : β t ∈ S,
      (e ⟨β t, ht⟩).2 = (g (β t) : loopCircle))
    {m : ℤ} (hzero : g (β 0) = m) (hone : g (β 1) = m)
    (hopen : ∀ t ∈ Ioo (0 : ℝ) 1, g (β t) < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) - δ ≤ g (β t) ∧ g (β t) ≤ m) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      D ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ ({0} : Set ℝ))) = A := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hBP : r '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono fun _ hx => by exact hx.1).trans hr.image_eq.subset
  obtain ⟨a, γ, ha, ha1, hγ, hγside, hγtop, -, hγimage⟩ :=
    hf.exists_upper_returning_arc_in_strip hP.isPolyhedron hBP e he hβ hβside hlift
      hzero hone hopen hδ hδ1 hbound
  have hγbase : Disjoint (γ '' Icc 0 1) (P ×ˢ ({a} : Set ℝ)) := by
    refine disjoint_left.mpr fun z hz hzbase => ?_
    exact (hγside hz).2.1.ne' hzbase.2
  obtain ⟨D, A, q, hq, hA, hDside, hqbd, hDtop⟩ :=
    exists_disk_of_lateral_returning_arc hr ha1 hγ
      (hγside.trans (prod_mono_right Ioc_subset_Icc_self)) hγtop hγbase
  have hDstrip : D ⊆ P ×ˢ Icc a 1 :=
    hDside.trans (prod_mono hBP Ioc_subset_Icc_self)
  have hAD : A ⊆ D := hDtop ▸ inter_subset_left
  have hAstrip := hAD.trans hDstrip
  have hstrip := hf.isPLHomeomorphOn_strip hP.isPolyhedron ha.le le_rfl (Or.inl ha)
  have hDpoly : IsPolyhedron D := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron
  have hDmap := hstrip.restrict hDpoly hDstrip
  refine ⟨f '' D, f '' A, f ∘ q, hq.trans hDmap,
    hA.of_isPLHomeomorphOn (hstrip.restrict hA.isPolyhedron hAstrip), ?_, ?_, ?_⟩
  · exact image_mono (hDside.trans (prod_mono_right
      (fun _ ht => ⟨ha.le.trans ht.1.le, ht.2⟩)))
  · change (fun x => f (q x)) '' stdSimplexBoundary 2 = _
    rw [← image_image f q, hqbd, image_union, hγimage]
  · rw [← hf.image_top_eq_bottom]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      have hystrip : y ∈ P ×ˢ Icc a 1 := ⟨hy.1, hy.2.symm ▸ ⟨ha1.le, le_rfl⟩⟩
      have hxy := hstrip.bijOn.injOn (hDstrip hx) hystrip hyx.symm
      have hxA : x ∈ A := hDtop ▸ ⟨hx, (hDside hx).1,
        (congrArg Prod.snd hxy).trans hy.2⟩
      exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) :=
        hDtop.symm ▸ hx
      exact ⟨⟨x, hxD.1, rfl⟩, x, ⟨hBP hxD.2.1, hxD.2.2⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_returning_disk_of_nullhomotopic_circle_of_height_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hrab : r ∈ Ioo a b)
    (hfinite : (J ∩ f '' (P ×ˢ {r})).Finite)
    (hgerms : ∀ x ∈ P, f (x, r) ∈ J →
      (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | r < y.2}))
    (hne : (J ∩ f '' (P ×ˢ {r})).Nonempty) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F) (β : ℝ → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 ≠ β 1 ∧
      β '' Icc 0 1 ⊆ J ∧ β 0 ∈ f '' (P ×ˢ {r}) ∧ β 1 ∈ f '' (P ×ˢ {r}) ∧
      Disjoint (β '' Ioo 0 1) (f '' (P ×ˢ {r})) ∧ IsClosed (J \ β '' Ioo 0 1) ∧
      D ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ {r})) = A := by
  classical
  have hP : IsPLBall 2 P := ⟨d, hd⟩
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hrab.1, hrab.2.trans_le hb⟩
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends hP.isPolyhedron.isCompact hends
  obtain ⟨f', e', hf', hseam, hcarriers, he', he'e⟩ :=
    hf.exists_seam_rotation_with_coordinates hP.isPolyhedron hends hr01 e he
  let π : C(S, loopCircle) := ⟨fun y => (e' y).2, continuous_snd.comp e'.continuous⟩
  obtain ⟨l, hl⟩ := exists_real_circle_lift_of_nullhomotopic (hnull.comp_right π)
  let g : F → ℝ := fun y => if hy : y ∈ J then l ⟨y, hy⟩ else 0
  have hg : ContinuousOn g J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert l.continuous using 1
    ext y
    exact dite_eq_left y.2
  have hgl (y : F) (hy : y ∈ J) :
      (g y : loopCircle) = (e' ⟨y, hJS hy⟩).2 := by
    have hgval : g y = l ⟨y, hy⟩ := dite_eq_left hy
    rw [hgval]
    exact hl ⟨y, hy⟩
  have hgl' (y : F) (hy : y ∈ J) (hyS : y ∈ S) :
      (g y : loopCircle) = (e ⟨y, hyS⟩).2 - r := by
    rw [hgl y hy, he'e]
  let T := J ∩ f '' (P ×ˢ {r})
  have hTfin : T.Finite := hfinite
  let _ : Fintype T := hTfin.fintype
  let ι := Fintype.equivFin T
  let n := Fintype.card T
  let p : Fin n → F := fun i => (ι.symm i).1
  have hp (i : Fin n) : p i ∈ T := (ι.symm i).2
  have hpinj : Function.Injective p := fun i j hij =>
    ι.symm.injective (Subtype.ext hij)
  have hponto {y : F} (hy : y ∈ T) : ∃ i, p i = y := ⟨ι ⟨y, hy⟩, by simp [p]⟩
  have hn : 0 < n := by
    obtain ⟨y, hy⟩ := hne
    let _ : Nonempty T := ⟨⟨y, hy⟩⟩
    exact Fintype.card_pos
  have hmarks : ∀ y ∈ J, (∃ m : ℤ, g y = m) ↔ ∃ i, p i = y := by
    intro y hyJ
    have hzero : (g y : loopCircle) = 0 ↔ y ∈ f '' (P ×ˢ {r}) := by
      rw [hgl' y hyJ (hJS hyJ), sub_eq_zero]
      constructor
      · intro hy
        have hy' := he (e ⟨y, hJS hyJ⟩).1 ⟨r, hr01.1.le, hr01.2.le⟩
        change (e.symm ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) : F) =
          f ((e ⟨y, hJS hyJ⟩).1, r) at hy'
        have hpair : ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) = e ⟨y, hJS hyJ⟩ :=
          Prod.ext rfl hy.symm
        rw [hpair, e.symm_apply_apply] at hy'
        exact ⟨(_, r), ⟨(e ⟨y, hJS hyJ⟩).1.2, rfl⟩, hy'.symm⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩
        have ht' : t = r := ht
        subst t
        have hy' : e.symm (⟨x, hx⟩, (r : loopCircle)) = (⟨y, hJS hyJ⟩ : S) :=
          Subtype.ext ((he ⟨x, hx⟩ ⟨r, hr01.1.le, hr01.2.le⟩).trans hxy)
        rw [← hy', e.apply_symm_apply]
    have hint : (∃ m : ℤ, g y = m) ↔ (g y : loopCircle) = 0 := by
      symm
      simpa only [zsmul_eq_mul, mul_one, eq_comm] using
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := g y))
    rw [hint, hzero]
    exact ⟨fun hy => hponto ⟨hyJ, hy⟩, fun ⟨i, hi⟩ => hi ▸ (hp i).2⟩
  have hcross : ∀ i, (∃ y ∈ J, g y < g (p i)) ∧ ∃ y ∈ J, g (p i) < g y := by
    intro i
    obtain ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxt⟩ := (hp i).2
    have ht' : t = r := ht
    subst t
    have hxJ : f (x, r) ∈ J := hxt.symm ▸ (hp i).1
    obtain ⟨hlo, hhi⟩ := hgerms x hxP hxJ
    simpa only [hxt] using hf.exists_lift_height_sides_of_slice_germs e he hg hgl'
      ha hb ⟨⟨⟨hxP, hrab.1.le, hrab.2.le⟩, hxJ⟩, rfl⟩ hlo hhi
  obtain ⟨i, j, m, β, hij, hβ, hβ0, hβ1, hβJ, havoid, hm0, hm1, hheight,
    hclosed, δ, hδ, hδ1, hbound⟩ :=
    hJ.exists_upper_returning_arc_of_integer_height_marks hn p (fun i => (hp i).1)
      hpinj hg hmarks hcross
  have hbase : d '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono fun _ hx => by exact hx.1).trans hd.image_eq.subset
  have hβside : β '' Icc 0 1 ⊆ f' '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) := by
    rw [hcarriers _ hbase]
    exact hβJ.trans hJside
  obtain ⟨D, A, q, hq, hA, hDside, hqbd, hDM⟩ :=
    hf'.exists_returning_disk_of_upper_height_arc hd e' he' hβ hβside
      (fun t ht _ => (hgl (β t) (hβJ ⟨t, ht, rfl⟩)).symm)
      (hβ0 ▸ hm0) (hβ1 ▸ hm1) (fun t ht => (hheight t ht).2) hδ hδ1 hbound
  have hslice : f' '' (P ×ˢ ({0} : Set ℝ)) = f '' (P ×ˢ ({r} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxy⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨(x, r), ⟨hxP, rfl⟩, (hseam x hxP).1.symm.trans hxy⟩
    · rintro ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxy⟩
      have ht' : t = r := ht
      subst t
      exact ⟨(x, 0), ⟨hxP, rfl⟩, (hseam x hxP).1.trans hxy⟩
  rw [hslice] at hDM
  rw [hcarriers _ hbase] at hDside
  refine ⟨D, A, q, β, hq, hA, hβ, ?_, hβJ, hβ0 ▸ (hp i).2, hβ1 ▸ (hp j).2,
    ?_, hclosed, hDside, hqbd, hDM⟩
  · rw [hβ0, hβ1]
    exact fun heq => hij (hpinj heq)
  · refine disjoint_left.mpr fun y hy hyslice => ?_
    obtain ⟨k, hk⟩ := hponto ⟨hβJ ((image_mono Ioo_subset_Icc_self) hy), hyslice⟩
    exact havoid k (hk.symm ▸ hy)

theorem IsCylindricalDiagram.exists_returning_disk_of_nullhomotopic_circle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    (K : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hrab : r ∈ Ioo a b) (hK : K.space = (P ×ˢ Icc a b) ∩ f ⁻¹' J)
    (hr : r ∉ Prod.snd '' K.vertices) (hne : (J ∩ f '' (P ×ˢ {r})).Nonempty) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F) (β : ℝ → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 ≠ β 1 ∧
      β '' Icc 0 1 ⊆ J ∧ β 0 ∈ f '' (P ×ˢ {r}) ∧ β 1 ∈ f '' (P ×ˢ {r}) ∧
      Disjoint (β '' Ioo 0 1) (f '' (P ×ˢ {r})) ∧ IsClosed (J \ β '' Ioo 0 1) ∧
      D ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ {r})) = A := by
  classical
  have hfinite : (J ∩ f '' (P ×ˢ {r})).Finite := by
    apply ((finite_fiber_of_notMem_vertex_image K hcard (LinearMap.snd ℝ E ℝ) hr).image f).subset
    rintro y ⟨hyJ, z, ⟨hzP, hzr⟩, hzy⟩
    refine ⟨z, ⟨?_, hzr⟩, hzy⟩
    rw [hK]
    exact ⟨⟨hzP, hzr.symm ▸ ⟨hrab.1.le, hrab.2.le⟩⟩,
      by change f z ∈ J; rw [hzy]; exact hyJ⟩
  apply hf.exists_returning_disk_of_nullhomotopic_circle_of_height_germs hd hends hJ
    hJside hJS hnull ha hb hrab hfinite ?_ hne
  intro x hxP hxJ
  have hxK : (x, r) ∈ K.space ∩ {y | y.2 = r} := by
    rw [hK]
    exact ⟨⟨⟨hxP, hrab.1.le, hrab.2.le⟩, hxJ⟩, rfl⟩
  have hh := mem_closure_height_sides_of_notMem_vertex_image K hcard
    (LinearMap.snd ℝ E ℝ) hr hxK
  rw [hK] at hh
  exact hh

end DifferentialGeometry.Topology.PiecewiseLinear
