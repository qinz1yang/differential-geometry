module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E E₂ F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def IsPLPseudoIsotopicToId (u : E → E) (P : Set E) : Prop :=
  ∃ Φ : E × ℝ → E × ℝ, IsPLHomeomorphOn Φ (P ×ˢ Icc 0 1) (P ×ˢ Icc 0 1) ∧
    (∀ x ∈ P, Φ (x, 0) = (x, 0)) ∧ ∀ x ∈ P, Φ (x, 1) = (u x, 1)

theorem isPLPseudoIsotopicToId_id {P : Set E} (hP : IsPolyhedron P) :
    IsPLPseudoIsotopicToId (id : E → E) P :=
  ⟨id, (hP.prod isHPolytope_Icc.isPolyhedron).isPLHomeomorphOn_id, fun _ _ => rfl, fun _ _ => rfl⟩

open Classical in
theorem isPLPseudoIsotopicToId_of_eqOn_boundaryComplex [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {u : E → E} (hu : IsPLHomeomorphOn u K.space K.space)
    (hbd : EqOn u id (boundaryComplex 2 K).space) :
    IsPLPseudoIsotopicToId u K.space := by
  classical
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hQ : IsPLBall 3 (K.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hK (isPLBall_Icc zero_lt_one)
  obtain ⟨A, hAfin, hAspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hAball : IsPLBall 3 A.space := hAspace ▸ hQ
  have hbdA : (boundaryComplex 3 A).space =
      K.space ×ˢ ({1} : Set ℝ) ∪
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rw [boundaryComplex_space_prism K hK zero_lt_one A hAspace]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hW1poly : IsPolyhedron (K.space ×ˢ ({1} : Set ℝ)) :=
    isPolyhedron_prod_singleton hK.isPolyhedron 1
  have hW0poly : IsPolyhedron
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_prod_singleton hK.isPolyhedron 0).union
      ((isPolyhedron_space (boundaryComplex 2 K)).prod isHPolytope_Icc.isPolyhedron)
  have hsing : IsPolyhedron ({1} : Set ℝ) := by
    rw [← Icc_self (1 : ℝ)]
    exact isHPolytope_Icc.isPolyhedron
  have hθ1 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({1} : Set ℝ)) (K.space ×ˢ ({1} : Set ℝ)) := by
    refine (hu.prodMap hsing.isPLHomeomorphOn_id).congr ?_
    rintro z ⟨-, hz2⟩
    have hz2' : z.2 = 1 := hz2
    simp only [ite_eq_left hz2']
    rfl
  have hθid : EqOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) id
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rintro z hz
    by_cases hz2 : z.2 = 1
    · simp only [ite_eq_left hz2]
      rcases hz with ⟨-, hzbot⟩ | ⟨hzb, -⟩
      · have hzbot' : z.2 = 0 := hzbot
        exact absurd (hz2.symm.trans hzbot') (by norm_num)
      · exact Prod.ext (hbd hzb) rfl
    · simp only [ite_eq_right hz2]
      rfl
  have hθ0 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    hW0poly.isPLHomeomorphOn_id.congr hθid
  have hmeet : (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) ''
      (K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)) =
      K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    ((hθid.mono inter_subset_right).image_eq).trans (image_id _)
  have hθ := hθ1.union hθ0 hW1poly hW0poly hmeet
  rw [← hbdA] at hθ
  obtain ⟨Φ, hΦ, hΦbd⟩ :=
    exists_isPLHomeomorphOn_of_boundaryComplex (n := 2) A A hAball hAball hθ
  refine ⟨Φ, hAspace ▸ hΦ, fun x hx => ?_, fun x hx => ?_⟩
  · have hmem : (x, (0 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inr (Or.inl ⟨hx, rfl⟩)
    rw [hΦbd hmem]
    exact ite_eq_right (by norm_num)
  · have hmem : (x, (1 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inl ⟨hx, rfl⟩
    rw [hΦbd hmem]
    exact ite_eq_left rfl

variable {P : Set E} {P' : Set E₂}

theorem image_prod_singleton_of_map_level {Φ : E₂ × ℝ → E × ℝ} {u : E₂ → E}
    (hu : IsPLHomeomorphOn u P' P) {a : ℝ} (hΦa : ∀ x ∈ P', Φ (x, a) = (u x, a)) :
    Φ '' (P' ×ˢ ({a} : Set ℝ)) = P ×ˢ ({a} : Set ℝ) := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz2' : z.2 = a := hz2
    rw [show z = (z.1, a) from Prod.ext rfl hz2', hΦa z.1 hz1]
    exact ⟨hu.bijOn.mapsTo hz1, rfl⟩
  · rintro z ⟨hz1, hz2⟩
    have hz2' : z.2 = a := hz2
    obtain ⟨y, hy, hyz⟩ := hu.bijOn.surjOn hz1
    refine ⟨(y, a), ⟨hy, rfl⟩, ?_⟩
    rw [hΦa y hy, hyz]
    exact Prod.ext rfl hz2'.symm

theorem snd_eq_of_map_level {Φ : E₂ × ℝ → E × ℝ}
    (hΦ : IsPLHomeomorphOn Φ (P' ×ˢ Icc 0 1) (P ×ˢ Icc 0 1)) {u : E₂ → E}
    (hu : IsPLHomeomorphOn u P' P) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hΦa : ∀ x ∈ P', Φ (x, a) = (u x, a)) {z : E₂ × ℝ} (hz : z ∈ P' ×ˢ Icc (0 : ℝ) 1)
    (hΦz : (Φ z).2 = a) : z.2 = a := by
  have hmem : Φ z ∈ Φ '' (P' ×ˢ ({a} : Set ℝ)) := by
    rw [image_prod_singleton_of_map_level hu hΦa]
    exact ⟨(hΦ.bijOn.mapsTo hz).1, hΦz⟩
  obtain ⟨w, hw, hwz⟩ := hmem
  have hw2 : w.2 = a := hw.2
  have hwmem : w ∈ P' ×ˢ Icc (0 : ℝ) 1 := ⟨hw.1, hw2.symm ▸ ha⟩
  rw [← hΦ.bijOn.injOn hwmem hz hwz]
  exact hw2

theorem IsCylindricalDiagram.comp_of_ends [FiniteDimensional ℝ E₂]
    {f : E × ℝ → F} {S : Set F} (h : IsCylindricalDiagram f P S)
    {u₀ u₁ : E₂ → E} (hu₀ : IsPLHomeomorphOn u₀ P' P) (hu₁ : IsPLHomeomorphOn u₁ P' P)
    {Φ : E₂ × ℝ → E × ℝ} (hΦ : IsPLHomeomorphOn Φ (P' ×ˢ Icc 0 1) (P ×ˢ Icc 0 1))
    (hΦ0 : ∀ x ∈ P', Φ (x, 0) = (u₀ x, 0)) (hΦ1 : ∀ x ∈ P', Φ (x, 1) = (u₁ x, 1)) :
    IsCylindricalDiagram (f ∘ Φ) P' S := by
  have hbot : Φ '' (P' ×ˢ ({0} : Set ℝ)) = P ×ˢ ({0} : Set ℝ) :=
    image_prod_singleton_of_map_level hu₀ hΦ0
  have htop : Φ '' (P' ×ˢ ({1} : Set ℝ)) = P ×ˢ ({1} : Set ℝ) :=
    image_prod_singleton_of_map_level hu₁ hΦ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp := h.isPiecewiseAffineOn.comp hΦ.isPiecewiseAffineOn
    have hsub : P' ×ˢ Icc (0 : ℝ) 1 ⊆ Φ ⁻¹' (P ×ˢ Icc (0 : ℝ) 1) := fun x hx => hΦ.bijOn.mapsTo hx
    rwa [inter_eq_left.mpr hsub] at hcomp
  · rw [image_comp, hΦ.image_eq, h.image_eq]
  · rw [image_comp, image_comp, hbot, htop]
    exact h.image_top_eq_bottom
  · intro x hx y hy hxy
    have hxy' : f (Φ x) = f (Φ y) := hxy
    rcases h.eq_or_endpoints (Φ x) (hΦ.bijOn.mapsTo hx) (Φ y) (hΦ.bijOn.mapsTo hy) hxy' with
      heq | hends | hends
    · exact Or.inl (hΦ.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl
        ⟨snd_eq_of_map_level hΦ hu₀ (by norm_num) hΦ0 hx hends.1,
          snd_eq_of_map_level hΦ hu₁ (by norm_num) hΦ1 hy hends.2⟩)
    · exact Or.inr (Or.inr
        ⟨snd_eq_of_map_level hΦ hu₁ (by norm_num) hΦ1 hx hends.1,
          snd_eq_of_map_level hΦ hu₀ (by norm_num) hΦ0 hy hends.2⟩)

theorem IsCylindricalDiagram.exists_endMap_id_of_pseudoIsotopicToId
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    {f : E × ℝ → F} {S : Set F} (h : IsCylindricalDiagram f P S)
    {u : E → E} (hu : IsPLHomeomorphOn u P P) (hfu : ∀ x ∈ P, f (x, 0) = f (u x, 1))
    (hiso : IsPLPseudoIsotopicToId u P) {w : E₂ → E} (hw : IsPLHomeomorphOn w P' P) :
    ∃ f' : E₂ × ℝ → F, IsCylindricalDiagram f' P' S ∧ ∀ x ∈ P', f' (x, 0) = f' (x, 1) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hiso
  have hprod : IsPLHomeomorphOn (Prod.map w (id : ℝ → ℝ)) (P' ×ˢ Icc (0 : ℝ) 1)
      (P ×ˢ Icc (0 : ℝ) 1) := hw.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  refine ⟨f ∘ (Φ ∘ Prod.map w id), ?_, fun x hx => ?_⟩
  · exact h.comp_of_ends hw (hw.trans hu) (hprod.trans hΦ)
      (fun y hy => hΦ0 (w y) (hw.bijOn.mapsTo hy))
      (fun y hy => hΦ1 (w y) (hw.bijOn.mapsTo hy))
  · have h0 : Φ (Prod.map w id (x, (0 : ℝ))) = (w x, (0 : ℝ)) := hΦ0 (w x) (hw.bijOn.mapsTo hx)
    have h1 : Φ (Prod.map w id (x, (1 : ℝ))) = (u (w x), (1 : ℝ)) := hΦ1 (w x) (hw.bijOn.mapsTo hx)
    change f (Φ (Prod.map w id (x, 0))) = f (Φ (Prod.map w id (x, 1)))
    rw [h0, h1]
    exact hfu (w x) (hw.bijOn.mapsTo hx)

theorem exists_isPLHomeomorphOn_of_endMaps_pseudoIsotopicToId
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] {S : Set F} {T : Set G} {f : E × ℝ → F} {g : E₂ × ℝ → G}
    (hf : IsCylindricalDiagram f P S) (hg : IsCylindricalDiagram g P' T)
    (hP' : IsPolyhedron P')
    {uf : E → E} {ug : E₂ → E₂} (huf : IsPLHomeomorphOn uf P P)
    (hug : IsPLHomeomorphOn ug P' P')
    (hfuf : ∀ x ∈ P, f (x, 0) = f (uf x, 1)) (hgug : ∀ x ∈ P', g (x, 0) = g (ug x, 1))
    (hisof : IsPLPseudoIsotopicToId uf P) (hisog : IsPLPseudoIsotopicToId ug P')
    {w : E₂ → E} (hw : IsPLHomeomorphOn w P' P) :
    ∃ H : F → G, IsPLHomeomorphOn H S T := by
  obtain ⟨f', hf', hfid⟩ := hf.exists_endMap_id_of_pseudoIsotopicToId huf hfuf hisof hw
  obtain ⟨g', hg', hgid⟩ :=
    hg.exists_endMap_id_of_pseudoIsotopicToId hug hgug hisog hP'.isPLHomeomorphOn_id
  obtain ⟨H, hH, -⟩ := exists_isPLHomeomorphOn_of_eq_endMap hP' hf' hg'
    hP'.isPLHomeomorphOn_id hfid hgid
  exact ⟨H, hH⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section DiskBoundaryPseudoIsotopy

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_PL_disk_pseudoisotopy_with_prescribed_side
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {u : E → E} (hu : IsPLHomeomorphOn u D D) {φ : E × ℝ → E × ℝ}
    (hφ : IsPLHomeomorphOn φ ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
      ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1))
    (hφ₀ : ∀ x ∈ r '' stdSimplexBoundary 2, φ (x, 0) = (x, 0))
    (hφ₁ : ∀ x ∈ r '' stdSimplexBoundary 2, φ (x, 1) = (u x, 1)) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ D, Φ (x, 0) = (x, 0)) ∧ (∀ x ∈ D, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ φ ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  let J := r '' stdSimplexBoundary 2
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hJ : IsPolyhedron J := hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJD : J ⊆ D := (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have huJ : u '' J = J := by
    have h := (hr.trans hu).image_stdSimplexBoundary_congr hr
    rwa [image_comp] at h
  have husing : IsPolyhedron ({1} : Set ℝ) := (isHPolytope_singleton 1).isPolyhedron
  have hzero := isPolyhedron_prod_singleton hD.isPolyhedron 0
  have hone := isPolyhedron_prod_singleton hD.isPolyhedron 1
  have hdis : Disjoint (D ×ˢ ({0} : Set ℝ)) (D ×ˢ ({1} : Set ℝ)) := by
    exact disjoint_left.mpr fun x hx hy => zero_ne_one (hx.2.symm.trans hy.2)
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_isPLHomeomorphOn_union hzero hone
    hzero.isPLHomeomorphOn_id (hu.prodMap husing.isPLHomeomorphOn_id)
    (by rw [hdis.inter_eq]; exact eqOn_empty _ _)
    (by rw [hdis.inter_eq]; exact surjOn_empty _ _)
  have hc0 (x : E) (hx : x ∈ D) : c (x, 0) = (x, 0) := hc₀ ⟨hx, rfl⟩
  have hc1 (x : E) (hx : x ∈ D) : c (x, 1) = (u x, 1) := hc₁ ⟨hx, rfl⟩
  rw [← prod_union, singleton_union] at hc
  have hcaps := hzero.union hone
  rw [← prod_union, singleton_union] at hcaps
  have hside := hJ.prod (show IsPolyhedron (Icc (0 : ℝ) 1) from
    isHPolytope_Icc.isPolyhedron)
  have hcompat : EqOn c φ ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1)) := by
    intro x hx
    rcases hx.1.2 with hz | ho
    · have heq : x = (x.1, 0) := Prod.ext rfl hz
      rw [heq, hc0 x.1 hx.1.1, hφ₀ x.1 hx.2.1]
    · have heq : x = (x.1, 1) := Prod.ext rfl ho
      rw [heq, hc1 x.1 hx.1.1, hφ₁ x.1 hx.2.1]
  have hsurj : SurjOn c ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1))
      ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1)) := by
    intro z hz
    rcases hz.1.2 with hz0 | hz1
    · refine ⟨(z.1, 0), ⟨⟨hz.1.1, Or.inl rfl⟩, hz.2.1, by norm_num⟩, ?_⟩
      exact (hc0 z.1 hz.1.1).trans (Prod.ext rfl hz0.symm)
    · obtain ⟨x, hx, hux⟩ := huJ.symm.subset hz.2.1
      refine ⟨(x, 1), ⟨⟨hJD hx, Or.inr rfl⟩, hx, by norm_num⟩, ?_⟩
      exact (hc1 x (hJD hx)).trans (Prod.ext hux hz1.symm)
  obtain ⟨b, hb, hbcap, hbside⟩ :=
    exists_isPLHomeomorphOn_union hcaps hside hc hφ hcompat hsurj
  obtain ⟨K, hKfin, hKspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hD
  have hKbd : (boundaryComplex 2 K).space = J :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKspace).symm
  have hprism := isPLBall_three_prod hD (isPLBall_Icc (zero_lt_one' ℝ))
  obtain ⟨L, hLfin, hLspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 3 L.space := hLspace.symm ▸ hprism
  have hbd := boundaryComplex_space_prism K hK (zero_lt_one' ℝ) L
    (hLspace.trans (congrArg (· ×ˢ Icc (0 : ℝ) 1) hKspace.symm))
  rw [hKspace, hKbd] at hbd
  have hbb : IsPLHomeomorphOn b (boundaryComplex 3 L).space
      (boundaryComplex 3 L).space := by rw [hbd]; exact hb
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_isPLHomeomorphOn_of_boundaryComplex L L hL hL hbb
  rw [hLspace] at hΦ
  rw [hbd] at hΦb
  refine ⟨Φ, hΦ, ?_, ?_, fun z hz => (hΦb (Or.inr hz)).trans (hbside hz)⟩
  · intro x hx
    have hc : (x, (0 : ℝ)) ∈ D ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inl rfl⟩
    exact (hΦb (Or.inl hc)).trans ((hbcap hc).trans (hc0 x hx))
  · intro x hx
    have hc : (x, (1 : ℝ)) ∈ D ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inr rfl⟩
    exact (hΦb (Or.inl hc)).trans ((hbcap hc).trans (hc1 x hx))

theorem exists_PL_disk_family_pseudoisotopy_with_prescribed_sides
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {D : ι → Set E} {r : ι → (Fin 3 → ℝ) → E}
    (hr : ∀ i, IsPLHomeomorphOn (r i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ r i '' stdSimplexBoundary 2)
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (D i) (D i)) {φ : E × ℝ → E × ℝ}
    (hφ : IsPLHomeomorphOn φ ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
      ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1))
    (hφrim : ∀ i, φ '' ((r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) =
      (r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
    (hφ₀ : ∀ x ∈ ⋃ i, r i '' stdSimplexBoundary 2, φ (x, 0) = (x, 0))
    (hφ₁ : ∀ x ∈ ⋃ i, r i '' stdSimplexBoundary 2, φ (x, 1) = (u x, 1)) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ φ ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ i, Φ '' (D i ×ˢ Icc (0 : ℝ) 1) = D i ×ˢ Icc (0 : ℝ) 1 := by
  classical
  let J : ι → Set E := fun i => r i '' stdSimplexBoundary 2
  have hJ (i : ι) : IsPolyhedron (J i) :=
    (hr i).isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJD (i : ι) : J i ⊆ D i :=
    (image_mono (fun _ hx => by exact hx.1)).trans (hr i).image_eq.subset
  have hsub (i : ι) : J i ×ˢ Icc (0 : ℝ) 1 ⊆ (⋃ i, J i) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_left (subset_iUnion J i)
  have hφi (i : ι) : IsPLHomeomorphOn φ (J i ×ˢ Icc (0 : ℝ) 1)
      (J i ×ˢ Icc (0 : ℝ) 1) := by
    have h := hφ.restrict ((hJ i).prod isHPolytope_Icc.isPolyhedron) (hsub i)
    rwa [hφrim i] at h
  choose Ψ hΨ hΨ₀ hΨ₁ hfix using fun i =>
    exists_PL_disk_pseudoisotopy_with_prescribed_side (hr i) (hu i) (hφi i)
      (fun x hx => hφ₀ x (mem_iUnion.mpr ⟨i, hx⟩))
      (fun x hx => hφ₁ x (mem_iUnion.mpr ⟨i, hx⟩))
  have hmeet (i j : ι) (hij : i ≠ j) :
      (D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1) =
        (J i ×ˢ Icc (0 : ℝ) 1) ∩ (J j ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · exact fun x hx => ⟨⟨hinter i j hij ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩,
        hinter j i hij.symm ⟨hx.2.1, hx.1.1⟩, hx.2.2⟩
    · exact inter_subset_inter (prod_mono_left (hJD i)) (prod_mono_left (hJD j))
  have hcompat (i j : ι) : EqOn (Ψ i) (Ψ j)
      ((D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1)) := by
    rcases eq_or_ne i j with rfl | hij
    · exact fun _ _ => rfl
    · rw [hmeet i j hij]
      exact fun _ hx => (hfix i hx.1).trans (hfix j hx.2).symm
  have hmeetImage (i j : ι) :
      Ψ i '' ((D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1)) =
        (D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [inter_self]
      exact (hΨ i).image_eq
    · rw [hmeet i j hij, ((hfix i).mono inter_subset_left).image_eq,
        hφ.bijOn.injOn.image_inter (hsub i) (hsub j), hφrim i, hφrim j]
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_isPLHomeomorphOn_iUnion
    (fun i => (show IsPLBall 2 (D i) from ⟨r i, hr i⟩).isPolyhedron.prod
      isHPolytope_Icc.isPolyhedron) hΨ hcompat hmeetImage
  rw [← iUnion_prod_const] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, ?_, fun i => (hΦi i).image_eq.trans (hΨ i).image_eq⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ₀ i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ₁ i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact (hΦi i ⟨hJD i hi, hx.2⟩).trans (hfix i ⟨hi, hx.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end DiskBoundaryPseudoIsotopy
