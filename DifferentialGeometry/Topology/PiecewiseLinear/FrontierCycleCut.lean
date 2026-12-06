/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Homology.CompactChainSupport
public import DifferentialGeometry.Topology.Homology.SmallChains.BettiBound
public import DifferentialGeometry.Topology.Homology.SmallChains.Exactness
public import DifferentialGeometry.Topology.Homology.SmallChains.IntersectionPreimage
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
public import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.Homology.HurewiczOne
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomologyTopology

@[expose] public section

section

open Set Topology unitInterval

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def subcomplexInclusion {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces) :
    C(L.space, K.space) :=
  (SimplicialComplex.geometricInclusion (K := L) (L := K) hL).hom

theorem subcomplexBarycentricMass_eq_one
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : E} (hx : x ∈ L.space) :
    subcomplexBarycentricMass K L x = 1 := by
  classical
  obtain ⟨e, he, hxe⟩ := L.mem_space_iff.mp hx
  have hf : e.filter (· ∈ L.vertices) = e := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    exact L.down_closed he (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [subcomplexBarycentricMass_eq_sum_filter K L (hL he) hxe, hf, sum_weights hxe]

theorem subcomplexBarycentricMass_combo
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {e : Finset E} (he : e ∈ K.faces) {x y : E}
    (hx : x ∈ convexHull ℝ (e : Set E)) (hy : y ∈ convexHull ℝ (e : Set E))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    subcomplexBarycentricMass K L (a • x + b • y) =
      a * subcomplexBarycentricMass K L x + b * subcomplexBarycentricMass K L y := by
  classical
  rw [subcomplexBarycentricMass_eq_sum_filter K L he
      ((convex_convexHull ℝ _) hx hy ha hb hab),
    subcomplexBarycentricMass_eq_sum_filter K L he hx,
    subcomplexBarycentricMass_eq_sum_filter K L he hy,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v hv =>
    weights_combo (K.indep he) hx hy ha hb hab v (Finset.mem_filter.mp hv).1

theorem subcomplexBarycentricMass_pos_iff
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {e : Finset E} (he : e ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (e : Set E)) :
    0 < subcomplexBarycentricMass K L x ↔
      ∃ v ∈ e, v ∈ L.vertices ∧ 0 < weights e x v := by
  classical
  rw [subcomplexBarycentricMass_eq_sum_filter K L he hx,
    Finset.sum_pos_iff_of_nonneg (fun v hv => weights_nonneg hx (Finset.mem_filter.mp hv).1)]
  simp only [Finset.mem_filter, and_assoc]

open Classical in
def subcomplexOpenNeighborhood (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Set K.space :=
  {x | 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x}

theorem isOpen_subcomplexOpenNeighborhood [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    IsOpen (subcomplexOpenNeighborhood K L) := by
  classical
  have hc := continuousOn_subcomplexBarycentricMass
    (barycentricSubdivision K) (barycentricSubdivision L)
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hc
  exact isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hc)

theorem mem_subcomplexOpenNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (x : K.space) (hx : (x : E) ∈ L.space) :
    x ∈ subcomplexOpenNeighborhood K L := by
  classical
  change 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x
  rw [subcomplexBarycentricMass_eq_one (barycentricSubdivision_faces_subset hL)
    (by rwa [(barycentricSubdivision_isSubdivision L).space_eq])]
  exact zero_lt_one

open Classical in
theorem subcomplexBarycentricProjection_mem_of_mass_pos
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : E} (hx : x ∈ K.space)
    (hm : 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x) :
    subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x ∈
      L.space := by
  classical
  have hx' : x ∈ (barycentricSubdivision K).space := by
    rwa [(barycentricSubdivision_isSubdivision K).space_eq]
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hx'
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter
    (barycentricSubdivision K) (barycentricSubdivision L) he hxe hm
  have hf : (e.filter (· ∈ (barycentricSubdivision L).vertices)).Nonempty := by
    obtain ⟨v, hv, hvL, _⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hm
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvL⟩⟩
  have hpL := (barycentricSubdivision L).convexHull_subset_space
    (barycentricSubdivision_filter_mem hL he hf) hp
  rwa [(barycentricSubdivision_isSubdivision L).space_eq] at hpL

open Classical in
theorem subcomplexBarycentricHomotopy_mem_openNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) {x : K.space} (hx : x ∈ subcomplexOpenNeighborhood K L) (t : I) :
    ∃ hy : subcomplexBarycentricHomotopy (barycentricSubdivision K)
        (barycentricSubdivision L) t x ∈ K.space,
      ⟨subcomplexBarycentricHomotopy (barycentricSubdivision K)
        (barycentricSubdivision L) t x, hy⟩ ∈ subcomplexOpenNeighborhood K L := by
  classical
  have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    exact x.2
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter
    (barycentricSubdivision K) (barycentricSubdivision L) he hxe hx
  have hpe := convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hp
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsum : (1 - (t : ℝ)) + (t : ℝ) = 1 := sub_add_cancel _ _
  have hye := (convex_convexHull ℝ _) hxe hpe ht t.2.1 hsum
  have hy := (barycentricSubdivision K).convexHull_subset_space he hye
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hy
  refine ⟨hy, ?_⟩
  change 0 < subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L)
    ((1 - (t : ℝ)) • (x : E) + (t : ℝ) •
      subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x)
  rw [subcomplexBarycentricMass_combo _ _ he hxe hpe ht t.2.1 hsum,
    subcomplexBarycentricMass_eq_one (barycentricSubdivision_faces_subset hL)
      (x := subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x)
      (by rw [(barycentricSubdivision_isSubdivision L).space_eq]
          exact subcomplexBarycentricProjection_mem_of_mass_pos hL x.2 hx), mul_one]
  by_cases ht0 : (t : ℝ) = 0
  · rw [ht0]
    simpa only [sub_zero, one_mul, add_zero] using
      (show 0 < subcomplexBarycentricMass (barycentricSubdivision K)
        (barycentricSubdivision L) x from hx)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht (le_of_lt hx)) (lt_of_le_of_ne t.2.1 (Ne.symm
      ht0))

open Classical in
noncomputable def subcomplexOpenNeighborhoodInclusion
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) : C(L.space, subcomplexOpenNeighborhood K L) where
  toFun x := ⟨⟨x, space_mono_of_faces_subset hL x.2⟩,
    mem_subcomplexOpenNeighborhood hL _ x.2⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

open Classical in
theorem continuous_subcomplexBarycentricProjection_openNeighborhood
    [FiniteDimensional ℝ E] (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
          by
  have hm := continuousOn_subcomplexBarycentricMass
    (barycentricSubdivision K) (barycentricSubdivision L)
  have hv := continuousOn_subcomplexBarycentricMoment
    (barycentricSubdivision K) (barycentricSubdivision L)
  rw [(barycentricSubdivision_isSubdivision K).space_eq] at hm hv
  have hm' : Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricMass (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hm).comp continuous_subtype_val
  have hv' : Continuous (fun x : subcomplexOpenNeighborhood K L =>
      subcomplexBarycentricMoment (barycentricSubdivision K) (barycentricSubdivision L) x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_subtype_val
  exact (hm'.inv₀ fun x => ne_of_gt x.2).smul hv'

open Classical in
noncomputable def subcomplexOpenNeighborhoodRetraction
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) : C(subcomplexOpenNeighborhood K L, L.space) where
  toFun x := ⟨subcomplexBarycentricProjection (barycentricSubdivision K)
    (barycentricSubdivision L) x.1, subcomplexBarycentricProjection_mem_of_mass_pos hL x.1.2 x.2⟩
  continuous_toFun := (continuous_subcomplexBarycentricProjection_openNeighborhood K L).subtype_mk _

open Classical in
noncomputable def subcomplexOpenNeighborhoodHomotopy
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    ContinuousMap.Homotopy (ContinuousMap.id (subcomplexOpenNeighborhood K L))
      ((subcomplexOpenNeighborhoodInclusion hL).comp (subcomplexOpenNeighborhoodRetraction hL))
          where
  toFun z := ⟨⟨subcomplexBarycentricHomotopy (barycentricSubdivision K)
    (barycentricSubdivision L) z.1 z.2.1,
    (subcomplexBarycentricHomotopy_mem_openNeighborhood hL z.2.2 z.1).choose⟩,
    (subcomplexBarycentricHomotopy_mem_openNeighborhood hL z.2.2 z.1).choose_spec⟩
  continuous_toFun := by
    have ht : Continuous (fun z : I × subcomplexOpenNeighborhood K L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × subcomplexOpenNeighborhood K L => (z.2.1 : E)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hp : Continuous (fun z : I × subcomplexOpenNeighborhood K L =>
        subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) z.2.1)
            :=
      (continuous_subcomplexBarycentricProjection_openNeighborhood K L).comp continuous_snd
    exact (((continuous_const.sub ht).smul hx |>.add (ht.smul hp)).subtype_mk _).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy, subcomplexOpenNeighborhoodRetraction,
      subcomplexOpenNeighborhoodInclusion]

theorem subcomplexOpenNeighborhoodRetraction_comp_inclusion
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    (subcomplexOpenNeighborhoodRetraction hL).comp (subcomplexOpenNeighborhoodInclusion hL) =
      ContinuousMap.id L.space := by
  ext x
  exact subcomplexBarycentricProjection_eq_self_on_subcomplex hL x.2

theorem subcomplexOpenNeighborhoodHomotopy_fixed_on
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (t : I) (x : L.space) :
    subcomplexOpenNeighborhoodHomotopy hL (t, subcomplexOpenNeighborhoodInclusion hL x) =
      subcomplexOpenNeighborhoodInclusion hL x := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change (1 - (t : ℝ)) • (x : E) + (t : ℝ) •
    subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x = x
  rw [subcomplexBarycentricProjection_eq_self_on_subcomplex hL x.2,
    ← add_smul, sub_add_cancel, one_smul]

noncomputable def subcomplexOpenNeighborhoodHomotopyEquiv
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    ContinuousMap.HomotopyEquiv (subcomplexOpenNeighborhood K L) L.space where
  toFun := subcomplexOpenNeighborhoodRetraction hL
  invFun := subcomplexOpenNeighborhoodInclusion hL
  left_inv := ⟨(subcomplexOpenNeighborhoodHomotopy hL).symm⟩
  right_inv := by
    rw [subcomplexOpenNeighborhoodRetraction_comp_inclusion hL]

noncomputable def subcomplexOpenNeighborhoodStrongDeformationRetract
    [FiniteDimensional ℝ E] {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      {x : subcomplexOpenNeighborhood K L | (x.1 : E) ∈ L.space} where
  retraction := {
    toFun x := ⟨subcomplexOpenNeighborhoodInclusion hL (subcomplexOpenNeighborhoodRetraction hL x),
      (subcomplexOpenNeighborhoodRetraction hL x).2⟩
    continuous_toFun := ((subcomplexOpenNeighborhoodInclusion hL).continuous.comp
      (subcomplexOpenNeighborhoodRetraction hL).continuous).subtype_mk _
  }
  homotopy := {
    toHomotopy := subcomplexOpenNeighborhoodHomotopy hL
    prop' := by
      classical
      intro t x hx
      apply Subtype.ext
      apply Subtype.ext
      change (1 - (t : ℝ)) • (x.1 : E) + (t : ℝ) •
        subcomplexBarycentricProjection (barycentricSubdivision K) (barycentricSubdivision L) x.1 =
            x.1
      rw [subcomplexBarycentricProjection_eq_self_on_subcomplex hL hx,
        ← add_smul, sub_add_cancel, one_smul]
  }

theorem subcomplexOpenNeighborhood_mono
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hLM : L.faces ⊆ M.faces) :
    subcomplexOpenNeighborhood K L ⊆ subcomplexOpenNeighborhood K M := by
  classical
  intro x hx
  have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    exact x.2
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
  obtain ⟨v, hv, hvL, hvpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hx
  exact (subcomplexBarycentricMass_pos_iff _ _ he hxe).mpr
    ⟨v, hv, barycentricSubdivision_faces_subset hLM hvL, hvpos⟩

theorem subcomplexOpenNeighborhood_inter
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    subcomplexOpenNeighborhood K (intersectionComplex L M) =
      subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M := by
  classical
  apply Set.Subset.antisymm
  · exact fun _ hx => ⟨subcomplexOpenNeighborhood_mono
      (L := intersectionComplex L M) (M := L) (fun _ hs => hs.1) hx,
      subcomplexOpenNeighborhood_mono
        (L := intersectionComplex L M) (M := M) (fun _ hs => hs.2) hx⟩
  · rintro x ⟨hxL, hxM⟩
    have hxK : (x : E) ∈ (barycentricSubdivision K).space := by
      rw [(barycentricSubdivision_isSubdivision K).space_eq]
      exact x.2
    obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxK
    obtain ⟨v, hv, hvL, hvpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hxL
    obtain ⟨w, hw, hwM, hwpos⟩ := (subcomplexBarycentricMass_pos_iff _ _ he hxe).mp hxM
    obtain ⟨d, hd, hdne, hde⟩ := he
    have he : e ∈ (barycentricSubdivision K).faces := ⟨d, hd, hdne, hde⟩
    obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp (hde ▸ hv)
    obtain ⟨t, ht, htw⟩ := Finset.mem_image.mp (hde ▸ hw)
    have hsL : s ∈ L.faces := by
      obtain ⟨s', hs', hs'v⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision L hvL
      have hss' := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
        (hd.mem_faces hs) (hL hs') (hsv.trans hs'v.symm)
      exact hss' ▸ hs'
    have htM : t ∈ M.faces := by
      obtain ⟨t', ht', ht'w⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision M hwM
      have htt' := injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
        (hd.mem_faces ht) (hM ht') (htw.trans ht'w.symm)
      exact htt' ▸ ht'
    apply (subcomplexBarycentricMass_pos_iff _ _ he hxe).mpr
    rcases hd.subset_or_subset hs ht with hst | hts
    · refine ⟨v, hv, ?_, hvpos⟩
      rw [← hsv]
      exact singleton_centroid_mem_barycentricSubdivision (intersectionComplex L M)
        ⟨hsL, M.down_closed htM hst (L.nonempty_of_mem_faces hsL)⟩
    · refine ⟨w, hw, ?_, hwpos⟩
      rw [← htw]
      exact singleton_centroid_mem_barycentricSubdivision (intersectionComplex L M)
        ⟨L.down_closed hsL hts (M.nonempty_of_mem_faces htM), htM⟩

theorem subcomplexOpenNeighborhood_union
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) :
    subcomplexOpenNeighborhood K L ∪ subcomplexOpenNeighborhood K M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp x.2
  rcases hcover he with heL | heM
  · exact Or.inl (mem_subcomplexOpenNeighborhood hL x (L.convexHull_subset_space heL hxe))
  · exact Or.inr (mem_subcomplexOpenNeighborhood hM x (M.convexHull_subset_space heM hxe))

noncomputable def subcomplexOpenNeighborhoodInterInclusion
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    C((intersectionComplex L M).space,
      (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)) where
  toFun x := ⟨⟨x, space_mono_of_faces_subset
    (L := intersectionComplex L M) (fun _ hs => hL hs.1) x.2⟩,
    mem_subcomplexOpenNeighborhood hL _ (space_mono_of_faces_subset
      (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1) x.2),
    mem_subcomplexOpenNeighborhood hM _ (space_mono_of_faces_subset
      (K := M) (L := intersectionComplex L M) (fun _ hs => hs.2) x.2)⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

noncomputable def subcomplexOpenNeighborhoodInterHomotopyEquiv
    [FiniteDimensional ℝ E] {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    ContinuousMap.HomotopyEquiv
      (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)
      (intersectionComplex L M).space :=
  (Homeomorph.setCongr (subcomplexOpenNeighborhood_inter hL hM).symm).toHomotopyEquiv.trans
    (subcomplexOpenNeighborhoodHomotopyEquiv
      (K := K) (L := intersectionComplex L M) (fun _ hs => hL hs.1))

theorem subcomplexOpenNeighborhoodInterHomotopyEquiv_invFun
    [FiniteDimensional ℝ E] {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM).invFun =
      subcomplexOpenNeighborhoodInterInclusion hL hM := by
  ext x
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

theorem isIso_subcomplexOpenNeighborhoodInclusion_map
    {k : Type} [Ring k] (R : ModuleCat k) (hL : L.faces ⊆ K.faces) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL))) :=
  Homology.isIso_singularHomologyMap_of_homotopyEquiv R
    (X := TopCat.of L.space) (Y := TopCat.of (subcomplexOpenNeighborhood K L))
    (subcomplexOpenNeighborhoodHomotopyEquiv hL).symm n

theorem isIso_subcomplexOpenNeighborhoodInterInclusion_map
    {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM))) := by
  rw [← subcomplexOpenNeighborhoodInterHomotopyEquiv_invFun hL hM]
  exact Homology.isIso_singularHomologyMap_of_homotopyEquiv R
    (X := TopCat.of (intersectionComplex L M).space)
    (Y := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space))
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM).symm n

theorem exists_mem_inter_of_map_eq_zero {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of L.space)))
    (hz : (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexInclusion hL))) z = 0) :
    ∃ y : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj
        (TopCat.of (intersectionComplex L M).space)),
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := L) (L := intersectionComplex L M)
          (fun _ hs => hs.1)))) y = z ∧
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := M) (L := intersectionComplex L M)
          (fun _ hs => hs.2)))) y = 0 := by
  let H := (singularHomologyFunctor (ModuleCat k) n).obj R
  let U := subcomplexOpenNeighborhood K L
  let V := subcomplexOpenNeighborhood K M
  let A := intersectionComplex L M
  let jL : TopCat.of L.space ⟶ TopCat.of U := TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL)
  let jM : TopCat.of M.space ⟶ TopCat.of V := TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hM)
  let jA : TopCat.of A.space ⟶ TopCat.of (U ∩ V : Set K.space) :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM)
  let iL : TopCat.of U ⟶ TopCat.of K.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iIL := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ U from Set.inter_subset_left)
  let iIM := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ V from Set.inter_subset_right)
  let iAL := TopCat.ofHom (subcomplexInclusion (K := L) (L := A) (fun _ hs => hs.1))
  let iAM := TopCat.ofHom (subcomplexInclusion (K := M) (L := A) (fun _ hs => hs.2))
  let _ : IsIso (H.map jL) := isIso_subcomplexOpenNeighborhoodInclusion_map R hL n
  let _ : IsIso (H.map jM) := isIso_subcomplexOpenNeighborhoodInclusion_map R hM n
  let _ : IsIso (H.map jA) := isIso_subcomplexOpenNeighborhoodInterInclusion_map R hL hM n
  have hLK : jL ≫ iL = TopCat.ofHom (subcomplexInclusion hL) := by
    ext x
    rfl
  have hAL : iAL ≫ jL = jA ≫ iIL := by
    ext x
    rfl
  have hAM : iAM ≫ jM = jA ≫ iIM := by
    ext x
    rfl
  have hzU : H.map iL (H.map jL z) = 0 := by
    change (H.map jL ≫ H.map iL) z = 0
    rw [← H.map_comp, hLK]
    exact hz
  obtain ⟨v, hvL, hvM⟩ := Homology.exists_intersection_preimage_of_inclusion_map_eq_zero
    (TopCat.of K.space) U V R (isOpen_subcomplexOpenNeighborhood K L)
      (isOpen_subcomplexOpenNeighborhood K M) (subcomplexOpenNeighborhood_union hL hM hcover)
      n (H.map jL z) hzU
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (H.map jA)).mp inferInstance v
  refine ⟨y, ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective (H.map jL)).mp inferInstance
    change (H.map iAL ≫ H.map jL) y = H.map jL z
    rw [← H.map_comp, hAL, H.map_comp]
    change H.map iIL (H.map jA y) = H.map jL z
    rw [hy]
    exact hvL
  · apply (ModuleCat.mono_iff_injective (H.map jM)).mp inferInstance
    rw [map_zero]
    change (H.map iAM ≫ H.map jM) y = 0
    rw [← H.map_comp, hAM, H.map_comp]
    change H.map iIM (H.map jA y) = 0
    rw [hy]
    exact hvM

theorem finiteHomologyType_subcomplexOpenNeighborhood (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) :
    Homology.finiteHomologyType k (TopCat.of (subcomplexOpenNeighborhood K L)) := by
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hL).to_subtype
  exact (Homology.finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (subcomplexOpenNeighborhood K L)) (Y := TopCat.of L.space)
    (subcomplexOpenNeighborhoodHomotopyEquiv hL)).mpr
    (SimplicialComplex.finiteHomologyType_geometricSpace L k)

theorem finiteHomologyType_subcomplexOpenNeighborhood_inter (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces) :
    Homology.finiteHomologyType k
      (TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space)) :=
          by
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hL).to_subtype
  exact (Homology.finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set K.space))
    (Y := TopCat.of (intersectionComplex L M).space)
    (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM)).mpr
    (SimplicialComplex.finiteHomologyType_geometricSpace (intersectionComplex L M) k)

theorem bettiNumber_union_le (k : Type) [Field k]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ) :
    Homology.bettiNumber k (TopCat.of K.space) (n + 1) ≤
      Homology.bettiNumber k (TopCat.of L.space) (n + 1) +
      Homology.bettiNumber k (TopCat.of M.space) (n + 1) +
      Homology.bettiNumber k (TopCat.of (intersectionComplex L M).space) n := by
  have h := Homology.bettiNumber_union_le k (TopCat.of K.space)
    (subcomplexOpenNeighborhood K L) (subcomplexOpenNeighborhood K M)
    (isOpen_subcomplexOpenNeighborhood K L) (isOpen_subcomplexOpenNeighborhood K M)
    (subcomplexOpenNeighborhood_union hL hM hcover)
    (finiteHomologyType_subcomplexOpenNeighborhood k hL)
    (finiteHomologyType_subcomplexOpenNeighborhood k hM)
    (finiteHomologyType_subcomplexOpenNeighborhood_inter k hL hM) n
  rw [Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K L)) (Y := TopCat.of L.space)
      (subcomplexOpenNeighborhoodHomotopyEquiv hL),
    Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K M)) (Y := TopCat.of M.space)
      (subcomplexOpenNeighborhoodHomotopyEquiv hM),
    Homology.bettiNumber_eq_of_homotopyEquiv k
      (X := TopCat.of (subcomplexOpenNeighborhood K L ∩ subcomplexOpenNeighborhood K M : Set
          K.space))
      (Y := TopCat.of (intersectionComplex L M).space)
      (subcomplexOpenNeighborhoodInterHomotopyEquiv hL hM)] at h
  exact h

theorem bettiOne_union_le (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) :
    Homology.bettiOne K.space ≤ Homology.bettiOne L.space + Homology.bettiOne M.space +
      Homology.bettiNumber ℚ (TopCat.of (intersectionComplex L M).space) 0 :=
  bettiNumber_union_le ℚ hL hM hcover 0

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

theorem exists_mem_inter_of_maps_eq {k : Type} [Ring k] (R : ModuleCat k)
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of L.space)))
    (w : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj (TopCat.of M.space)))
    (hzw : (((singularHomologyFunctor (ModuleCat k) n).obj R).map
      (TopCat.ofHom (subcomplexInclusion hL))) z =
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion hM))) w) :
    ∃ y : (((singularHomologyFunctor (ModuleCat k) n).obj R).obj
        (TopCat.of (intersectionComplex L M).space)),
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := L) (L := intersectionComplex L M)
          (fun _ hs => hs.1)))) y = z ∧
      (((singularHomologyFunctor (ModuleCat k) n).obj R).map
        (TopCat.ofHom (subcomplexInclusion (K := M) (L := intersectionComplex L M)
          (fun _ hs => hs.2)))) y = w := by
  let H := (singularHomologyFunctor (ModuleCat k) n).obj R
  let U := subcomplexOpenNeighborhood K L
  let V := subcomplexOpenNeighborhood K M
  let A := intersectionComplex L M
  let jL : TopCat.of L.space ⟶ TopCat.of U :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hL)
  let jM : TopCat.of M.space ⟶ TopCat.of V :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInclusion hM)
  let jA : TopCat.of A.space ⟶ TopCat.of (U ∩ V : Set K.space) :=
    TopCat.ofHom (subcomplexOpenNeighborhoodInterInclusion hL hM)
  let iL : TopCat.of U ⟶ TopCat.of K.space :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iM : TopCat.of V ⟶ TopCat.of K.space :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iIL := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ U from Set.inter_subset_left)
  let iIM := Homology.subspaceInclusion (TopCat.of K.space)
    (show U ∩ V ⊆ V from Set.inter_subset_right)
  let iAL := TopCat.ofHom (subcomplexInclusion (K := L) (L := A) (fun _ hs => hs.1))
  let iAM := TopCat.ofHom (subcomplexInclusion (K := M) (L := A) (fun _ hs => hs.2))
  let _ : IsIso (H.map jL) := isIso_subcomplexOpenNeighborhoodInclusion_map R hL n
  let _ : IsIso (H.map jM) := isIso_subcomplexOpenNeighborhoodInclusion_map R hM n
  let _ : IsIso (H.map jA) :=
    isIso_subcomplexOpenNeighborhoodInterInclusion_map R hL hM n
  have hLK : jL ≫ iL = TopCat.ofHom (subcomplexInclusion hL) := by
    ext x
    rfl
  have hMK : jM ≫ iM = TopCat.ofHom (subcomplexInclusion hM) := by
    ext x
    rfl
  have hAL : iAL ≫ jL = jA ≫ iIL := by
    ext x
    rfl
  have hAM : iAM ≫ jM = jA ≫ iIM := by
    ext x
    rfl
  have hzwUV : H.map iL (H.map jL z) = H.map iM (H.map jM w) := by
    change (H.map jL ≫ H.map iL) z = (H.map jM ≫ H.map iM) w
    rw [← H.map_comp, ← H.map_comp, hLK, hMK]
    exact hzw
  obtain ⟨v, hvL, hvM⟩ := Homology.exists_intersection_preimage_of_inclusion_maps_eq
    (TopCat.of K.space) U V R (isOpen_subcomplexOpenNeighborhood K L)
      (isOpen_subcomplexOpenNeighborhood K M) (subcomplexOpenNeighborhood_union hL hM hcover)
      n (H.map jL z) (H.map jM w) hzwUV
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (H.map jA)).mp inferInstance v
  refine ⟨y, ?_, ?_⟩
  · apply (ModuleCat.mono_iff_injective (H.map jL)).mp inferInstance
    change (H.map iAL ≫ H.map jL) y = H.map jL z
    rw [← H.map_comp, hAL, H.map_comp]
    change H.map iIL (H.map jA y) = H.map jL z
    rw [hy]
    exact hvL
  · apply (ModuleCat.mono_iff_injective (H.map jM)).mp inferInstance
    change (H.map iAM ≫ H.map jM) y = H.map jM w
    rw [← H.map_comp, hAM, H.map_comp]
    change H.map iIM (H.map jA y) = H.map jM w
    rw [hy]
    exact hvM

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology CategoryTheory

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_cycle_inter_of_boundary_difference
    {K L M : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hL : L.faces ⊆ K.faces) (hM : M.faces ⊆ K.faces)
    (hcover : K.faces ⊆ L.faces ∪ M.faces)
    (z w : (integralSingularChains E).X 1) (b : (integralSingularChains E).X 2)
    (hz : z ∈ integralSingularChainsIn 1 L.space)
    (hzc : (integralSingularChains E).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 M.space)
    (hwc : (integralSingularChains E).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 K.space)
    (hbd : (integralSingularChains E).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (intersectionComplex L M).space,
      (integralSingularChains E).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 L.space,
          (integralSingularChains E).d 2 1 d = z - v := by
  rw [integralSingularChainsIn_eq_range] at hz hw hb
  obtain ⟨zL, hzL⟩ := hz
  obtain ⟨wM, hwM⟩ := hw
  obtain ⟨bK, hbK⟩ := hb
  let cz : integralSingularCycles 0 L.space :=
    ⟨zL, integralSingularChains_d_eq_zero_of_inclusion (by rw [hzL]; exact hzc)⟩
  let cw : integralSingularCycles 0 M.space :=
    ⟨wM, integralSingularChains_d_eq_zero_of_inclusion (by rw [hwM]; exact hwc)⟩
  let iz := subcomplexInclusion hL
  let iw := subcomplexInclusion hM
  let czK : integralSingularCycles 0 K.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iz cz⟩
  let cwK : integralSingularCycles 0 K.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iw cw⟩
  have heq : integralSingularHomologyMap 1 iz (integralOneCycleClass cz) =
      integralSingularHomologyMap 1 iw (integralOneCycleClass cw) := by
    rw [integralOneCycleClass_map iz cz czK rfl, integralOneCycleClass_map iw cw cwK rfl,
      integralOneCycleClass_eq_iff]
    refine ⟨bK, integralSingularChainInclusion_injective 1 K.space ?_⟩
    rw [integralSingularChainMap_boundary, hbK, hbd, map_sub]
    change z - w =
      (integralSingularChainMap (singularSubspaceInclusion K.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion (space_mono_of_faces_subset hL),
            continuous_inclusion (space_mono_of_faces_subset hL)⟩).f 1 zL) -
      (integralSingularChainMap (singularSubspaceInclusion K.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion (space_mono_of_faces_subset hM),
            continuous_inclusion (space_mono_of_faces_subset hM)⟩).f 1 wM)
    rw [integralSingularChainMap_inclusion_apply, integralSingularChainMap_inclusion_apply,
      hzL, hwM]
  obtain ⟨a, ha, _⟩ := exists_mem_inter_of_maps_eq integralSingularCoefficients
    hL hM hcover 1 (integralOneCycleClass cz) (integralOneCycleClass cw) heq
  obtain ⟨cv, rfl⟩ := integralOneCycleClass_surjective a
  let iv := subcomplexInclusion (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1)
  have hJL : (intersectionComplex L M).space ⊆ L.space :=
    space_mono_of_faces_subset (K := L) (L := intersectionComplex L M) (fun _ hs => hs.1)
  let cvL : integralSingularCycles 0 L.space :=
    ⟨_, integralSingularChainMap_mem_integralSingularCycles iv cv⟩
  have hvz : integralOneCycleClass cvL = integralOneCycleClass cz :=
    (integralOneCycleClass_map iv cv cvL rfl).symm.trans ha
  obtain ⟨dL, hdL⟩ := (integralOneCycleClass_eq_iff cz cvL).mp hvz.symm
  refine ⟨(integralSingularChainMap
    (singularSubspaceInclusion (intersectionComplex L M).space)).f 1 cv.val, ?_,
    integralSingularChains_d_inclusion_eq_zero cv.property,
    (integralSingularChainMap (singularSubspaceInclusion L.space)).f 2 dL, ?_, ?_⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨cv.val, rfl⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨dL, rfl⟩
  · rw [← integralSingularChainMap_boundary, hdL, map_sub]
    change (integralSingularChainMap (singularSubspaceInclusion L.space)).f 1 zL -
      (integralSingularChainMap (singularSubspaceInclusion L.space)).f 1
        ((integralSingularChainMap
          ⟨inclusion hJL, continuous_inclusion hJL⟩).f 1 cv.val) = _
    rw [integralSingularChainMap_inclusion_apply, hzL]

theorem exists_cycle_frontier_of_boundary_difference {S A : Set E}
    (hS : IsPolyhedron S) (hA : IsOpen A)
    (z w : (integralSingularChains E).X 1) (b : (integralSingularChains E).X 2)
    (hz : z ∈ integralSingularChainsIn 1 (A ∩ S))
    (hzc : (integralSingularChains E).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 (A \ S))
    (hwc : (integralSingularChains E).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 A)
    (hbd : (integralSingularChains E).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (frontier S ∩ A),
      (integralSingularChains E).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 S, (integralSingularChains E).d 2 1 d = z - v := by
  classical
  obtain ⟨Cz, hCz, hCzA, hzC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hz
  obtain ⟨Cw, hCw, hCwA, hwC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 1 hw
  obtain ⟨Cb, hCb, hCbA, hbC⟩ := exists_isCompact_support_of_mem_integralSingularChainsIn 2 hb
  obtain ⟨P, hP, hCP, hPA⟩ := exists_isPolyhedron_neighborhood ((hCz.union hCw).union hCb) hA
    (union_subset (union_subset (hCzA.trans inter_subset_left)
      (hCwA.trans sdiff_subset)) hCbA)
  have hzP : Cz ⊆ P := (subset_union_left.trans subset_union_left).trans
    (hCP.trans interior_subset)
  have hwP : Cw ⊆ P := (subset_union_right.trans subset_union_left).trans
    (hCP.trans interior_subset)
  have hbP : Cb ⊆ P := subset_union_right.trans (hCP.trans interior_subset)
  obtain ⟨K, hKfin, hKP⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hR, hRfin, hRL⟩ := exists_isSubdivision_restrict_space K (hP.inter hS)
    (inter_subset_left.trans hKP.ge)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space = P := hR.space_eq.trans hKP
  let L := restrict R (P ∩ S)
  let M := subcomplexGeneratedBy R L.facesᶜ
  have hL : L.faces ⊆ R.faces := restrict_faces_subset R _
  have hM : M.faces ⊆ R.faces := subcomplexGeneratedBy_faces_subset R _
  have hLS : L.space ⊆ S := hRL.le.trans inter_subset_right
  have hMC : M.space = closure (P \ S) := by
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy R R L subset_rfl hL,
      hRP, hRL]
    congr 1
    exact Set.ext fun x => by simp only [mem_sdiff, mem_inter_iff]; tauto
  have hcover : R.faces ⊆ L.faces ∪ M.faces := by
    intro s hs
    by_cases hsL : s ∈ L.faces
    · exact Or.inl hsL
    · exact Or.inr ⟨s, ⟨hs, hsL⟩, Subset.rfl, R.nonempty_of_mem_faces hs⟩
  have hzL : z ∈ integralSingularChainsIn 1 L.space := by
    apply integralSingularChainsIn_mono 1 _ hzC
    intro x hx
    rw [hRL]
    exact ⟨hzP hx, (hCzA hx).2⟩
  have hwM : w ∈ integralSingularChainsIn 1 M.space := by
    apply integralSingularChainsIn_mono 1 _ hwC
    intro x hx
    rw [hMC]
    exact subset_closure ⟨hwP hx, (hCwA hx).2⟩
  have hbR : b ∈ integralSingularChainsIn 2 R.space := by
    rw [hRP]
    exact integralSingularChainsIn_mono 2 hbP hbC
  obtain ⟨v, hv, hvc, d, hd, hbd⟩ := exists_cycle_inter_of_boundary_difference
    hL hM hcover z w b hzL hzc hwM hwc hbR hbd
  refine ⟨v, integralSingularChainsIn_mono 1 ?_ hv, hvc,
    d, integralSingularChainsIn_mono 2 hLS hd, hbd⟩
  intro x hx
  have hxL := space_mono_of_faces_subset (K := L) (L := intersectionComplex L M)
    (fun _ hs => hs.1) hx
  have hxM := space_mono_of_faces_subset (K := M) (L := intersectionComplex L M)
    (fun _ hs => hs.2) hx
  have hxP : x ∈ P := (hRL.le hxL).1
  refine ⟨?_, hPA hxP⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (hLS hxL), ?_⟩
  rw [hMC] at hxM
  exact closure_mono (fun _ hy => by exact hy.2) hxM

namespace SpineCarrier

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_frontier_cycle_of_homologous_cycles {S A : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hA : IsOpen A)
    (z w : (integralSingularChains E3).X 1) (b : (integralSingularChains E3).X 2)
    (hz : z ∈ integralSingularChainsIn 1 (A ∩ interior S))
    (hzc : (integralSingularChains E3).d 1 0 z = 0)
    (hw : w ∈ integralSingularChainsIn 1 (A \ S))
    (hwc : (integralSingularChains E3).d 1 0 w = 0)
    (hb : b ∈ integralSingularChainsIn 2 A)
    (hbd : (integralSingularChains E3).d 2 1 b = z - w) :
    ∃ v ∈ integralSingularChainsIn 1 (frontier S ∩ A),
      (integralSingularChains E3).d 1 0 v = 0 ∧
        ∃ d ∈ integralSingularChainsIn 2 S, (integralSingularChains E3).d 2 1 d = z - v := by
  exact exists_cycle_frontier_of_boundary_difference hS.isPolyhedron hA z w b
    (integralSingularChainsIn_mono 1 (inter_subset_inter_right A interior_subset) hz)
    hzc hw hwc hb hbd

end SpineCarrier

end DifferentialGeometry.Topology.PiecewiseLinear
