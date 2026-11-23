module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.TransverseHeight

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem HasPLCrossingAt.image_homeomorph [FiniteDimensional ℝ E]
    {A B : Set E} {x : E} (hAB : HasPLCrossingAt A B x) (h : E ≃ₜ E)
    (hh : IsPLHomeomorphOn h univ univ) : HasPLCrossingAt (h '' A) (h '' B) (h x) := by
  have himage := hAB.image_openPartialHomeomorph h.toOpenPartialHomeomorph
    hh.isPiecewiseAffineOn (mem_univ x)
  change HasPLCrossingAt (h '' (univ ∩ A)) (h '' (univ ∩ B)) (h x) at himage
  simpa only [univ_inter] using himage

theorem hasPLCrossingAt_image_homeomorph_iff [FiniteDimensional ℝ E]
    {A B : Set E} {x : E} (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ) :
    HasPLCrossingAt (h '' A) (h '' B) (h x) ↔ HasPLCrossingAt A B x := by
  constructor
  · intro himage
    have horiginal := himage.image_homeomorph h.symm hh.homeomorph_symm
    simpa only [image_image, h.symm_apply_apply, image_id'] using horiginal
  · exact fun hAB => hAB.image_homeomorph h hh

private theorem singleton_mem_nhdsWithin_image_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (S : Set X) (x : X) :
    {h x} ∈ 𝓝[h '' S] (h x) ↔ {x} ∈ 𝓝[S] x := by
  rw [← h.isEmbedding.map_nhdsWithin_eq]
  change h ⁻¹' {h x} ∈ 𝓝[S] x ↔ {x} ∈ 𝓝[S] x
  have hpre : h ⁻¹' {h x} = {x} := by
    ext y
    exact h.injective.eq_iff
  rw [hpre]

theorem mem_heightSingularPoints_image_iff [FiniteDimensional ℝ E]
    (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ)
    {S : Set E} {ℓ ℓ' : E → ℝ} (hℓ : ∀ x, ℓ' (h x) = ℓ x) (x : E) :
    h x ∈ heightSingularPoints (h '' S) ℓ' ↔ x ∈ heightSingularPoints S ℓ := by
  have hplane : h '' {y | ℓ y = ℓ x} = {y | ℓ' y = ℓ' (h x)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ℓ' (h z) = ℓ' (h x)
      rw [hℓ z, hℓ x]
      exact hz
    · intro hy
      refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      change ℓ (h.symm y) = ℓ x
      rw [← hℓ (h.symm y), h.apply_symm_apply, ← hℓ x]
      exact hy
  have hlevel : h '' (S ∩ {y | ℓ y = ℓ x}) =
      (h '' S) ∩ {y | ℓ' y = ℓ' (h x)} := by
    rw [image_inter h.injective, hplane]
  change (h x ∈ h '' S ∧ ¬ HasPLCrossingAt (h '' S) {y | ℓ' y = ℓ' (h x)} (h x) ∧
      ¬ {h x} ∈ 𝓝[(h '' S) ∩ {y | ℓ' y = ℓ' (h x)}] (h x)) ↔
    (x ∈ S ∧ ¬ HasPLCrossingAt S {y | ℓ y = ℓ x} x ∧
      ¬ {x} ∈ 𝓝[S ∩ {y | ℓ y = ℓ x}] x)
  rw [← hlevel, ← hplane, hasPLCrossingAt_image_homeomorph_iff h hh,
    singleton_mem_nhdsWithin_image_iff, h.injective.mem_set_image]

theorem heightSingularPoints_image [FiniteDimensional ℝ E]
    (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ)
    {S : Set E} {ℓ ℓ' : E → ℝ} (hℓ : ∀ x, ℓ' (h x) = ℓ x) :
    heightSingularPoints (h '' S) ℓ' = h '' heightSingularPoints S ℓ := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [mem_heightSingularPoints_image_iff h hh hℓ, h.injective.mem_set_image]

theorem heightIndex_image [FiniteDimensional ℝ E]
    (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ)
    {S : Set E} {ℓ ℓ' : E → ℝ} (hℓ : ∀ x, ℓ' (h x) = ℓ x) :
    heightIndex (h '' S) ℓ' = heightIndex S ℓ := by
  let e : heightSingularPoints S ℓ ≃ heightSingularPoints (h '' S) ℓ' :=
    { toFun := fun x => ⟨h x, (mem_heightSingularPoints_image_iff h hh hℓ x).mpr x.property⟩
      invFun := fun y => ⟨h.symm y, (mem_heightSingularPoints_image_iff h hh hℓ (h.symm y)).mp
        (by simpa only [h.apply_symm_apply] using y.property)⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (h.apply_symm_apply y) }
  unfold heightIndex
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  change (levelPolygons (h '' S) ℓ' (ℓ' (h p))).encard - 1 =
    (levelPolygons S ℓ (ℓ p)).encard - 1
  rw [hℓ p, encard_levelPolygons_image h hh (fun x _ => hℓ x)]

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eventually_exists_homeomorph_adjust_height_preserving_submodule
    (P : Submodule ℝ E) (ℓ : E →L[ℝ] ℝ) {d : E} (hd : d ∈ P) (hℓd : ℓ d = 1)
    {G : E → E} (hG : IsPiecewiseAffineOn G univ) {k : NNReal} (hGlip : LipschitzWith k G) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ g : E ≃ₜ E,
      IsPLHomeomorphOn g univ univ ∧ g 0 = 0 ∧ g '' (P : Set E) = P ∧
      ∀ x, ℓ (g x) = ℓ x + (f - ℓ) (G x) - (f - ℓ) (G 0) := by
  obtain ⟨δ, hδ, hkδ⟩ := exists_pos_mul_lt (a := (1 : ℝ)) zero_lt_one ((k : ℝ) * ‖d‖)
  filter_upwards [Metric.ball_mem_nhds ℓ hδ] with f hf
  have hfδ : ‖f - ℓ‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hf
  let φ : E → ℝ := fun x => (f - ℓ) (G x) - (f - ℓ) (G 0)
  have hφpl : IsPiecewiseAffineOn φ univ :=
    hG.affine_comp ((f - ℓ).toLinearMap.toAffineMap - AffineMap.const ℝ E ((f - ℓ) (G 0)))
  have hφlip : LipschitzWith (‖f - ℓ‖₊ * k) φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [φ, dist_sub_right, Function.comp_apply] using ((f - ℓ).lipschitzWith.comp
        hGlip).dist_le_mul x y
  have hvpl : IsPiecewiseAffineOn (fun x => φ x • d) univ :=
    hφpl.affine_comp (LinearMap.toSpanSingleton ℝ E d).toAffineMap
  have hvlip : LipschitzWith ((‖f - ℓ‖₊ * k) * ‖d‖₊) (fun x => φ x • d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm]
    have hbound := hφlip.dist_le_mul x y
    rw [dist_eq_norm] at hbound
    calc ‖φ x - φ y‖ * ‖d‖ ≤ (((‖f - ℓ‖₊ * k : NNReal) : ℝ) * dist x y) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = ((‖f - ℓ‖₊ * k : NNReal) : ℝ) * ‖d‖ * dist x y := by ring
  have hsmall : (‖f - ℓ‖₊ * k) * ‖d‖₊ < 1 := by
    change (‖f - ℓ‖ * (k : ℝ)) * ‖d‖ < 1
    calc (‖f - ℓ‖ * (k : ℝ)) * ‖d‖ = ((k : ℝ) * ‖d‖) * ‖f - ℓ‖ := by ring
      _ ≤ ((k : ℝ) * ‖d‖) * δ :=
        mul_le_mul_of_nonneg_left hfδ.le (mul_nonneg k.property (norm_nonneg _))
      _ < 1 := hkδ
  have hg := isPLHomeomorphOn_id_add_of_lipschitz hvpl hvlip hsmall
  let g := (Homeomorph.Set.univ E).symm.trans (hg.homeomorph.trans (Homeomorph.Set.univ E))
  have hzero : g 0 = 0 := by
    change 0 + ((f - ℓ) (G 0) - (f - ℓ) (G 0)) • d = 0
    rw [sub_self, zero_smul, add_zero]
  have hpoint : ∀ x, g x ∈ P ↔ x ∈ P := fun x => P.add_mem_iff_left (P.smul_mem (φ x) hd)
  have himage : g '' (P : Set E) = P := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hpoint x).mpr hx
    · intro y hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      exact (hpoint (g.symm y)).mp (by rwa [g.apply_symm_apply])
  refine ⟨g, hg, hzero, himage, fun x => ?_⟩
  change ℓ (x + φ x • d) = _
  rw [map_add, map_smul, hℓd, smul_eq_mul, mul_one]
  dsimp only [φ]
  ring

theorem eventually_hasPLCrossingAt_of_height_preserving_chart
    (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ) (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = 2) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) {d : E} (hd : d ∈ P) (hℓd : ℓ d ≠ 0)
    (hheight : ∀ᶠ y in 𝓝 0, ℓ (h y) = ℓ y + ℓ (h 0)) {S : Set E}
    (hS : ∀ᶠ y in 𝓝 (h 0), y ∈ S ↔ y ∈ h '' (P : Set E)) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, HasPLCrossingAt S {y | f y = f (h 0)} (h 0) := by
  obtain ⟨C, hC, -, hC0⟩ := exists_isHPolytope_subset_mem_nhds (x := (0 : E)) (U := univ)
      Filter.univ_mem
  have hzeroC : (0 : E) ∈ C := mem_of_mem_nhds hC0
  obtain ⟨G, k, hG, hGlip, hGC, -, -⟩ :=
    (hh.isPiecewiseAffineOn.mono_of_isPolyhedron hC.isPolyhedron (subset_univ
        C)).exists_lipschitz_extension
      hC.isPolyhedron isOpen_univ (subset_univ C)
  let u : E := (ℓ d)⁻¹ • d
  have huP : u ∈ P := P.smul_mem _ hd
  have hℓu : ℓ u = 1 := by
    dsimp only [u]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓd]
  have hcross : HasPLCrossingAt (P : Set E) {y | ℓ y = 0} 0 := by
    have hc := hasPLCrossingAt_affineSubspace_fiber P hP hdimE ℓ.toLinearMap hd hℓd 0
    change HasPLCrossingAt {y | y - 0 ∈ P} {y | ℓ y = ℓ 0} 0 at hc
    have hPeq : {y : E | y - 0 ∈ P} = (P : Set E) := by
      ext y
      simp only [mem_ofPred_eq, sub_zero, SetLike.mem_coe]
    rwa [hPeq, map_zero] at hc
  filter_upwards [eventually_exists_homeomorph_adjust_height_preserving_submodule P ℓ huP hℓu hG
      hGlip]
    with f hf
  obtain ⟨g, hg, hg0, hgP, hformula⟩ := hf
  let e : E ≃ₜ E := g.symm.trans h
  have he : IsPLHomeomorphOn e univ univ := hg.homeomorph_symm.trans hh
  have hgs0 : g.symm 0 = 0 := g.injective ((g.apply_symm_apply 0).trans hg0.symm)
  have he0 : e 0 = h 0 := by
    change h (g.symm 0) = h 0
    rw [hgs0]
  have hgsP : g.symm '' (P : Set E) = P := by
    calc g.symm '' (P : Set E) = g.symm '' (g '' (P : Set E)) :=
        congrArg (fun A : Set E => g.symm '' A) hgP.symm
      _ = P := by rw [image_image]; simp only [g.symm_apply_apply, image_id']
  have heP : e '' (P : Set E) = h '' (P : Set E) := by
    change (h ∘ g.symm) '' (P : Set E) = h '' (P : Set E)
    rw [image_comp, hgsP]
  have hinv : Filter.Tendsto h.symm (𝓝 (h 0)) (𝓝 0) := by
    simpa only [h.symm_apply_apply] using (h.symm.continuous.continuousAt (x := h 0)).tendsto
  have hnear : ∀ᶠ y in 𝓝 (h 0), h.symm y ∈ C ∧
      ℓ (h (h.symm y)) = ℓ (h.symm y) + ℓ (h 0) :=
    hinv.eventually (Filter.Eventually.and hC0 hheight)
  have hplane : ∀ᶠ y in 𝓝 (h 0), y ∈ e '' {z | ℓ z = 0} ↔ f y = f (h 0) := by
    filter_upwards [hnear] with y hy
    have hmem : y ∈ e '' {z | ℓ z = 0} ↔ ℓ (e.symm y) = 0 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [e.symm_apply_apply, mem_ofPred_eq] using hz
      · intro hz
        exact ⟨e.symm y, hz, e.apply_symm_apply y⟩
    rw [hmem]
    change ℓ (g (h.symm y)) = 0 ↔ f y = f (h 0)
    rw [hformula, hGC hy.1, hGC hzeroC, h.apply_symm_apply]
    simp only [sub_apply]
    have hhy : ℓ y = ℓ (h.symm y) + ℓ (h 0) := by
      simpa only [h.apply_symm_apply] using hy.2
    constructor <;> intro heq <;> linarith
  have htransport := hcross.image_homeomorph e he
  rw [heP, he0] at htransport
  exact htransport.congr (hS.mono fun _ hy => hy.symm) hplane


open Classical in
theorem hasPLCrossingAt_of_small_plHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) (ℓ : E →L[ℝ] ℝ)
    (hP : Module.finrank ℝ P = 2) (hdim : Module.finrank ℝ E = 3) {d : E}
    (hd : d ∈ P) (hℓd : ℓ d = 1)
    {a : E → E} (ha : IsPiecewiseAffineOn a univ) {k : NNReal}
    (halip : LipschitzWith k a) (hk : (‖ℓ‖₊ * k) * ‖d‖₊ < 1)
    (h : E ≃ₜ E) (hh : IsPLHomeomorphOn h univ univ)
    (hformula : ∀ x, h x = x + a x) :
    ∀ y ∈ h '' (P : Set E) ∩ (LinearMap.ker ℓ.toLinearMap : Set E),
      HasPLCrossingAt (h '' (P : Set E)) (LinearMap.ker ℓ.toLinearMap) y := by
  let b : E → E := fun x => ℓ (a x) • d
  have hb : IsPiecewiseAffineOn b univ :=
    (ha.affine_comp ℓ.toLinearMap.toAffineMap).affine_comp
      (LinearMap.toSpanSingleton ℝ E d).toAffineMap
  have hblip : LipschitzWith ((‖ℓ‖₊ * k) * ‖d‖₊) b := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (ℓ (a x) • d) (ℓ (a y) • d) ≤ _
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have hbound := (ℓ.lipschitzWith.comp halip).dist_le_mul x y
    rw [dist_eq_norm] at hbound
    calc ‖ℓ (a x) - ℓ (a y)‖ * ‖d‖ ≤
          ((‖ℓ‖₊ * k : NNReal) * dist x y) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm]; ring
  have hF := isPLHomeomorphOn_id_add_of_lipschitz hb hblip hk
  let F : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans (hF.homeomorph.trans (Homeomorph.Set.univ E))
  have hFP (x : E) : F x ∈ P ↔ x ∈ P :=
    P.add_mem_iff_left (P.smul_mem (ℓ (a x)) hd)
  have hFℓ (x : E) : ℓ (F x) = ℓ (h x) := by
    change ℓ (x + ℓ (a x) • d) = ℓ (h x)
    rw [hformula, map_add, map_smul, hℓd, smul_eq_mul, mul_one, map_add]
  let H : E ≃ₜ E := F.symm.trans h
  have hH : IsPLHomeomorphOn H univ univ := hF.homeomorph_symm.trans hh
  have hFinvP : F.symm '' (P : Set E) = P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hFP _).mp (by rwa [F.apply_symm_apply])
    · intro hx
      exact ⟨F x, (hFP x).mpr hx, F.symm_apply_apply x⟩
  have hHP : H '' (P : Set E) = h '' P := by
    change (h ∘ F.symm) '' (P : Set E) = h '' P
    rw [image_comp, hFinvP]
  have hHℓ (x : E) : ℓ (H x) = ℓ x := by
    change ℓ (h (F.symm x)) = ℓ x
    rw [← hFℓ, F.apply_symm_apply]
  have hHQ : H '' (LinearMap.ker ℓ.toLinearMap : Set E) =
      LinearMap.ker ℓ.toLinearMap := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ℓ (H z) = 0
      rw [hHℓ]
      exact hz
    · intro hx
      refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
      change ℓ (H.symm x) = 0
      rw [← hHℓ, H.apply_symm_apply]
      exact hx
  intro y hy
  have hxP : H.symm y ∈ P := by
    obtain ⟨z, hz, heq⟩ := hHP.symm ▸ hy.1
    rwa [← heq, H.symm_apply_apply]
  have hxQ : ℓ (H.symm y) = 0 := by
    rw [← hHℓ, H.apply_symm_apply]
    exact hy.2
  have hc : HasPLCrossingAt (P : Set E) (LinearMap.ker ℓ.toLinearMap) (H.symm y) := by
    have hℓdne : ℓ d ≠ 0 := by rw [hℓd]; exact one_ne_zero
    apply (hasPLCrossingAt_affineSubspace_fiber P hP hdim ℓ.toLinearMap hd hℓdne
      (H.symm y)).congr
    · exact Filter.Eventually.of_forall fun z => P.sub_mem_iff_left hxP
    · exact Filter.Eventually.of_forall fun z => by
        change ℓ z = ℓ (H.symm y) ↔ ℓ z = 0
        rw [hxQ]
  have hc' := hc.image_homeomorph H hH
  rwa [hHP, hHQ, H.apply_symm_apply] at hc'

end DifferentialGeometry.Topology.PiecewiseLinear

end
