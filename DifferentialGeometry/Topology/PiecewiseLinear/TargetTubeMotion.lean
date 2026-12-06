module

public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.PLModelCharts
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.AmbientExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.OrientedTubeBicollar

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*}

noncomputable def bicollarInwardMap (g : E → ℝ) (a : ℝ) (x : E × ℝ) : E × ℝ :=
  (x.1, max x.2 (min (x.2 + g x.1) (min ((x.2 + a) / 2) (2 * x.2 + a))))

noncomputable def bicollarOutwardMap (g : E → ℝ) (a : ℝ) (x : E × ℝ) : E × ℝ :=
  (x.1, min x.2 (max (x.2 - g x.1) (max (2 * x.2 - a) ((x.2 - a) / 2))))

private theorem bicollar_height_le_iff (a u t s : ℝ) :
    max t (min (t + u) (min ((t + a) / 2) (2 * t + a))) ≤ s ↔
      t ≤ min s (max (s - u) (max (2 * s - a) ((s - a) / 2))) := by
  simp only [max_le_iff, min_le_iff, le_min_iff, le_max_iff]
  constructor
  · rintro ⟨h, h1 | h2 | h3⟩
    · exact ⟨h, Or.inl (by linarith)⟩
    · exact ⟨h, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨h, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨h, h1 | h2 | h3⟩
    · exact ⟨h, Or.inl (by linarith)⟩
    · exact ⟨h, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨h, Or.inr (Or.inr (by linarith))⟩

private theorem bicollar_height_lt_iff (a u t s : ℝ) :
    max t (min (t + u) (min ((t + a) / 2) (2 * t + a))) < s ↔
      t < min s (max (s - u) (max (2 * s - a) ((s - a) / 2))) := by
  simp only [max_lt_iff, min_lt_iff, lt_min_iff, lt_max_iff]
  constructor
  · rintro ⟨h, h1 | h2 | h3⟩
    · exact ⟨h, Or.inl (by linarith)⟩
    · exact ⟨h, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨h, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨h, h1 | h2 | h3⟩
    · exact ⟨h, Or.inl (by linarith)⟩
    · exact ⟨h, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨h, Or.inr (Or.inr (by linarith))⟩

theorem bicollarOutwardMap_bicollarInwardMap (g : E → ℝ) (a : ℝ) (x : E × ℝ) :
    bicollarOutwardMap g a (bicollarInwardMap g a x) = x := by
  refine Prod.ext rfl ?_
  apply le_antisymm
  · exact le_of_not_gt fun h =>
      (lt_irrefl _) ((bicollar_height_lt_iff a (g x.1) x.2 _).mpr h)
  · exact (bicollar_height_le_iff a (g x.1) x.2 _).mp le_rfl

theorem bicollarInwardMap_bicollarOutwardMap (g : E → ℝ) (a : ℝ) (x : E × ℝ) :
    bicollarInwardMap g a (bicollarOutwardMap g a x) = x := by
  refine Prod.ext rfl ?_
  apply le_antisymm
  · exact (bicollar_height_le_iff a (g x.1) _ x.2).mpr le_rfl
  · exact le_of_not_gt fun h =>
      (lt_irrefl _) ((bicollar_height_lt_iff a (g x.1) _ x.2).mp h)

@[simp]
theorem bicollarInwardMap_fst (g : E → ℝ) (a : ℝ) (x : E × ℝ) :
    (bicollarInwardMap g a x).1 = x.1 := rfl

theorem bicollarInwardMap_eq_self_of_le (g : E → ℝ) {a : ℝ} {x : E × ℝ}
    (hx : a ≤ x.2) : bicollarInwardMap g a x = x := by
  refine Prod.ext rfl ?_
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

theorem bicollarInwardMap_eq_self_of_le_neg (g : E → ℝ) {a : ℝ} {x : E × ℝ}
    (hx : x.2 ≤ -a) : bicollarInwardMap g a x = x := by
  refine Prod.ext rfl ?_
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

theorem bicollarInwardMap_eq_self_of_eq_zero {g : E → ℝ} (a : ℝ) {x : E × ℝ}
    (hx : g x.1 = 0) : bicollarInwardMap g a x = x := by
  refine Prod.ext rfl ?_
  change max x.2 (min (x.2 + g x.1) _) = x.2
  rw [hx, add_zero, max_eq_left (min_le_left _ _)]

theorem bicollarInwardMap_eq_self_of_le_abs (g : E → ℝ) {a : ℝ} {x : E × ℝ}
    (hx : a ≤ |x.2|) : bicollarInwardMap g a x = x := by
  rcases le_abs.mp hx with hx | hx
  · exact bicollarInwardMap_eq_self_of_le g hx
  · exact bicollarInwardMap_eq_self_of_le_neg g (by linarith)

theorem bicollarInwardMap_eqOn (g : E → ℝ) (a : ℝ) :
    EqOn (bicollarInwardMap g a) id {x | g x.1 ≠ 0 ∧ |x.2| < a}ᶜ := by
  intro x hx
  by_cases hg : g x.1 = 0
  · exact bicollarInwardMap_eq_self_of_eq_zero a hg
  · exact bicollarInwardMap_eq_self_of_le_abs g (not_lt.mp fun ht => hx ⟨hg, ht⟩)

theorem le_bicollarInwardMap_snd (g : E → ℝ) (a : ℝ) (x : E × ℝ) :
    x.2 ≤ (bicollarInwardMap g a x).2 := le_max_left _ _

theorem bicollarInwardMap_snd_pos {g : E → ℝ} {a : ℝ} (ha : 0 < a) {x : E × ℝ}
    (hx : 0 ≤ x.2) (hg : 0 < g x.1) : 0 < (bicollarInwardMap g a x).2 := by
  exact (lt_min (by linarith) (lt_min (by linarith) (by linarith))).trans_le
    (le_max_right _ _)

theorem bicollarInwardMap_snd_eq_zero_iff {g : E → ℝ} {a : ℝ} (ha : 0 < a)
    {x : E × ℝ} (hg : 0 ≤ g x.1) (hx : 0 ≤ x.2) :
    (bicollarInwardMap g a x).2 = 0 ↔ x.2 = 0 ∧ g x.1 = 0 := by
  constructor
  · intro h
    refine ⟨le_antisymm (h ▸ le_bicollarInwardMap_snd g a x) hx, ?_⟩
    by_contra hne
    have := bicollarInwardMap_snd_pos ha hx (lt_of_le_of_ne hg (Ne.symm hne))
    rw [h] at this
    exact (lt_irrefl _) this
  · rintro ⟨ht, hg⟩
    rw [bicollarInwardMap_eq_self_of_eq_zero a hg, ht]

theorem bicollarInwardMap_mapsTo_prod_Icc (g : E → ℝ) {a b c : ℝ} (hab : a ≤ b)
    (B : Set E) : MapsTo (bicollarInwardMap g a) (B ×ˢ Icc c b) (B ×ˢ Icc c b) := by
  intro x hx
  refine ⟨hx.1, hx.2.1.trans (le_bicollarInwardMap_snd g a x), ?_⟩
  exact max_le hx.2.2 ((min_le_right _ _).trans
    ((min_le_left _ _).trans (by linarith [hx.2.2])))

theorem bicollarOutwardMap_mapsTo_prod_Icc (g : E → ℝ) {a b c : ℝ} (hac : c ≤ -a)
    (B : Set E) : MapsTo (bicollarOutwardMap g a) (B ×ˢ Icc c b) (B ×ˢ Icc c b) := by
  intro x hx
  refine ⟨hx.1, ?_, (min_le_left _ _).trans hx.2.2⟩
  apply (bicollar_height_le_iff a (g x.1) c x.2).mp
  change (bicollarInwardMap g a (x.1, c)).2 ≤ x.2
  rw [bicollarInwardMap_eq_self_of_le_neg g hac]
  exact hx.2.1

noncomputable def bicollarInwardHomeomorph [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) (a : ℝ) : (E × ℝ) ≃ₜ (E × ℝ) where
  toFun := bicollarInwardMap g a
  invFun := bicollarOutwardMap g a
  left_inv := bicollarOutwardMap_bicollarInwardMap g a
  right_inv := bicollarInwardMap_bicollarOutwardMap g a
  continuous_toFun := by unfold bicollarInwardMap; fun_prop
  continuous_invFun := by unfold bicollarOutwardMap; fun_prop

theorem isPiecewiseAffineOn_bicollarInwardMap [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → ℝ} (hg : IsPiecewiseAffineOn g univ) (a : ℝ) :
    IsPiecewiseAffineOn (bicollarInwardMap g a) univ := by
  have hfst : IsPiecewiseAffineOn (Prod.fst : E × ℝ → E) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ E ℝ).toAffineMap isOpen_univ
  have hsnd : IsPiecewiseAffineOn (Prod.snd : E × ℝ → ℝ) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ E ℝ).toAffineMap isOpen_univ
  have hgfst : IsPiecewiseAffineOn (fun x : E × ℝ => g x.1) univ := by
    simpa only [preimage_univ, inter_univ, Function.comp_def] using hg.comp hfst
  let A : (E × ℝ) →ᵃ[ℝ] ℝ :=
    (1 / 2 : ℝ) • ((LinearMap.snd ℝ E ℝ).toAffineMap + AffineMap.const ℝ (E × ℝ) a)
  have hA : IsPiecewiseAffineOn (fun x : E × ℝ => (x.2 + a) / 2) univ := by
    convert isPiecewiseAffineOn_of_affine A isOpen_univ using 1
    ext x
    change (x.2 + a) / 2 = (1 / 2 : ℝ) * (x.2 + a)
    ring
  let B : (E × ℝ) →ᵃ[ℝ] ℝ :=
    (2 : ℝ) • (LinearMap.snd ℝ E ℝ).toAffineMap + AffineMap.const ℝ (E × ℝ) a
  have hB : IsPiecewiseAffineOn (fun x : E × ℝ => 2 * x.2 + a) univ :=
    isPiecewiseAffineOn_of_affine B isOpen_univ
  exact hfst.prod_mk (hsnd.max ((hsnd.add hgfst).min (hA.min hB)))

theorem isPLHomeomorphOn_bicollarInwardMap [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → ℝ} (hg : IsPiecewiseAffineOn g univ) (a : ℝ) :
    IsPLHomeomorphOn (bicollarInwardMap g a) univ univ := by
  let H := bicollarInwardHomeomorph (continuousOn_univ.mp hg.continuousOn) a
  have hpl : IsPiecewiseAffineOn H univ := isPiecewiseAffineOn_bicollarInwardMap hg a
  have hinv : IsPiecewiseAffineOn H.symm univ :=
    IsPiecewiseAffineOn.symm (e := H.toOpenPartialHomeomorph) hpl
  have hbij : BijOn H univ univ :=
    ⟨mapsTo_univ _ _, H.injective.injOn, fun y _ =>
      ⟨H.symm y, mem_univ _, H.apply_symm_apply y⟩⟩
  refine ⟨hbij, hpl, hinv.congr fun y hy => ?_⟩
  apply H.injective
  exact (hbij.invOn_invFunOn.2 hy).trans (H.apply_symm_apply y).symm

open Classical in
theorem IsPLHomeomorphOn.exists_relative_bicollar_inward_below [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B W R A : Set E} {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (-1 : ℝ) 1) W)
    (hW : IsPolyhedron W) (hR : IsPolyhedron R) (hBR : Disjoint B R)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) (hA : IsPolyhedron A) (hAB : A ⊆ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : E → E, IsPLHomeomorphOn f (W ∪ R) (W ∪ R) ∧ EqOn f id (A ∪ R) ∧
      MapsTo f (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ ρ '' (B ×ˢ Icc (0 : ℝ) 1), f x ∈ B ↔ x ∈ A) ∧
      EqOn f id (ρ '' (A ×ˢ Icc (-1 : ℝ) 1)) ∧ EqOn f id Wᶜ ∧
      ∀ x ∈ W, δ ≤ |(Function.invFunOn ρ (B ×ˢ Icc (-1 : ℝ) 1) x).2| → f x = x := by
  let U := B ×ˢ Icc (-1 : ℝ) 1
  let τ := Function.invFunOn ρ U
  have hτ : MapsTo τ W U := hρ.symm.bijOn.mapsTo
  have hleft : LeftInvOn τ ρ U := hρ.bijOn.invOn_invFunOn.1
  have hright : RightInvOn τ ρ W := hρ.bijOn.invOn_invFunOn.2
  have hBW : B ⊆ W := fun x hx =>
    hbottom x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num, by norm_num⟩
  have hτbottom : ∀ x ∈ B, τ x = (x, 0) := by
    intro x hx
    have h : τ (ρ (x, 0)) = (x, 0) := hleft ⟨hx, by norm_num, by norm_num⟩
    rwa [hbottom x hx] at h
  have hboundary : ∀ z ∈ U, ρ z ∈ B ↔ z.2 = 0 := by
    intro z hz
    constructor
    · intro hB
      have heq : z = (ρ z, 0) := hρ.bijOn.injOn hz
        ⟨hB, by norm_num, by norm_num⟩ (hbottom _ hB).symm
      exact congrArg Prod.snd heq
    · intro hzero
      rw [show z = (z.1, 0) from Prod.ext rfl hzero, hbottom _ hz.1]
      exact hz.1
  have hheight : ∀ x ∈ W ∩ R, 0 < |(τ x).2| := by
    intro x hx
    apply abs_pos.mpr
    intro hzero
    have hxB : x ∈ B := by
      rw [← hright hx.1]
      exact (hboundary _ (hτ hx.1)).mpr hzero
    exact Set.disjoint_left.mp hBR hxB hx.2
  obtain ⟨r, hr, hrheight⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ W ∩ R, r ≤ |(τ x).2| := by
    by_cases hne : (W ∩ R).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (hW.isCompact.inter_right hR.isClosed).exists_isMinOn hne
        (hρ.isPiecewiseAffineOn_invFunOn.continuousOn.snd.abs.mono inter_subset_left)
      exact ⟨|(τ x).2|, hheight x hx, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  let a := min r (min δ 1)
  have ha : 0 < a := lt_min hr (lt_min hδ zero_lt_one)
  have haone : a ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have haδ : a ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hthin : ∀ x ∈ W ∩ R, a ≤ |(τ x).2| :=
    fun x hx => (min_le_left _ _).trans (hrheight x hx)
  obtain ⟨g, hg, hgpos, hgzero⟩ := hA.exists_nonneg_piecewiseAffine_zero_set
  let H := bicollarInwardMap g a
  let J := bicollarOutwardMap g a
  have hHU : MapsTo H U U := bicollarInwardMap_mapsTo_prod_Icc g haone B
  have hJU : MapsTo J U U := bicollarOutwardMap_mapsTo_prod_Icc g (by linarith) B
  let Q : E → E := ρ ∘ H ∘ τ
  have hQW : MapsTo Q W W := hρ.bijOn.mapsTo.comp (hHU.comp hτ)
  have hQpl : IsPiecewiseAffineOn Q W := by
    have hHτ : IsPiecewiseAffineOn (H ∘ τ) W := by
      have h := (isPiecewiseAffineOn_bicollarInwardMap hg a).comp
        hρ.isPiecewiseAffineOn_invFunOn
      simpa only [preimage_univ, inter_univ] using h
    have h := hρ.isPiecewiseAffineOn.comp hHτ
    have hinter : W ∩ (H ∘ τ) ⁻¹' U = W := inter_eq_left.mpr (hHU.comp hτ)
    rwa [hinter] at h
  have hQbij : BijOn Q W W := by
    refine ⟨hQW, ?_, ?_⟩
    · intro x hx y hy hxy
      apply hρ.symm.bijOn.injOn hx hy
      have h := hρ.bijOn.injOn (hHU (hτ hx)) (hHU (hτ hy)) hxy
      have := congrArg J h
      simpa only [J, H, bicollarOutwardMap_bicollarInwardMap] using this
    · intro y hy
      refine ⟨ρ (J (τ y)), hρ.bijOn.mapsTo (hJU (hτ hy)), ?_⟩
      change ρ (H (τ (ρ (J (τ y))))) = y
      rw [hleft (hJU (hτ hy))]
      exact (congrArg ρ (bicollarInwardMap_bicollarOutwardMap g a (τ y))).trans
        (hright hy)
  have hQR : EqOn Q id (W ∩ R) := by
    intro x hx
    change ρ (bicollarInwardMap g a (τ x)) = x
    rw [bicollarInwardMap_eq_self_of_le_abs g (hthin x hx)]
    exact hright hx.1
  have hQA : EqOn Q id A := by
    intro x hx
    change ρ (bicollarInwardMap g a (τ x)) = x
    rw [hτbottom x (hAB hx), bicollarInwardMap_eq_self_of_eq_zero a ((hgzero x).mpr hx)]
    exact hbottom x (hAB hx)
  let f := W.piecewise Q id
  have hfW : EqOn f Q W := W.piecewise_eqOn Q id
  have hfR : EqOn f id R := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [hfW hxW]
      exact hQR ⟨hxW, hx⟩
    · exact piecewise_eq_of_notMem W Q id hxW
  have hQhomeo := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hW hQpl hQbij
  have hf : IsPLHomeomorphOn f (W ∪ R) (W ∪ R) :=
    hQhomeo.piecewise hR.isPLHomeomorphOn_id hW hR hQR
      (hQR.image_eq.trans (image_id _))
  have hhalf : B ×ˢ Icc (0 : ℝ) 1 ⊆ U :=
    fun z hz => ⟨hz.1, (by linarith [hz.2.1]), hz.2.2⟩
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · rw [hfW (hBW (hAB hx))]
      exact hQA hx
    · exact hfR hx
  · rintro _ ⟨z, hz, rfl⟩
    rw [hfW (hρ.bijOn.mapsTo (hhalf hz))]
    change ρ (H (τ (ρ z))) ∈ ρ '' (B ×ˢ Icc (0 : ℝ) 1)
    rw [hleft (hhalf hz)]
    exact ⟨H z, bicollarInwardMap_mapsTo_prod_Icc g haone B hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hfW (hρ.bijOn.mapsTo (hhalf hz))]
    change ρ (H (τ (ρ z))) ∈ B ↔ ρ z ∈ A
    rw [hleft (hhalf hz), hboundary _ (hHU (hhalf hz))]
    rw [bicollarInwardMap_snd_eq_zero_iff ha (hgpos _) hz.2.1]
    constructor
    · rintro ⟨ht, hgz⟩
      rw [show z = (z.1, 0) from Prod.ext rfl ht, hbottom _ hz.1]
      exact (hgzero _).mp hgz
    · intro hzA
      have ht := (hboundary z (hhalf hz)).mp (hAB hzA)
      refine ⟨ht, (hgzero _).mpr ?_⟩
      rwa [show z = (z.1, 0) from Prod.ext rfl ht, hbottom _ hz.1] at hzA
  · rintro _ ⟨z, hz, rfl⟩
    have hzU : z ∈ U := ⟨hAB hz.1, hz.2⟩
    rw [hfW (hρ.bijOn.mapsTo hzU)]
    change ρ (H (τ (ρ z))) = ρ z
    rw [hleft hzU]
    exact congrArg ρ (bicollarInwardMap_eq_self_of_eq_zero a ((hgzero _).mpr hz.1))
  · intro x hx
    exact piecewise_eq_of_notMem W Q id hx
  · intro x hx hheight
    rw [hfW hx]
    change ρ (bicollarInwardMap g a (τ x)) = x
    rw [bicollarInwardMap_eq_self_of_le_abs g (haδ.trans hheight)]
    exact hright hx

theorem IsPLHomeomorphOn.exists_relative_bicollar_inward [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B W R A : Set E} {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (-1 : ℝ) 1) W)
    (hW : IsPolyhedron W) (hR : IsPolyhedron R) (hBR : Disjoint B R)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) (hA : IsPolyhedron A) (hAB : A ⊆ B) :
    ∃ f : E → E, IsPLHomeomorphOn f (W ∪ R) (W ∪ R) ∧ EqOn f id (A ∪ R) ∧
      MapsTo f (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ ρ '' (B ×ˢ Icc (0 : ℝ) 1), f x ∈ B ↔ x ∈ A) ∧
      EqOn f id (ρ '' (A ×ˢ Icc (-1 : ℝ) 1)) ∧ EqOn f id Wᶜ := by
  obtain ⟨f, hf, hfix, hmap, hB, hfib, hoff, -⟩ :=
    hρ.exists_relative_bicollar_inward_below hW hR hBR hbottom hA hAB zero_lt_one
  exact ⟨f, hf, hfix, hmap, hB, hfib, hoff⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_bicollar_protected_base {B W Z O : Set E} {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (-1 : ℝ) 1) W) (hB : IsPolyhedron B)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) (hZ : IsCompact Z)
    (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ (A : Set E) (δ : ℝ), IsPolyhedron A ∧ A ⊆ B ∧ Disjoint A Z ∧
      0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ B \ A, ∀ t ∈ Icc (-δ) δ, ρ (x, t) ∈ O := by
  obtain ⟨D, hD, hBD, hDZ⟩ :=
    exists_isPolyhedron_neighborhood (hB.isCompact.diff hO) hZ.isClosed.isOpen_compl
      fun x hx hxZ => hx.2 (hZO hxZ)
  let A := B ∩ D
  let C := B \ interior D
  have hCc : IsCompact C := hB.isCompact.diff isOpen_interior
  have hCO : C ⊆ O := by
    intro x hx
    by_contra hxO
    exact hx.2 (hBD ⟨hx.1, hxO⟩)
  obtain ⟨V, hVopen, hV⟩ :=
    continuousOn_iff'.mp hρ.isPiecewiseAffineOn.continuousOn O hO
  let Λ := (C ×ˢ Icc (-1 : ℝ) 1) \ V
  have hΛc : IsCompact Λ := (hCc.prod isCompact_Icc).diff hVopen
  have hΛpos : ∀ z ∈ Λ, 0 < |z.2| := by
    intro z hz
    apply abs_pos.mpr
    intro ht
    have hzO : ρ z ∈ O := by
      rw [show z = (z.1, 0) from Prod.ext rfl ht, hbottom _ hz.1.1.1]
      exact hCO hz.1.1
    have hmem : z ∈ ρ ⁻¹' O ∩ (B ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨hzO, hz.1.1.1, hz.1.2⟩
    rw [hV] at hmem
    exact hz.2 hmem.1
  obtain ⟨r, hr, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Λ, r ≤ |z.2| := by
    by_cases hne : Λ.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hΛc.exists_isMinOn hne continuous_snd.abs.continuousOn
      exact ⟨|z.2|, hΛpos z hz, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδone : δ ≤ 1 := min_le_right _ _
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨A, δ, hB.inter hD, inter_subset_left, ?_, hδ, hδone, ?_⟩
  · exact disjoint_left.mpr fun x hx hxZ => hDZ hx.2 hxZ
  · intro x hx t ht
    have hxC : x ∈ C := ⟨hx.1, fun hxD => hx.2 ⟨hx.1, interior_subset hxD⟩⟩
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans hδone⟩
    have hnotΛ : (x, t) ∉ Λ := by
      intro hmem
      have hle := hrle (x, t) hmem
      have habs : |t| ≤ δ := abs_le.mpr ht
      exact (not_le_of_gt hδr) (hle.trans habs)
    have hmem : (x, t) ∈ V ∩ (B ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨by
        by_contra hnotV
        exact hnotΛ ⟨⟨hxC, htI⟩, hnotV⟩,
        hx.1, htI⟩
    rw [← hV] at hmem
    exact hmem.1

theorem IsPLHomeomorphOn.exists_bicollar_inward_supported {B W R Z O : Set E}
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (-1 : ℝ) 1) W)
    (hB : IsPolyhedron B) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hBR : Disjoint B R) (hbottom : ∀ x ∈ B, ρ (x, 0) = x)
    (hZ : IsCompact Z) (hZB : Z ⊆ B) (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ f : E → E, IsPLHomeomorphOn f (W ∪ R) (W ∪ R) ∧ EqOn f id Oᶜ ∧
      EqOn f id R ∧ MapsTo f (ρ '' (B ×ˢ Icc (0 : ℝ) 1))
        (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) ∧ Disjoint (f '' Z) B ∧
      ∀ x ∈ ρ '' (B ×ˢ Icc (0 : ℝ) 1), f x ∈ B → f x = x := by
  obtain ⟨A, δ, hA, hAB, hAZ, hδ, -, hsmall⟩ :=
    exists_bicollar_protected_base hρ hB hbottom hZ hO hZO
  obtain ⟨f, hf, hfix, hmap, hBiff, hfib, hoff, hhigh⟩ :=
    hρ.exists_relative_bicollar_inward_below hW hR hBR hbottom hA hAB hδ
  let τ := Function.invFunOn ρ (B ×ˢ Icc (-1 : ℝ) 1)
  have hτ : MapsTo τ W (B ×ˢ Icc (-1 : ℝ) 1) := hρ.symm.bijOn.mapsTo
  have hright : RightInvOn τ ρ W := hρ.bijOn.invOn_invFunOn.2
  have hBhalf : B ⊆ ρ '' (B ×ˢ Icc (0 : ℝ) 1) :=
    fun x hx => ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hbottom x hx⟩
  refine ⟨f, hf, ?_, fun x hx => hfix (Or.inr hx), hmap, ?_, ?_⟩
  · intro x hx
    by_cases hxW : x ∈ W
    · by_cases hxA : (τ x).1 ∈ A
      · exact hfib ⟨τ x, ⟨hxA, (hτ hxW).2⟩, hright hxW⟩
      · by_cases hxhigh : δ ≤ |(τ x).2|
        · exact hhigh x hxW hxhigh
        · have ht := (abs_lt.mp (lt_of_not_ge hxhigh))
          have hmem := hsmall (τ x).1 ⟨(hτ hxW).1, hxA⟩ (τ x).2 ⟨ht.1.le, ht.2.le⟩
          rw [hright hxW] at hmem
          exact (hx hmem).elim
    · exact hoff hxW
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hfx
    exact disjoint_left.mp hAZ ((hBiff x (hBhalf (hZB hx))).mp hfx) hx
  · intro x hx hfx
    exact hfix (Or.inl ((hBiff x hx).mp hfx))

theorem IsPLHomeomorphOn.exists_bicollar_inward_ambient {B W P Z O : Set E}
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (-1 : ℝ) 1) W)
    (hB : IsPolyhedron B) (hW : IsPolyhedron W) (hP : IsPolyhedron P)
    (hBW : B ⊆ interior W) (hWP : W ⊆ interior P)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) (hZ : IsCompact Z) (hZB : Z ⊆ B)
    (hO : IsOpen O) (hZO : Z ⊆ O) (hOP : O ⊆ interior P) :
    ∃ φ : E ≃ₜ E, IsPLHomeomorphOn φ univ univ ∧
      EqOn φ id (O ∩ interior W)ᶜ ∧
      MapsTo φ (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) (ρ '' (B ×ˢ Icc (0 : ℝ) 1)) ∧
      Disjoint (φ '' Z) B ∧
      ∀ x ∈ ρ '' (B ×ˢ Icc (0 : ℝ) 1), φ x ∈ B → φ x = x := by
  let R := closure (P \ W)
  have hR : IsPolyhedron R := hP.closure_sdiff hW
  have hBR : Disjoint B R := by
    apply disjoint_left.mpr
    intro x hxB hxR
    have hxcl : x ∈ closure Wᶜ := closure_mono (sdiff_subset_compl P W) hxR
    rw [closure_compl] at hxcl
    exact hxcl (hBW hxB)
  have hWR : W ∪ R = P := by
    apply Subset.antisymm
    · exact union_subset (hWP.trans interior_subset)
        (closure_minimal sdiff_subset hP.isClosed)
    · intro x hx
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr (subset_closure ⟨hx, hxW⟩)
  obtain ⟨f, hf, hfix, -, hmap, hdis, hboundary⟩ :=
    hρ.exists_bicollar_inward_supported hB hW hR hBR hbottom hZ hZB
      (hO.inter isOpen_interior) (fun x hx => ⟨hZO hx, hBW (hZB hx)⟩)
  rw [hWR] at hf
  have hfront : EqOn f id (frontier P) := by
    intro x hx
    exact hfix fun hmem => hx.2 (hOP hmem.1)
  obtain ⟨φ, hφ, hφf, hφoff⟩ := hf.exists_extension_of_eqOn_frontier hP hfront
  have hhalfP : ρ '' (B ×ˢ Icc (0 : ℝ) 1) ⊆ P := by
    apply (image_subset_iff.mpr fun p (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) => hρ.bijOn.mapsTo
      ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩).trans
    exact hWP.trans interior_subset
  have hBP : B ⊆ P := hBW.trans (interior_subset.trans (hWP.trans interior_subset))
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxP : x ∈ P
    · exact (hφf hxP).trans (hfix hx)
    · exact hφoff hxP
  · intro x hx
    rw [hφf (hhalfP hx)]
    exact hmap hx
  · rw [(hφf.mono (hZB.trans hBP)).image_eq]
    exact hdis
  · intro x hx hφx
    rw [hφf (hhalfP hx)] at hφx ⊢
    exact hboundary x hx hφx

theorem IsPLHomeomorphOn.exists_bicollar_inward_preserving_region {W P T Z O : Set E}
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (frontier T ×ˢ Icc (-1 : ℝ) 1) W)
    (hB : IsPolyhedron (frontier T)) (hW : IsPolyhedron W) (hP : IsPolyhedron P)
    (hBW : frontier T ⊆ interior W) (hWP : W ⊆ interior P)
    (hbottom : ∀ x ∈ frontier T, ρ (x, 0) = x)
    (hhalf : ρ '' (frontier T ×ˢ Icc (0 : ℝ) 1) = W ∩ T)
    (hZ : IsCompact Z) (hZB : Z ⊆ frontier T) (hO : IsOpen O)
    (hZO : Z ⊆ O) (hOP : O ⊆ interior P) :
    ∃ φ : E ≃ₜ E, IsPLHomeomorphOn φ univ univ ∧
      EqOn φ id (O ∩ interior W)ᶜ ∧ MapsTo φ T T ∧ MapsTo φ Z (interior T) ∧
      ∀ x ∈ T, φ x ∈ frontier T → φ x = x := by
  obtain ⟨φ, hφ, hfix, hmap, hdis, hboundary⟩ :=
    hρ.exists_bicollar_inward_ambient hB hW hP hBW hWP hbottom hZ hZB hO hZO hOP
  rw [hhalf] at hmap hboundary
  have hφT : MapsTo φ T T := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact (hmap ⟨hxW, hx⟩).2
    · rw [hfix (fun hmem => hxW (interior_subset hmem.2))]
      exact hx
  refine ⟨φ, hφ, hfix, hφT, ?_, ?_⟩
  · intro x hx
    have hxhalf : x ∈ ρ '' (frontier T ×ˢ Icc (0 : ℝ) 1) :=
      ⟨(x, 0), ⟨hZB hx, le_rfl, zero_le_one⟩, hbottom x (hZB hx)⟩
    rw [hhalf] at hxhalf
    have hφxT := hφT hxhalf.2
    by_contra hnot
    exact disjoint_left.mp hdis ⟨x, hx, rfl⟩ ⟨subset_closure hφxT, hnot⟩
  · intro x hx hφx
    by_cases hxW : x ∈ W
    · exact hboundary x ⟨hxW, hx⟩ hφx
    · exact hfix (fun hmem => hxW (interior_subset hmem.2))

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_inward_homeomorph
    {K A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.space ⊆ interior K.space)
    {Z O : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsCompact Z)
    (hZB : Z ⊆ frontier A.space) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hOK : O ⊆ interior K.space) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn φ univ univ ∧ EqOn φ id Oᶜ ∧ MapsTo φ A.space A.space ∧
      MapsTo φ Z (interior A.space) ∧
      ∀ x ∈ A.space, φ x ∈ frontier A.space → φ x = x := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hfrontA := frontier_space_eq_boundaryComplex_space hA
  have hfrontK := frontier_space_eq_boundaryComplex_space hK
  have hdis : Disjoint A.space (boundaryComplex 3 K).space := by
    rw [← hfrontK]
    exact disjoint_interior_frontier.mono_left hAK
  obtain ⟨W, ρ, hW, hWK, hn, hρ, hzero, hside⟩ :=
    hK.exists_oriented_boundary_bicollar hA (hAK.trans interior_subset) hdis
  rw [← hfrontA] at hn hρ hzero hside
  rw [← hfrontK, self_sdiff_frontier] at hWK
  have hBpoly : IsPolyhedron (frontier A.space) :=
    hfrontA ▸ isPolyhedron_space (boundaryComplex 3 A)
  have hBK : frontier A.space ⊆ interior K.space :=
    (isPolyhedron_space A).isClosed.frontier_subset.trans hAK
  have hBW : frontier A.space ⊆ interior W := by
    obtain ⟨V, hV, hBV, hVW⟩ := mem_nhdsSetWithin.mp hn
    exact fun x hx => interior_maximal
      (fun y hy => by exact hVW ⟨hy.1, interior_subset hy.2⟩)
      (hV.inter isOpen_interior) ⟨hBV hx, hBK hx⟩
  obtain ⟨φ, hφ, hfix, hmap, hpush, hboundary⟩ :=
    hρ.exists_bicollar_inward_preserving_region hBpoly hW (isPolyhedron_space K)
      hBW hWK hzero (hρ.image_nonnegative_half_of_mem_iff hside) hZ hZB hO hZO hOK
  exact ⟨φ, hφ, hfix.mono (compl_subset_compl.mpr inter_subset_left),
    hmap, hpush, hboundary⟩

open Classical in
theorem IsPLHomeomorphInto.exists_inward_homeomorph_invFunOn_image
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P) {N : Set M}
    (hN : IsPolyhedralManifoldWithBoundary (n := 3) 3 N)
    (hNP : N ⊆ interior (u '' P)) {Z O : Set (EuclideanSpace ℝ (Fin 3))}
    (hZ : IsCompact Z) (hZB : Z ⊆ frontier (Function.invFunOn u P '' N))
    (hO : IsOpen O) (hZO : Z ⊆ O) (hOP : O ⊆ interior P) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn φ univ univ ∧ EqOn φ id Oᶜ ∧
      MapsTo φ (Function.invFunOn u P '' N) (Function.invFunOn u P '' N) ∧
      MapsTo φ Z (interior (Function.invFunOn u P '' N)) ∧
      ∀ x ∈ Function.invFunOn u P '' N,
        φ x ∈ frontier (Function.invFunOn u P '' N) → φ x = x := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    (hKspace.symm ▸ hP).isCombinatorialManifoldWithBoundary
  obtain ⟨A, hAfin, hAspace, hA⟩ :=
    hu.exists_simplicialComplex_invFunOn_image hN (hNP.trans interior_subset)
  let _ : Finite A.faces := hAfin.to_subtype
  have hAint : A.space ⊆ interior K.space := by
    rw [hAspace, hKspace]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hu.image_interior.symm.subset (hNP hy)
    rw [← hxy, hu.injOn.leftInvOn_invFunOn (interior_subset hx)]
    exact hx
  have hZB' : Z ⊆ frontier A.space := hAspace.symm ▸ hZB
  obtain ⟨φ, hφ, hfix, hmap, hpush, hboundary⟩ :=
    hK.exists_inward_homeomorph hA hAint hZ hZB' hO hZO (hKspace.symm ▸ hOP)
  rw [hAspace] at hmap hpush hboundary
  exact ⟨φ, hφ, hfix, hmap, hpush, hboundary⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_target_inward_motion
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P)
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAP : A.space ⊆ interior P)
    {Z O : Set M} (hZ : IsCompact Z) (hZB : Z ⊆ frontier (u '' A.space))
    (hO : IsOpen O) (hOcompact : IsCompact (closure O))
    (hZO : Z ⊆ O) (hOP : closure O ⊆ interior (u '' P)) :
    ∃ ψ : M ≃ₜ M, EqOn ψ id Oᶜ ∧ IsPLOn 3 3 ψ (interior (u '' P)) ∧
      MapsTo ψ (u '' A.space) (u '' A.space) ∧
      MapsTo ψ Z (interior (u '' A.space)) ∧
      ∀ x ∈ u '' A.space, ψ x ∈ frontier (u '' A.space) → ψ x = x := by
  let τ := Function.invFunOn u P
  let C := τ '' closure O
  let Z' := τ '' Z
  let O' := interior P ∩ u ⁻¹' O
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hAcompact := (isPolyhedron_space A).isCompact
  have hTcompact : IsCompact (u '' A.space) :=
    hAcompact.image_of_continuousOn (hu.continuousOn.mono (hAP.trans interior_subset))
  have hfront := hu.image_frontier_of_isCompact_subset_interior hAcompact hAP
  have hinterior := hu.image_interior_of_isCompact_subset_interior hAcompact hAP
  have hTP : u '' A.space ⊆ interior (u '' P) := by
    rw [← hu.image_interior]
    exact image_mono hAP
  have hZP : Z ⊆ interior (u '' P) :=
    hZB.trans (hTcompact.isClosed.frontier_subset.trans hTP)
  obtain ⟨hC, hCP, hbackC, -, -⟩ := hu.invFunOn_region_topology hOcompact hOP
  obtain ⟨hZ', hZ'P, hbackZ, -, -⟩ := hu.invFunOn_region_topology hZ hZP
  have hZ'B : Z' ⊆ frontier A.space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hfront.symm.subset (hZB hx)
    rw [hleft (hAP.trans interior_subset (hAcompact.isClosed.frontier_subset hy))]
    exact hy
  have hO' : IsOpen O' :=
    (hu.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior hO
  have hZ'O : Z' ⊆ O' := by
    intro x hx
    refine ⟨hZ'P hx, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    change u (τ y) ∈ O
    rw [hright (interior_subset (hZP hy))]
    exact hZO hy
  have hOC : O' ⊆ C := by
    intro x hx
    exact ⟨u x, subset_closure hx.2, hleft (interior_subset hx.1)⟩
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    (hKspace.symm ▸ hP).isCombinatorialManifoldWithBoundary
  obtain ⟨φ, hφ, hfix, hmap, hpush, hboundary⟩ :=
    hK.exists_inward_homeomorph hA (hKspace.symm ▸ hAP) hZ' hZ'B hO' hZ'O
      (hKspace.symm ▸ inter_subset_left)
  have hfixC : EqOn φ id Cᶜ := hfix.mono (compl_subset_compl.mpr hOC)
  obtain ⟨ψ, hψfix, hconj, hψpl⟩ :=
    hu.exists_supported_model_motion hP.isPolyhedron hC hCP φ hφ hfixC
  refine ⟨ψ, ?_, hψpl, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxP : x ∈ u '' P
    · obtain ⟨y, hy, rfl⟩ := hxP
      rw [hconj y hy, hfix (fun hmem => hx hmem.2)]
      rfl
    · exact hψfix (fun hmem => hxP (image_mono (hCP.trans interior_subset) hmem))
  · rintro _ ⟨x, hx, rfl⟩
    rw [hconj x (hAP.trans interior_subset hx)]
    exact ⟨φ x, hmap hx, rfl⟩
  · intro x hx
    have hx' : τ x ∈ Z' := ⟨x, hx, rfl⟩
    have heq : x = u (τ x) := (hright (interior_subset (hZP hx))).symm
    rw [heq, hconj (τ x) (interior_subset (hZ'P hx'))]
    exact hinterior ▸ ⟨φ (τ x), hpush hx', rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ hψx
    rw [hconj x (hAP.trans interior_subset hx)] at hψx ⊢
    obtain ⟨y, hy, heq⟩ := hfront.symm.subset hψx
    have hxy : y = φ x := hu.injOn
      (hAP.trans interior_subset (hAcompact.isClosed.frontier_subset hy))
      (hAP.trans interior_subset (hmap hx)) heq
    rw [hboundary x hx (hxy ▸ hy)]

end DifferentialGeometry.Topology.PiecewiseLinear
