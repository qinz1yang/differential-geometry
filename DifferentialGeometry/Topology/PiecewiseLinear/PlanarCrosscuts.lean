module

public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import DifferentialGeometry.Topology.PlanarJordan.LocalSides

public section

section

open Set Topology

namespace DifferentialGeometry.Topology

theorem ContinuousOn.same_side_endpoints_of_two_crossing_germs
    {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {l a b r : ℝ} {U V : Set X}
    (hγ : ContinuousOn γ (Icc l r)) (hla : l < a) (hab : a < b) (hbr : b < r)
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hcover : ∀ t ∈ Ioo l r, t ≠ a → t ≠ b → γ t ∈ U ∪ V)
    (ha : γ a ∉ U ∪ V) (hb : γ b ∉ U ∪ V)
    (haU : a ∈ closure (Icc l r ∩ γ ⁻¹' U))
    (haV : a ∈ closure (Icc l r ∩ γ ⁻¹' V))
    (hbU : b ∈ closure (Icc l r ∩ γ ⁻¹' U))
    (hbV : b ∈ closure (Icc l r ∩ γ ⁻¹' V)) :
    (γ l ∈ closure U ∧ γ r ∈ closure U ∧
      γ '' Ioo l a ⊆ U ∧ γ '' Ioo b r ⊆ U) ∨
      (γ l ∈ closure V ∧ γ r ∈ closure V ∧
        γ '' Ioo l a ⊆ V ∧ γ '' Ioo b r ⊆ V) := by
  have h₀sub : Ioo l a ⊆ Icc l r := fun _ ht => ⟨ht.1.le, by linarith [ht.2]⟩
  have h₁sub : Ioo a b ⊆ Icc l r := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₂sub : Ioo b r ⊆ Icc l r := fun _ ht => ⟨by linarith [ht.1], ht.2.le⟩
  have h₀ : γ '' Ioo l a ⊆ U ∨ γ '' Ioo l a ⊆ V := by
    apply (isPreconnected_Ioo.image γ (hγ.mono h₀sub)).subset_or_subset hU hV hdis
    rintro _ ⟨t, ht, rfl⟩
    exact hcover t ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne (by linarith [ht.2])
  have h₁ : γ '' Ioo a b ⊆ U ∨ γ '' Ioo a b ⊆ V := by
    apply (isPreconnected_Ioo.image γ (hγ.mono h₁sub)).subset_or_subset hU hV hdis
    rintro _ ⟨t, ht, rfl⟩
    exact hcover t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.ne' ht.2.ne
  have h₂ : γ '' Ioo b r ⊆ U ∨ γ '' Ioo b r ⊆ V := by
    apply (isPreconnected_Ioo.image γ (hγ.mono h₂sub)).subset_or_subset hU hV hdis
    rintro _ ⟨t, ht, rfl⟩
    exact hcover t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1]) ht.1.ne'
  have hleft (Z W : Set X) (hZW : Disjoint Z W)
      (haW : a ∈ closure (Icc l r ∩ γ ⁻¹' W)) (haNW : γ a ∉ W)
      (h₀Z : γ '' Ioo l a ⊆ Z) (h₁Z : γ '' Ioo a b ⊆ Z) : False := by
    obtain ⟨t, ht, htW⟩ := mem_closure_iff_nhds.mp haW (Ioo l b)
      (isOpen_Ioo.mem_nhds ⟨hla, hab⟩)
    rcases lt_trichotomy t a with hta | rfl | hat
    · exact disjoint_left.mp hZW (h₀Z ⟨t, ⟨ht.1, hta⟩, rfl⟩) htW.2
    · exact haNW htW.2
    · exact disjoint_left.mp hZW (h₁Z ⟨t, ⟨hat, ht.2⟩, rfl⟩) htW.2
  have hright (Z W : Set X) (hZW : Disjoint Z W)
      (hbW : b ∈ closure (Icc l r ∩ γ ⁻¹' W)) (hbNW : γ b ∉ W)
      (h₁Z : γ '' Ioo a b ⊆ Z) (h₂Z : γ '' Ioo b r ⊆ Z) : False := by
    obtain ⟨t, ht, htW⟩ := mem_closure_iff_nhds.mp hbW (Ioo a r)
      (isOpen_Ioo.mem_nhds ⟨hab, hbr⟩)
    rcases lt_trichotomy t b with htb | rfl | hbt
    · exact disjoint_left.mp hZW (h₁Z ⟨t, ⟨ht.1, htb⟩, rfl⟩) htW.2
    · exact hbNW htW.2
    · exact disjoint_left.mp hZW (h₂Z ⟨t, ⟨hbt, ht.2⟩, rfl⟩) htW.2
  have hends (Z : Set X) (h₀Z : γ '' Ioo l a ⊆ Z) (h₂Z : γ '' Ioo b r ⊆ Z) :
      γ l ∈ closure Z ∧ γ r ∈ closure Z ∧
        γ '' Ioo l a ⊆ Z ∧ γ '' Ioo b r ⊆ Z := by
    refine ⟨?_, ?_, h₀Z, h₂Z⟩
    · apply closure_mono h₀Z
      apply ((hγ l ⟨le_rfl, by linarith⟩).mono h₀sub).mem_closure_image
      rw [closure_Ioo hla.ne]
      exact ⟨le_rfl, hla.le⟩
    · apply closure_mono h₂Z
      apply ((hγ r ⟨by linarith, le_rfl⟩).mono h₂sub).mem_closure_image
      rw [closure_Ioo hbr.ne]
      exact ⟨hbr.le, le_rfl⟩
  rcases h₁ with h₁U | h₁V
  · exact Or.inr (hends V
      (h₀.resolve_left fun h₀U => hleft U V hdis haV (fun h => ha (Or.inr h)) h₀U h₁U)
      (h₂.resolve_left fun h₂U => hright U V hdis hbV (fun h => hb (Or.inr h)) h₁U h₂U))
  · exact Or.inl (hends U
      (h₀.resolve_right fun h₀V => hleft V U hdis.symm haU
        (fun h => ha (Or.inl h)) h₀V h₁V)
      (h₂.resolve_right fun h₂V => hright V U hdis.symm hbU
        (fun h => hb (Or.inl h)) h₁V h₂V))

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.mem_closure_preimage_of_mem_closure_inter
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {A : Set E} {B U : Set F} (hf : IsPLHomeomorphOn f A B)
    {x : E} (hx : x ∈ A) (hfx : f x ∈ closure (B ∩ U)) :
    x ∈ closure (A ∩ f ⁻¹' U) := by
  let g := Function.invFunOn f A
  have hcont : ContinuousWithinAt g (B ∩ U) (f x) :=
    (hf.symm.isPiecewiseAffineOn.continuousOn _ (hf.bijOn.mapsTo hx)).mono inter_subset_left
  have h := hcont.mem_closure_image hfx
  have himage : g '' (B ∩ U) ⊆ A ∩ f ⁻¹' U := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hf.symm.bijOn.mapsTo hy.1, ?_⟩
    change f (g y) ∈ U
    rw [show f (g y) = y from hf.bijOn.invOn_invFunOn.2 hy.1]
    exact hy.2
  have hxg : g (f x) = x := hf.bijOn.invOn_invFunOn.1 hx
  exact hxg ▸ closure_mono himage h

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem flowBox_axis_accumulates_both_regions
    {X : Type*} [TopologicalSpace X] {C J U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcover : U ∪ V = Cᶜ) (hfrU : frontier U = C) (hfrV : frontier V = C)
    (e : OpenPartialHomeomorph (ℝ × ℝ) X) {ε : ℝ} (hε : 0 < ε)
    (hsource : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hcurve : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ C ↔ p.2 = 0)
    (haxis : ∀ t ∈ Ioo (-ε) ε, e (0, t) ∈ J) :
    e (0, 0) ∈ closure (J ∩ U) ∧ e (0, 0) ∈ closure (J ∩ V) := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have he : ContinuousAt e (0, 0) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (hsource ⟨hzero, hzero⟩))
  have hcont : ContinuousAt (fun t : ℝ => e (0, t)) 0 :=
    he.comp (continuous_const.prodMk continuous_id).continuousAt
  have hpos (Z : Set X) (hZ : e '' (Ioo (-ε) ε ×ˢ Ioo 0 ε) ⊆ Z) :
      e (0, 0) ∈ closure (J ∩ Z) := by
    have him : (fun t : ℝ => e (0, t)) '' Ioo 0 ε ⊆ J ∩ Z := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨haxis t ⟨by linarith [ht.1], ht.2⟩, hZ ⟨(0, t), ⟨hzero, ht⟩, rfl⟩⟩
    apply closure_mono him
    apply hcont.continuousWithinAt.mem_closure_image
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  have hneg (Z : Set X) (hZ : e '' (Ioo (-ε) ε ×ˢ Ioo (-ε) 0) ⊆ Z) :
      e (0, 0) ∈ closure (J ∩ Z) := by
    have him : (fun t : ℝ => e (0, t)) '' Ioo (-ε) 0 ⊆ J ∩ Z := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨haxis t ⟨ht.1, by linarith [ht.2]⟩, hZ ⟨(0, t), ⟨hzero, ht⟩, rfl⟩⟩
    apply closure_mono him
    apply hcont.continuousWithinAt.mem_closure_image
    rw [closure_Ioo (neg_neg_of_pos hε).ne]
    exact ⟨le_of_lt (neg_neg_of_pos hε), le_rfl⟩
  rcases PlanarJordan.flowBox_halves_in_opposite_regions hU hV hUV hcover hfrU hfrV e
    (by linarith : -ε < ε) hε hsource hcurve with ⟨hP, hN⟩ | ⟨hP, hN⟩
  · exact ⟨hpos U hP, hneg V hN⟩
  · exact ⟨hneg U hN, hpos V hP⟩

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.same_side_endpoints_of_two_crossing_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ : ℝ → E} {J C U V : Set E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) J)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcover : U ∪ V = Cᶜ) (hfrU : frontier U = C) (hfrV : frontier V = C)
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ C → s = t 0 ∨ s = t 1)
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) E) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ C ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J) :
    (γ 0 ∈ closure U ∧ γ 1 ∈ closure U ∧
      γ '' Ioo 0 (t 0) ⊆ U ∧ γ '' Ioo (t 1) 1 ⊆ U) ∨
      (γ 0 ∈ closure V ∧ γ 1 ∈ closure V ∧
        γ '' Ioo 0 (t 0) ⊆ V ∧ γ '' Ioo (t 1) 1 ⊆ V) := by
  have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨h₀.le, (h₀₁.trans h₁).le⟩
    · exact ⟨(h₀.trans h₀₁).le, h₁.le⟩
  have hcross (i : Fin 2) :
      t i ∈ closure (Icc (0 : ℝ) 1 ∩ γ ⁻¹' U) ∧
        t i ∈ closure (Icc (0 : ℝ) 1 ∩ γ ⁻¹' V) := by
    have h := PiecewiseLinear.flowBox_axis_accumulates_both_regions hU hV hUV
      hcover hfrU hfrV (e i) (hε i) (hsource i) (hcurve i) (haxis i)
    rw [hcenter i] at h
    exact ⟨hγ.mem_closure_preimage_of_mem_closure_inter (ht i) h.1,
      hγ.mem_closure_preimage_of_mem_closure_inter (ht i) h.2⟩
  have hnot (i : Fin 2) : γ (t i) ∉ U ∪ V := by
    rw [hcover, notMem_compl_iff, ← hcenter i]
    apply (hcurve i (0, 0) ?_).mpr rfl
    exact ⟨⟨neg_neg_of_pos (hε i), hε i⟩, ⟨neg_neg_of_pos (hε i), hε i⟩⟩
  apply Topology.ContinuousOn.same_side_endpoints_of_two_crossing_germs
    hγ.isPiecewiseAffineOn.continuousOn h₀ h₀₁ h₁ hU hV hUV ?_ (hnot 0) (hnot 1)
      (hcross 0).1 (hcross 0).2 (hcross 1).1 (hcross 1).2
  intro s hs hs₀ hs₁
  rw [hcover]
  exact fun hsC => (htrace s hs hsC).elim hs₀ hs₁

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem image_Ioo_subset_interior_of_boundary_inter_private
    {γ : ℝ → E2} {J N : Set E2} (hγ : IsPLHomeomorphOn γ (Icc 0 1) J)
    (hJN : J ⊆ N) (hends : J ∩ frontier N = {γ 0, γ 1}) :
    γ '' Ioo 0 1 ⊆ interior N := by
  rintro _ ⟨s, hs, rfl⟩
  have hsJ := hγ.bijOn.mapsTo ⟨hs.1.le, hs.2.le⟩
  apply (mem_interior_iff_notMem_frontier (hJN hsJ)).mpr
  intro hsN
  rcases hends.subset ⟨hsJ, hsN⟩ with h | h
  · have := hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ (by norm_num : (0 : ℝ) ∈ Icc 0 1) h
    exact hs.1.ne' this
  · have := hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ (by norm_num : (1 : ℝ) ∈ Icc 0 1) h
    exact hs.2.ne this

theorem exists_isPLBall_side_of_ordered_crossing_crosscuts
    {N J L : Set E2} (hN : IsPLBall 2 N) {γ δ : ℝ → E2}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (h₀ : 0 < t 0) (h₀₁ : t 0 < t 1) (h₁ : t 1 < 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) E2) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J) :
    ∃ A : Set E2, IsPLBall 2 A ∧ A ⊆ N ∧
      A ∩ (L ∪ frontier N) ⊆ frontier A ∧
      γ 0 ∈ frontier A ∧ γ 1 ∈ frontier A ∧ γ 0 ∉ L ∧ γ 1 ∉ L := by
  have hJint := image_Ioo_subset_interior_of_boundary_inter_private hγ hJN hJends
  have hLint := image_Ioo_subset_interior_of_boundary_inter_private hδ hLN hLends
  have hLball : IsPLBall 1 L :=
    (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ
  have hcut := hδ.isCrosscut_of_image_Ioo_subset_interior hN
    (hLends.symm.subset (by simp)).2 (hLends.symm.subset (by simp)).2 hLint
  obtain ⟨A, B, hA, hB, hAB, -, hFA, -, hLA, hLB, -, -, -⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hN hLball hcut
  have hAN : A ⊆ N := subset_union_left.trans hAB.subset
  have hBN : B ⊆ N := subset_union_right.trans hAB.subset
  have ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨h₀, h₀₁.trans h₁⟩
    · exact ⟨h₀.trans h₀₁, h₁⟩
  have hsmall : ∀ i, ∃ η : ℝ, 0 < η ∧ η ≤ ε i ∧
      e i '' (Ioo (-η) η ×ˢ Ioo (-η) η) ⊆ interior N := by
    intro i
    have hzero : (0 : ℝ) ∈ Ioo (-ε i) (ε i) := ⟨neg_neg_of_pos (hε i), hε i⟩
    have he : ContinuousAt (e i) (0, 0) :=
      (e i).continuousOn.continuousAt
        ((e i).open_source.mem_nhds (hsource i ⟨hzero, hzero⟩))
    have hp : e i (0, 0) ∈ interior N :=
      (hcenter i).symm ▸ hJint ⟨t i, ht i, rfl⟩
    obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.mp
      (he.preimage_mem_nhds (isOpen_interior.mem_nhds hp))
    refine ⟨min (ε i) ρ, lt_min (hε i) hρ, min_le_left _ _, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply hρN
    have hle := min_le_right (ε i) ρ
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hp.1.1], lt_of_lt_of_le hp.1.2 hle⟩,
      ⟨by linarith [hp.2.1], lt_of_lt_of_le hp.2.2 hle⟩⟩
  choose η hη hηε hηN using hsmall
  have hbox (i : Fin 2) : Ioo (-η i) (η i) ⊆ Ioo (-ε i) (ε i) := by
    intro s hs
    exact ⟨lt_of_le_of_lt (neg_le_neg (hηε i)) hs.1, lt_of_lt_of_le hs.2 (hηε i)⟩
  have hfront : ∀ i, ∀ p ∈ Ioo (-η i) (η i) ×ˢ Ioo (-η i) (η i),
      e i p ∈ frontier A ↔ p.2 = 0 := by
    intro i p hp
    have hpN := hηN i ⟨p, hp, rfl⟩
    rw [← hcurve i p ⟨hbox i hp.1, hbox i hp.2⟩]
    refine ⟨fun hx => ?_, fun hx => hLA hx⟩
    exact (hFA hx).resolve_left fun hxN => hxN.2 hpN
  have hsidecover : interior A ∪ Aᶜ = (frontier A)ᶜ := by
    rw [compl_frontier_eq_union_interior, hA.isPolyhedron.isClosed.isOpen_compl.interior_eq]
  have hfrontint : frontier (interior A) = frontier A := by
    rw [frontier, hA.closure_interior, interior_interior, frontier,
      hA.isPolyhedron.isClosed.closure_eq]
  have hparam : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ frontier A → s = t 0 ∨ s = t 1 := by
    intro s hs hsA
    have hsL : γ s ∈ L :=
      (hFA hsA).resolve_left fun hsN => hsN.2 (hJint ⟨s, hs, rfl⟩)
    rcases htrace.subset ⟨hγ.bijOn.mapsTo ⟨hs.1.le, hs.2.le⟩, hsL⟩ with h | h
    · exact Or.inl (hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ ⟨(ht 0).1.le, (ht 0).2.le⟩ h)
    · exact Or.inr (hγ.bijOn.injOn ⟨hs.1.le, hs.2.le⟩ ⟨(ht 1).1.le, (ht 1).2.le⟩ h)
  have hsides := hγ.same_side_endpoints_of_two_crossing_charts isOpen_interior
    hA.isPolyhedron.isClosed.isOpen_compl
    (disjoint_left.mpr fun _ hi hc => hc (interior_subset hi))
    hsidecover hfrontint (frontier_compl A) t h₀ h₀₁ h₁ hparam e η hη
    (fun i p hp => hsource i ⟨hbox i hp.1, hbox i hp.2⟩) hcenter hfront
    (fun i s hs => haxis i s (hbox i hs))
  have hendsN : γ 0 ∈ frontier N ∧ γ 1 ∈ frontier N :=
    ⟨(hJends.symm.subset (by simp)).2, (hJends.symm.subset (by simp)).2⟩
  have hendsL : γ 0 ∉ L ∧ γ 1 ∉ L := by
    constructor
    · intro h
      rcases htrace.subset ⟨hγ.bijOn.mapsTo (by norm_num), h⟩ with he | he
      · exact h₀.ne' (hγ.bijOn.injOn (by norm_num) ⟨(ht 0).1.le, (ht 0).2.le⟩ he).symm
      · exact (ht 1).1.ne'
          (hγ.bijOn.injOn (by norm_num) ⟨(ht 1).1.le, (ht 1).2.le⟩ he).symm
    · intro h
      rcases htrace.subset ⟨hγ.bijOn.mapsTo (by norm_num), h⟩ with he | he
      · exact (ht 0).2.ne
          (hγ.bijOn.injOn (by norm_num) ⟨(ht 0).1.le, (ht 0).2.le⟩ he).symm
      · exact h₁.ne (hγ.bijOn.injOn (by norm_num) ⟨(ht 1).1.le, (ht 1).2.le⟩ he).symm
  have hboundary (P : Set E2) (hPN : P ⊆ N) : P ∩ frontier N ⊆ frontier P := by
    intro x hx
    exact ⟨subset_closure hx.1, fun hi => hx.2.2 (interior_mono hPN hi)⟩
  have hfinish (P : Set E2) (hP : IsPLBall 2 P) (hPN : P ⊆ N)
      (hLP : L ⊆ frontier P) (h₀P : γ 0 ∈ P) (h₁P : γ 1 ∈ P) :
      ∃ P : Set E2, IsPLBall 2 P ∧ P ⊆ N ∧
        P ∩ (L ∪ frontier N) ⊆ frontier P ∧
        γ 0 ∈ frontier P ∧ γ 1 ∈ frontier P ∧ γ 0 ∉ L ∧ γ 1 ∉ L := by
    refine ⟨P, hP, hPN, ?_, hboundary P hPN ⟨h₀P, hendsN.1⟩,
      hboundary P hPN ⟨h₁P, hendsN.2⟩, hendsL⟩
    rintro x ⟨hxP, hxL | hxN⟩
    · exact hLP hxL
    · exact hboundary P hPN ⟨hxP, hxN⟩
  rcases hsides with hsides | hsides
  · exact hfinish A hA hAN hLA (hA.closure_interior ▸ hsides.1)
      (hA.closure_interior ▸ hsides.2.1)
  · have htoB : N ∩ Aᶜ ⊆ B := fun x hx => (hAB.superset hx.1).resolve_left hx.2
    have h₀B : γ '' Ioo 0 (t 0) ⊆ B := by
      rintro x ⟨s, hs, rfl⟩
      exact htoB ⟨hJN (hγ.bijOn.mapsTo ⟨hs.1.le, by linarith [hs.2]⟩),
        hsides.2.2.1 ⟨s, hs, rfl⟩⟩
    have h₁B : γ '' Ioo (t 1) 1 ⊆ B := by
      rintro x ⟨s, hs, rfl⟩
      exact htoB ⟨hJN (hγ.bijOn.mapsTo ⟨by linarith [hs.1], hs.2.le⟩),
        hsides.2.2.2 ⟨s, hs, rfl⟩⟩
    have h₀cl : γ 0 ∈ closure (γ '' Ioo 0 (t 0)) := by
      have hsub : Ioo 0 (t 0) ⊆ Icc (0 : ℝ) 1 := by
        intro s hs
        exact ⟨hs.1.le, by linarith [hs.2]⟩
      apply ((hγ.isPiecewiseAffineOn.continuousOn 0 (by norm_num)).mono hsub).mem_closure_image
      rw [closure_Ioo h₀.ne]
      exact ⟨le_rfl, h₀.le⟩
    have h₁cl : γ 1 ∈ closure (γ '' Ioo (t 1) 1) := by
      have hsub : Ioo (t 1) 1 ⊆ Icc (0 : ℝ) 1 := by
        intro s hs
        exact ⟨by linarith [hs.1], hs.2.le⟩
      apply ((hγ.isPiecewiseAffineOn.continuousOn 1 (by norm_num)).mono hsub).mem_closure_image
      rw [closure_Ioo h₁.ne]
      exact ⟨h₁.le, le_rfl⟩
    exact hfinish B hB hBN hLB
      (closure_minimal h₀B hB.isPolyhedron.isClosed h₀cl)
      (closure_minimal h₁B hB.isPolyhedron.isClosed h₁cl)

theorem exists_isPLBall_side_of_two_crossing_crosscuts
    {N J L : Set E2} {γ δ : ℝ → E2} (hN : IsPLBall 2 N)
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hJN : J ⊆ N) (hLN : L ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (hne : t 0 ≠ t 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) E2) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J) :
    ∃ A : Set E2, IsPLBall 2 A ∧ A ⊆ N ∧
      A ∩ (L ∪ frontier N) ⊆ frontier A ∧
      γ 0 ∈ frontier A ∧ γ 1 ∈ frontier A ∧ γ 0 ∉ L ∧ γ 1 ∉ L := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_isPLBall_side_of_ordered_crossing_crosscuts hN hγ hJN hJends hδ hLN hLends
      t (ht 0).1 hlt (ht 1).2 htrace e ε hε hsource hcenter hcurve haxis
  · exact exists_isPLBall_side_of_ordered_crossing_crosscuts hN hγ hJN hJends hδ hLN hLends
      (fun i => t i.rev) (ht 1).1 hgt (ht 0).2
      (by change J ∩ L = {γ (t 1), γ (t 0)}; simpa only [pair_comm] using htrace)
      (fun i => e i.rev) (fun i => ε i.rev)
      (fun i => hε i.rev) (fun i => hsource i.rev) (fun i => hcenter i.rev)
      (fun i => hcurve i.rev) (fun i => haxis i.rev)

end DifferentialGeometry.Topology.PiecewiseLinear
