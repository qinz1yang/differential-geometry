module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.ZMod.Basic
public import DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation

@[expose] public section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.SphereSeparation (TwoSidedSeparation)

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

private theorem image_prod_subset_compl {S : Set M} (e : OpenPartialHomeomorph (X × ℝ) M)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hsource : univ ×ˢ Ioo a b ⊆ e.source)
    (hS : S = e '' (univ ×ˢ {0})) {T : Set ℝ} (hT : T ⊆ Ioo a b) (h0 : (0 : ℝ) ∉ T) :
    e '' (univ ×ˢ T) ⊆ Sᶜ := by
  rintro _ ⟨⟨q, t⟩, ⟨-, ht⟩, rfl⟩ hx
  rw [hS] at hx
  obtain ⟨⟨q', t'⟩, ⟨-, ht'⟩, heq⟩ := hx
  rw [mem_singleton_iff] at ht'
  subst ht'
  have h : (q', (0 : ℝ)) = (q, t) :=
    e.injOn (hsource ⟨mem_univ q', ha, hb⟩) (hsource ⟨mem_univ q, hT ht⟩) heq
  have ht0 : t = 0 := (congrArg Prod.snd h).symm
  exact h0 (by rw [← ht0]; exact ht)

private theorem isConnected_image_prod [ConnectedSpace X] (e : OpenPartialHomeomorph (X × ℝ) M)
    {T : Set ℝ} (hT : IsConnected T) (hsub : univ ×ˢ T ⊆ e.source) :
    IsConnected (e '' (univ ×ˢ T)) :=
  (isConnected_univ.prod hT).image e (e.continuousOn.mono hsub)

theorem collar_bands_opposite_sides [ConnectedSpace X] {S : Set M}
    (e : OpenPartialHomeomorph (X × ℝ) M) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hsource : univ ×ˢ Ioo a b ⊆ e.source) (hS : S = e '' (univ ×ˢ {0}))
    (d : TwoSidedSeparation S) :
    (e '' (univ ×ˢ Ioo a 0) ⊆ d.positiveSide ∧ e '' (univ ×ˢ Ioo 0 b) ⊆ d.negativeSide) ∨
      (e '' (univ ×ˢ Ioo a 0) ⊆ d.negativeSide ∧ e '' (univ ×ˢ Ioo 0 b) ⊆ d.positiveSide) := by
  have hneg : Ioo a 0 ⊆ Ioo a b := Ioo_subset_Ioo_right hb.le
  have hpos : Ioo 0 b ⊆ Ioo a b := Ioo_subset_Ioo_left ha.le
  obtain ⟨q⟩ := (inferInstance : Nonempty X)
  have hSne : S.Nonempty := ⟨e (q, 0), by rw [hS]; exact ⟨(q, 0), ⟨mem_univ q, rfl⟩, rfl⟩⟩
  have hSsub : S ⊆ e '' (univ ×ˢ Ioo a b) := by
    rw [hS]
    exact image_mono (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨ha, hb⟩))
  have hcover : e '' (univ ×ˢ Ioo a b) ⊆
      (e '' (univ ×ˢ Ioo a 0) ∪ S) ∪ e '' (univ ×ˢ Ioo 0 b) := by
    rintro _ ⟨⟨q, t⟩, ⟨-, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inl ⟨(q, t), ⟨mem_univ q, ht.1, h⟩, rfl⟩)
    · refine Or.inl (Or.inr ?_)
      rw [hS]
      exact ⟨(q, 0), ⟨mem_univ q, rfl⟩, rfl⟩
    · exact Or.inr ⟨(q, t), ⟨mem_univ q, h, ht.2⟩, rfl⟩
  rcases d.neighborhood_halves_opposite hSne
      (isConnected_image_prod e (isConnected_Ioo ha) ((prod_mono subset_rfl hneg).trans hsource))
      (isConnected_image_prod e (isConnected_Ioo hb) ((prod_mono subset_rfl hpos).trans hsource))
      (image_prod_subset_compl e ha hb hsource hS hneg (fun h => lt_irrefl _ h.2))
      (image_prod_subset_compl e ha hb hsource hS hpos (fun h => lt_irrefl _ h.1))
      (e.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsource) hSsub hcover with
    ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

private theorem exists_sign_neighborhood_of_hasDerivAt_pos {g : ℝ → ℝ} {d s : ℝ}
    (hgs : g s = 0) (hd : 0 < d) (h : HasDerivAt g d s) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Ioo (s - ε) s, g t < 0) ∧
      (∀ t ∈ Ioo s (s + ε), 0 < g t) := by
  have hslope : Tendsto (slope g s) (𝓝[≠] s) (𝓝 d) := h.tendsto_slope
  have hev : ∀ᶠ t in 𝓝[≠] s, d / 2 < slope g s t :=
    hslope.eventually (eventually_gt_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hev
  have hkey : ∀ t : ℝ, (t - s) * slope g s t = g t := by
    intro t
    have h1 : (t - s) • slope g s t = g t -ᵥ g s := sub_smul_slope g s t
    rw [smul_eq_mul, vsub_eq_sub, hgs, sub_zero] at h1
    exact h1
  refine ⟨ε, hε, ?_, ?_⟩
  · intro t ht
    have hts : t ≠ s := by intro hh; rw [hh] at ht; simp at ht
    have hdist : dist t s < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsl := hε' hdist hts
    have : (t - s) * slope g s t < 0 := mul_neg_of_neg_of_pos (by linarith [ht.2]) (by linarith)
    rwa [hkey t] at this
  · intro t ht
    have hts : t ≠ s := by intro hh; rw [hh] at ht; simp at ht
    have hdist : dist t s < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsl := hε' hdist hts
    have : 0 < (t - s) * slope g s t := mul_pos (by linarith [ht.1]) (by linarith)
    rwa [hkey t] at this

private theorem exists_sign_neighborhood_of_hasDerivAt_neg {g : ℝ → ℝ} {d s : ℝ}
    (hgs : g s = 0) (hd : d < 0) (h : HasDerivAt g d s) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Ioo (s - ε) s, 0 < g t) ∧
      (∀ t ∈ Ioo s (s + ε), g t < 0) := by
  obtain ⟨ε, hε, h1, h2⟩ := exists_sign_neighborhood_of_hasDerivAt_pos
    (g := fun t => -g t) (d := -d) (s := s) (by simp [hgs]) (by linarith) h.neg
  refine ⟨ε, hε, ?_, ?_⟩
  · intro t ht
    simpa using h1 t ht
  · intro t ht
    simpa using h2 t ht

theorem exists_collar_band_neighborhood_of_deriv_ne_zero {S : Set M}
    (e : OpenPartialHomeomorph (X × ℝ) M) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hsource : univ ×ˢ Ioo a b ⊆ e.source) (hS : S = e '' (univ ×ˢ {0}))
    {γ : ℝ → M} {s : ℝ} (hγ : ContinuousAt γ s) (hs : γ s ∈ S)
    (hderiv : deriv (fun t => (e.symm (γ t)).2) s ≠ 0) :
    (∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Ioo (s - ε) s, γ t ∈ e '' (univ ×ˢ Ioo a 0)) ∧
        ∀ t ∈ Ioo s (s + ε), γ t ∈ e '' (univ ×ˢ Ioo 0 b)) ∨
      (∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Ioo (s - ε) s, γ t ∈ e '' (univ ×ˢ Ioo 0 b)) ∧
        ∀ t ∈ Ioo s (s + ε), γ t ∈ e '' (univ ×ˢ Ioo a 0)) := by
  rw [hS] at hs
  obtain ⟨⟨q, u⟩, ⟨-, hu⟩, hqu⟩ := hs
  rw [mem_singleton_iff] at hu
  subst hu
  have hsrc : (q, (0 : ℝ)) ∈ e.source := hsource ⟨mem_univ q, ha, hb⟩
  have htarget : γ s ∈ e.target := by
    rw [← hqu]
    exact e.map_source hsrc
  have hgs : (fun t => (e.symm (γ t)).2) s = 0 := by
    change (e.symm (γ s)).2 = 0
    rw [← hqu, e.left_inv hsrc]
  have hdiff : DifferentiableAt ℝ (fun t => (e.symm (γ t)).2) s := by
    by_contra hcon
    exact hderiv (deriv_zero_of_not_differentiableAt hcon)
  have hgc : ContinuousAt (fun t => (e.symm (γ t)).2) s :=
    ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds htarget)).comp hγ).snd
  have hev : ∀ᶠ t in 𝓝 s, γ t ∈ e.target ∧ (e.symm (γ t)).2 ∈ Ioo a b := by
    have h1 : ∀ᶠ t in 𝓝 s, γ t ∈ e.target :=
      hγ.preimage_mem_nhds (e.open_target.mem_nhds htarget)
    have h2 : ∀ᶠ t in 𝓝 s, (e.symm (γ t)).2 ∈ Ioo a b := by
      refine hgc.preimage_mem_nhds ?_
      rw [show (e.symm (γ s)).2 = 0 from hgs]
      exact Ioo_mem_nhds ha hb
    exact h1.and h2
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.mem_nhds_iff.mp hev
  have hnegmem : ∀ t, dist t s < ε₁ → (e.symm (γ t)).2 < 0 →
      γ t ∈ e '' (univ ×ˢ Ioo a 0) := by
    intro t ht hgt
    obtain ⟨htgt, hgab⟩ := hε₁' ht
    exact ⟨e.symm (γ t), ⟨mem_univ _, hgab.1, hgt⟩, e.right_inv htgt⟩
  have hposmem : ∀ t, dist t s < ε₁ → 0 < (e.symm (γ t)).2 →
      γ t ∈ e '' (univ ×ˢ Ioo 0 b) := by
    intro t ht hgt
    obtain ⟨htgt, hgab⟩ := hε₁' ht
    exact ⟨e.symm (γ t), ⟨mem_univ _, hgt, hgab.2⟩, e.right_inv htgt⟩
  have hleft : ∀ ε, ε ≤ ε₁ → ∀ t ∈ Ioo (s - ε) s, dist t s < ε₁ := by
    intro ε hε t ht
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2, hε₁]⟩
  have hright : ∀ ε, ε ≤ ε₁ → ∀ t ∈ Ioo s (s + ε), dist t s < ε₁ := by
    intro ε hε t ht
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, hε₁], by linarith [ht.2]⟩
  rcases lt_or_gt_of_ne hderiv with hdneg | hdpos
  · obtain ⟨ε₂, hε₂, h2, h3⟩ :=
      exists_sign_neighborhood_of_hasDerivAt_neg hgs hdneg hdiff.hasDerivAt
    refine Or.inr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_, fun t ht => ?_⟩
    · exact hposmem t (hleft _ (min_le_left _ _) t ht)
        (h2 t ⟨by linarith [ht.1, min_le_right ε₁ ε₂], ht.2⟩)
    · exact hnegmem t (hright _ (min_le_left _ _) t ht)
        (h3 t ⟨ht.1, by linarith [ht.2, min_le_right ε₁ ε₂]⟩)
  · obtain ⟨ε₂, hε₂, h2, h3⟩ :=
      exists_sign_neighborhood_of_hasDerivAt_pos hgs hdpos hdiff.hasDerivAt
    refine Or.inl ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_, fun t ht => ?_⟩
    · exact hnegmem t (hleft _ (min_le_left _ _) t ht)
        (h2 t ⟨by linarith [ht.1, min_le_right ε₁ ε₂], ht.2⟩)
    · exact hposmem t (hright _ (min_le_left _ _) t ht)
        (h3 t ⟨ht.1, by linarith [ht.2, min_le_right ε₁ ε₂]⟩)

private theorem zmodTwo_add_one_ne_self (x : ZMod 2) : x + 1 ≠ x := by
  intro h
  have h1 : x + 1 = x + 0 := by rw [h, add_zero]
  exact one_ne_zero (add_left_cancel h1)

private theorem zmodTwo_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem zmod_two_eq_add_card_of_between (F : Finset ℝ) (a b : ℝ)
    (f : ℝ → ZMod 2)
    (hconst : ∀ t t' : ℝ, a ≤ t → t ≤ t' → t' ≤ b →
      (∀ s ∈ F, ¬ (t ≤ s ∧ s ≤ t')) → f t = f t')
    (hflip : ∀ s ∈ F, ∃ A : ZMod 2,
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (s - ε) s, f t = A) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo s (s + ε), f t = A + 1)) :
    ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ∉ F → v ∉ F → u ≤ v →
      f v = f u + ((F.filter fun s => u < s ∧ s < v).card : ZMod 2) := by
  suffices ∀ n : ℕ, ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ∉ F → v ∉ F → u ≤ v →
      (F.filter (fun s => u < s ∧ s < v)).card = n →
      f v = f u + ((F.filter (fun s => u < s ∧ s < v)).card : ZMod 2) by
    intro u v hu hv huF hvF huv
    exact this _ u v hu hv huF hvF huv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hu hv huF hvF huv hcard
    by_cases hne : (F.filter (fun s => u < s ∧ s < v)).Nonempty
    · obtain ⟨s, hsG, hsmin⟩ : ∃ s ∈ F.filter (fun s => u < s ∧ s < v),
          ∀ x ∈ F.filter (fun s => u < s ∧ s < v), s ≤ x :=
        ⟨_, Finset.min'_mem _ hne, fun x hx => Finset.min'_le _ x hx⟩
      have hsF : s ∈ F := (Finset.mem_filter.mp hsG).1
      have hsuv : u < s ∧ s < v := (Finset.mem_filter.mp hsG).2
      obtain ⟨A, ⟨ε, hε, hleft⟩, ⟨ε', hε', hright⟩⟩ := hflip s hsF
      have hnext : ∃ w : ℝ, s < w ∧ w < s + ε' ∧ w < v ∧ w ∉ F ∧
          ∀ x ∈ F, s < x → x < v → w < x := by
        by_cases hnx : ((F.filter (fun s => u < s ∧ s < v)).erase s).Nonempty
        · obtain ⟨T, hTmem, hTmin⟩ : ∃ T ∈ (F.filter (fun s => u < s ∧ s < v)).erase s,
              ∀ x ∈ (F.filter (fun s => u < s ∧ s < v)).erase s, T ≤ x :=
            ⟨_, Finset.min'_mem _ hnx, fun x hx => Finset.min'_le _ x hx⟩
          have hTmemG : T ∈ F.filter (fun s => u < s ∧ s < v) := Finset.mem_of_mem_erase hTmem
          have hTne : T ≠ s := (Finset.mem_erase.mp hTmem).1
          have hsT : s < T := lt_of_le_of_ne (hsmin T hTmemG) (Ne.symm hTne)
          have hTv : T < v := (Finset.mem_filter.mp hTmemG).2.2
          have hpos : 0 < min ε' (T - s) := lt_min hε' (sub_pos.mpr hsT)
          have hltε : min ε' (T - s) / 2 < ε' := by
            have h1 : min ε' (T - s) ≤ ε' := min_le_left _ _
            linarith only [hpos, h1]
          have hltT : min ε' (T - s) / 2 < T - s := by
            have h1 : min ε' (T - s) ≤ T - s := min_le_right _ _
            linarith only [hpos, h1]
          refine ⟨s + min ε' (T - s) / 2, by linarith only [hpos],
            by linarith only [hltε], by linarith only [hltT, hTv], ?_, ?_⟩
          · intro hwF
            have hwG : s + min ε' (T - s) / 2 ∈ F.filter (fun s => u < s ∧ s < v) :=
              Finset.mem_filter.mpr ⟨hwF, ⟨by linarith only [hsuv.1, hpos],
                by linarith only [hltT, hTv]⟩⟩
            have hwmem : s + min ε' (T - s) / 2 ∈
                (F.filter (fun s => u < s ∧ s < v)).erase s :=
              Finset.mem_erase.mpr ⟨by linarith only [hpos], hwG⟩
            exact absurd (hTmin _ hwmem) (by linarith only [hltT])
          · intro x hxF hsx hxv
            have hxG : x ∈ F.filter (fun s => u < s ∧ s < v) :=
              Finset.mem_filter.mpr ⟨hxF, ⟨lt_trans hsuv.1 hsx, hxv⟩⟩
            have hxmem : x ∈ (F.filter (fun s => u < s ∧ s < v)).erase s :=
              Finset.mem_erase.mpr ⟨ne_of_gt hsx, hxG⟩
            have hTx : T ≤ x := hTmin _ hxmem
            linarith only [hltT, hTx]
        · have hempty : (F.filter (fun s => u < s ∧ s < v)).erase s = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hnx
          have hvs : 0 < v - s := sub_pos.mpr hsuv.2
          have hpos : 0 < min ε' (v - s) := lt_min hε' hvs
          have hltε : min ε' (v - s) / 2 < ε' := by
            have h1 : min ε' (v - s) ≤ ε' := min_le_left _ _
            linarith only [hpos, h1]
          have hltT : min ε' (v - s) / 2 < v - s := by
            have h1 : min ε' (v - s) ≤ v - s := min_le_right _ _
            linarith only [hpos, h1]
          refine ⟨s + min ε' (v - s) / 2, by linarith only [hpos],
            by linarith only [hltε], by linarith only [hltT], ?_, ?_⟩
          · intro hwF
            have hwG : s + min ε' (v - s) / 2 ∈ F.filter (fun s => u < s ∧ s < v) :=
              Finset.mem_filter.mpr ⟨hwF, ⟨by linarith only [hsuv.1, hpos],
                by linarith only [hltT]⟩⟩
            have hwmem : s + min ε' (v - s) / 2 ∈
                (F.filter (fun s => u < s ∧ s < v)).erase s :=
              Finset.mem_erase.mpr ⟨by linarith only [hpos], hwG⟩
            rw [hempty] at hwmem
            simp at hwmem
          · intro x hxF hsx hxv
            exfalso
            have hxG : x ∈ F.filter (fun s => u < s ∧ s < v) :=
              Finset.mem_filter.mpr ⟨hxF, ⟨lt_trans hsuv.1 hsx, hxv⟩⟩
            have hxmem : x ∈ (F.filter (fun s => u < s ∧ s < v)).erase s :=
              Finset.mem_erase.mpr ⟨ne_of_gt hsx, hxG⟩
            rw [hempty] at hxmem
            simp at hxmem
      obtain ⟨w, hsw, hwsε, hwv, hwF, hwmin⟩ := hnext
      have hδ : 0 < min ε (s - u) := lt_min hε (sub_pos.mpr hsuv.1)
      have hδu : min ε (s - u) ≤ s - u := min_le_right _ _
      have hδε : min ε (s - u) ≤ ε := min_le_left _ _
      have ht1 : s - min ε (s - u) / 2 ∈ Ioo (s - ε) s :=
        ⟨by linarith only [hδ, hδε], by linarith only [hδ]⟩
      have hgap : ∀ x ∈ F, ¬ (u ≤ x ∧ x ≤ s - min ε (s - u) / 2) := by
        intro x hxF hx
        have hxu : u ≠ x := fun h => huF (h ▸ hxF)
        have hxG : x ∈ F.filter (fun s => u < s ∧ s < v) :=
          Finset.mem_filter.mpr ⟨hxF, ⟨lt_of_le_of_ne hx.1 hxu,
            by linarith only [hx.2, hδ, hsuv.2]⟩⟩
        have hsm : s ≤ x := hsmin x hxG
        linarith only [hx.2, hsm, hδ]
      have ht1u : u ≤ s - min ε (s - u) / 2 := by linarith only [hδ, hδu]
      have ht1b : s - min ε (s - u) / 2 ≤ b := le_trans ht1.2.le
        (le_trans hsuv.2.le hv.2)
      have hfu : f u = A := by
        have h1 : f u = f (s - min ε (s - u) / 2) :=
          hconst u (s - min ε (s - u) / 2) hu.1 ht1u ht1b hgap
        exact h1.trans (hleft _ ht1)
      have hfw : f w = A + 1 := hright w ⟨hsw, hwsε⟩
      have hsub : F.filter (fun x => w < x ∧ x < v) ⊆
          (F.filter (fun s => u < s ∧ s < v)).erase s := by
        intro x hx
        have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
        have hxw : w < x ∧ x < v := (Finset.mem_filter.mp hx).2
        exact Finset.mem_erase.mpr ⟨ne_of_gt (lt_trans hsw hxw.1), Finset.mem_filter.mpr
          ⟨hxF, ⟨lt_trans hsuv.1 (lt_trans hsw hxw.1), hxw.2⟩⟩⟩
      have hG'eq : F.filter (fun x => w < x ∧ x < v) =
          (F.filter (fun s => u < s ∧ s < v)).erase s := by
        refine Finset.Subset.antisymm hsub ?_
        intro x hx
        obtain ⟨hxne, hxG⟩ := Finset.mem_erase.mp hx
        have hxF : x ∈ F := (Finset.mem_filter.mp hxG).1
        have hxuv : u < x ∧ x < v := (Finset.mem_filter.mp hxG).2
        exact Finset.mem_filter.mpr ⟨hxF,
          ⟨hwmin x hxF (lt_of_le_of_ne (hsmin x hxG) (Ne.symm hxne)) hxuv.2, hxuv.2⟩⟩
      have hGN : (F.filter (fun x => w < x ∧ x < v)).card + 1 =
          (F.filter (fun s => u < s ∧ s < v)).card := by
        rw [hG'eq, Finset.card_erase_of_mem hsG]
        have hpos : 0 < (F.filter (fun s => u < s ∧ s < v)).card :=
          Finset.card_pos.mpr ⟨s, hsG⟩
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
      have hcard' : ((F.filter (fun x => w < x ∧ x < v)).card : ZMod 2) + 1 =
          ((F.filter (fun s => u < s ∧ s < v)).card : ZMod 2) := by
        rw [← hGN, Nat.cast_add, Nat.cast_one]
      have hlt' : (F.filter (fun x => w < x ∧ x < v)).card < n := by
        have h1 : (F.filter (fun x => w < x ∧ x < v)).card ≤
            ((F.filter (fun s => u < s ∧ s < v)).erase s).card := Finset.card_le_card hsub
        have h2 : ((F.filter (fun s => u < s ∧ s < v)).erase s).card <
            (F.filter (fun s => u < s ∧ s < v)).card := Finset.card_erase_lt_of_mem hsG
        rw [← hcard]
        exact lt_of_le_of_lt h1 h2
      have hIH := ih _ hlt' w v
        ⟨le_trans hu.1 (lt_trans hsuv.1 hsw).le, le_trans hwv.le hv.2⟩
        hv hwF hvF (le_of_lt hwv) rfl
      have hcard'' : (1 : ZMod 2) + ((F.filter (fun x => w < x ∧ x < v)).card : ZMod 2) =
          ((F.filter (fun s => u < s ∧ s < v)).card : ZMod 2) := by
        rw [add_comm, hcard']
      rw [hIH, hfw, hfu, add_assoc, hcard'']
    · have hempty : (F.filter (fun s => u < s ∧ s < v)) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, Finset.card_empty, Nat.cast_zero, add_zero]
      exact (hconst u v hu.1 huv hv.2 (by
        intro x hxF hxuv
        have hxu : u ≠ x := fun h => huF (h ▸ hxF)
        have hxv : x ≠ v := fun h => hvF (h.symm ▸ hxF)
        exact hne ⟨x, Finset.mem_filter.mpr ⟨hxF, ⟨lt_of_le_of_ne hxuv.1 hxu,
          lt_of_le_of_ne hxuv.2 hxv⟩⟩⟩)).symm

theorem not_mem_connectedComponentIn_of_odd_card_crossings [ConnectedSpace X] {S : Set M}
    (e : OpenPartialHomeomorph (X × ℝ) M) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hsource : univ ×ˢ Ioo a b ⊆ e.source) (hS : S = e '' (univ ×ˢ {0}))
    (d : TwoSidedSeparation S) {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1))
    {F : Finset ℝ} (hF : ∀ s ∈ F, s ∈ Ioo 0 1)
    (hFS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S ↔ s ∈ F)
    (htransverse : ∀ s ∈ F, deriv (fun t => (e.symm (γ t)).2) s ≠ 0)
    (hodd : Odd F.card) :
    γ 1 ∉ connectedComponentIn Sᶜ (γ 0) := by
  classical
  let f : ℝ → ZMod 2 := fun t => if γ t ∈ d.positiveSide then 1 else 0
  have hfconst : ∀ t t' : ℝ, (0 : ℝ) ≤ t → t ≤ t' → t' ≤ 1 →
      (∀ s ∈ F, ¬ (t ≤ s ∧ s ≤ t')) → f t = f t' := by
    intro t t' ht0 htt' ht'1 hnone
    have hsub : γ '' Icc t t' ⊆ Sᶜ := by
      rintro x ⟨w, hw, rfl⟩
      have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0 hw.1, le_trans hw.2 ht'1⟩
      intro hwS
      exact hnone w ((hFS w hw01).mp hwS) hw
    have hpre : IsPreconnected (γ '' Icc t t') :=
      isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc ht0 ht'1))
    rcases d.subset_positiveSide_or_subset_negativeSide hpre hsub with h | h
    · have htB : γ t ∈ d.positiveSide := h ⟨t, ⟨le_rfl, htt'⟩, rfl⟩
      have ht'B : γ t' ∈ d.positiveSide := h ⟨t', ⟨htt', le_rfl⟩, rfl⟩
      change (if γ t ∈ d.positiveSide then (1 : ZMod 2) else 0) =
        (if γ t' ∈ d.positiveSide then (1 : ZMod 2) else 0)
      rw [ite_eq_left htB, ite_eq_left ht'B]
    · have htB : γ t ∉ d.positiveSide :=
        fun hcon => Set.disjoint_left.mp d.disjoint hcon (h ⟨t, ⟨le_rfl, htt'⟩, rfl⟩)
      have ht'B : γ t' ∉ d.positiveSide :=
        fun hcon => Set.disjoint_left.mp d.disjoint hcon (h ⟨t', ⟨htt', le_rfl⟩, rfl⟩)
      change (if γ t ∈ d.positiveSide then (1 : ZMod 2) else 0) =
        (if γ t' ∈ d.positiveSide then (1 : ZMod 2) else 0)
      rw [ite_eq_right htB, ite_eq_right ht'B]
  have hflip : ∀ s ∈ F, ∃ A : ZMod 2,
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (s - ε) s, f t = A) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo s (s + ε), f t = A + 1) := by
    intro s hs
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 := hF s hs
    have hγs : γ s ∈ S := (hFS s ⟨hsIoo.1.le, hsIoo.2.le⟩).mpr hs
    have hγc : ContinuousAt γ s := hγ.continuousAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
    have hloc := exists_collar_band_neighborhood_of_deriv_ne_zero e ha hb hsource hS hγc hγs
      (htransverse s hs)
    have hpos : ∀ {t : ℝ}, γ t ∈ d.positiveSide → f t = 1 := fun h => ite_eq_left h
    have hneg : ∀ {t : ℝ}, γ t ∈ d.negativeSide → f t = 0 :=
      fun h => ite_eq_right (fun hcon => Set.disjoint_left.mp d.disjoint hcon h)
    rcases collar_bands_opposite_sides e ha hb hsource hS d with ⟨hNB, hPE⟩ | ⟨hNE, hPB⟩
    · rcases hloc with ⟨ε, hε, h1, h2⟩ | ⟨ε, hε, h1, h2⟩
      · refine ⟨1, ⟨ε, hε, fun t ht => hpos (hNB (h1 t ht))⟩, ⟨ε, hε, fun t ht => ?_⟩⟩
        rw [hneg (hPE (h2 t ht)), zmodTwo_one_add_one]
      · refine ⟨0, ⟨ε, hε, fun t ht => hneg (hPE (h1 t ht))⟩, ⟨ε, hε, fun t ht => ?_⟩⟩
        rw [hpos (hNB (h2 t ht)), zero_add]
    · rcases hloc with ⟨ε, hε, h1, h2⟩ | ⟨ε, hε, h1, h2⟩
      · refine ⟨0, ⟨ε, hε, fun t ht => hneg (hNE (h1 t ht))⟩, ⟨ε, hε, fun t ht => ?_⟩⟩
        rw [hpos (hPB (h2 t ht)), zero_add]
      · refine ⟨1, ⟨ε, hε, fun t ht => hpos (hPB (h1 t ht))⟩, ⟨ε, hε, fun t ht => ?_⟩⟩
        rw [hneg (hNE (h2 t ht)), zmodTwo_one_add_one]
  have h0 : (0 : ℝ) ∉ F := fun h => lt_irrefl _ (hF 0 h).1
  have h1 : (1 : ℝ) ∉ F := fun h => lt_irrefl _ (hF 1 h).2
  have hpar := zmod_two_eq_add_card_of_between F 0 1 f hfconst hflip 0 1
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h0 h1 zero_le_one
  have hfilter : F.filter (fun s => 0 < s ∧ s < 1) = F :=
    Finset.filter_true_of_mem (fun s hs => hF s hs)
  rw [hfilter, ZMod.natCast_eq_one_iff_odd.mpr hodd] at hpar
  have hne01 : f 1 ≠ f 0 := fun hcon => zmodTwo_add_one_ne_self (f 0) (hpar.symm.trans hcon)
  have hp : γ 0 ∈ d.positiveSide ∪ d.negativeSide := by
    rw [d.union_eq_compl]
    exact fun h => h0 ((hFS 0 ⟨le_rfl, zero_le_one⟩).mp h)
  have hz : γ 1 ∈ d.positiveSide ∪ d.negativeSide := by
    rw [d.union_eq_compl]
    exact fun h => h1 ((hFS 1 ⟨zero_le_one, le_rfl⟩).mp h)
  by_cases hpB : γ 0 ∈ d.positiveSide
  · have hzB : γ 1 ∉ d.positiveSide := by
      intro hzB
      apply hne01
      change (if γ 1 ∈ d.positiveSide then (1 : ZMod 2) else 0) =
        (if γ 0 ∈ d.positiveSide then (1 : ZMod 2) else 0)
      rw [ite_eq_left hzB, ite_eq_left hpB]
    exact d.not_mem_connectedComponentIn_of_mem_other_side_symm hpB (hz.resolve_left hzB)
  · have hzB : γ 1 ∈ d.positiveSide := by
      by_contra hzB
      apply hne01
      change (if γ 1 ∈ d.positiveSide then (1 : ZMod 2) else 0) =
        (if γ 0 ∈ d.positiveSide then (1 : ZMod 2) else 0)
      rw [ite_eq_right hzB, ite_eq_right hpB]
    exact d.not_mem_connectedComponentIn_of_mem_other_side (hp.resolve_left hpB) hzB

end DifferentialGeometry.Topology.ThreeManifold
