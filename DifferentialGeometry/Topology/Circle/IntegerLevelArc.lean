module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

private noncomputable def circleArc (a b : ℝ) : Path (Circle.exp a) (Circle.exp b) :=
  (Path.segment a b).map (f := Circle.exp) Circle.exp.continuous

private lemma circleArc_apply (a b : ℝ) (t : unitInterval) :
    circleArc a b t = Circle.exp ((Path.segment a b) t) := by
  simp [circleArc, Path.map_coe]

private lemma circleArc_interior_angle {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo 0 1) :
    ((Path.segment a b) t : ℝ) ∈ Ioo a b := by
  have h : (Path.segment a b) t = (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_ring]
  rw [h]
  constructor <;> nlinarith [ht.1, ht.2]

private lemma circleArc_interior_exp {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo 0 1) :
    ∃ u ∈ Ioo a b, circleArc a b t = Circle.exp u :=
  ⟨((Path.segment a b) t : ℝ), circleArc_interior_angle hab ht, circleArc_apply a b t⟩

private lemma angle_exp (z s : Circle) :
    Circle.exp (Complex.arg z + Circle.angleDiff z s) = s := by
  rw [Circle.exp_add, Circle.exp_arg, mul_comm, Circle.exp_angleDiff_mul]

private lemma lt_of_continuousOn_of_endpoint_values
    {f : ℝ → ℝ} {m : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hsome : m < f 0 ∨ m < f 1)
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≠ m) :
    ∀ t ∈ Ioo (0 : ℝ) 1, m < f t := by
  intro t ht
  by_contra hnot
  have hlt : f t < m := lt_of_le_of_ne (not_lt.mp hnot) (hne t ht)
  rcases hsome with hleft | hright
  · have hcont : ContinuousOn f (Icc 0 (t : ℝ)) :=
      hf.mono (Icc_subset_Icc le_rfl ht.2.le)
    have hmem : m ∈ Icc (f t) (f 0) := ⟨hlt.le, hleft.le⟩
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht.1.le hcont hmem
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
      intro hzero
      rw [← hzero] at hfu
      linarith)
    exact hne u ⟨hu0, hu.2.trans_lt ht.2⟩ hfu
  · have hcont : ContinuousOn f (Icc (t : ℝ) 1) :=
      hf.mono (Icc_subset_Icc ht.1.le le_rfl)
    have hmem : m ∈ Icc (f t) (f 1) := ⟨hlt.le, hright.le⟩
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.2.le hcont hmem
    have htu : t < u := lt_of_le_of_ne hu.1 (by
      intro hut
      rw [← hut] at hfu
      linarith)
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 (by
      intro hut
      rw [hut] at hfu
      linarith)
    exact hne u ⟨lt_trans ht.1 htu, hu1⟩ hfu

private lemma no_int_between (m : ℤ) {r : ℝ}
    (hlo : (m : ℝ) < r) (hhi : r < (m : ℝ) + 1) : ¬ ∃ k : ℤ, r = k := by
  rintro ⟨k, rfl⟩
  have hklo : m < k := by exact_mod_cast hlo
  have hkhi : k < m + 1 := by exact_mod_cast hhi
  omega

theorem exists_arc_between_integer_levels (g : Circle → ℝ) (hg : Continuous g)
    (q : Finset Circle)
    (hmarks : ∀ x, (∃ m : ℤ, g x = m) ↔ x ∈ q) (hq : q.Nonempty)
    (hcross : ∀ x ∈ q, (∃ y, g y < g x) ∧ ∃ z, g x < g z) :
    ∃ x y : Circle, x ≠ y ∧ ∃ m : ℤ, g x = m ∧ g y = m ∧
      (∀ z, z ∈ q → g z ≤ (m : ℝ)) ∧
      ∃ γ : Path x y, Set.range γ ⊆ {z | (m : ℝ) ≤ g z ∧ g z ≤ (m : ℝ) + 1} ∧
        ∀ t, γ t ∈ q → γ t = x ∨ γ t = y := by
  classical
  obtain ⟨a, haq, hmax⟩ := Finset.exists_max_image q g hq
  obtain ⟨m, hm⟩ := (hmarks a).mpr haq
  have hmax' : ∀ x ∈ q, g x ≤ (m : ℝ) := by
    intro x hx
    rw [← hm]
    exact hmax x hx
  let S : Finset Circle := q.filter fun x => g x = (m : ℝ)
  have haS : a ∈ S := by
    simp only [S, Finset.mem_filter]
    exact ⟨haq, hm⟩
  have hS_nonempty : S.Nonempty := ⟨a, haS⟩
  have htwo : ∃ y ∈ S, y ≠ a := by
    by_contra h
    push Not at h
    obtain ⟨b, hbgt⟩ := (hcross a haq).2
    obtain ⟨c, hclt⟩ := (hcross a haq).1
    have hba : b ≠ a := by
      intro h'
      rw [h'] at hbgt
      exact lt_irrefl _ hbgt
    have hca : c ≠ a := by
      intro h'
      rw [h'] at hclt
      exact lt_irrefl _ hclt
    have hjoined : JoinedIn ({a}ᶜ : Set Circle) c b :=
      (Circle.isPathConnected_compl_singleton a).joinedIn (x := c) (y := b)
        (by simp [hca]) (by simp [hba])
    let γ : Path c b := hjoined.somePath
    have hγa : ∀ t, γ t ≠ a := by
      intro t
      have hmem : hjoined.somePath t ∈ ({a}ᶜ : Set Circle) := hjoined.somePath_mem t
      have hne : hjoined.somePath t ≠ a := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hmem
      simpa only [γ] using hne
    have hcont : Continuous (g ∘ γ) := hg.comp γ.continuous
    have hmem : (m : ℝ) ∈ Icc ((g ∘ γ) 0) ((g ∘ γ) 1) := by
      constructor
      · simp only [Function.comp_apply, γ, Path.source]
        rw [← hm]
        exact hclt.le
      · simp only [Function.comp_apply, γ, Path.target]
        rw [← hm]
        exact hbgt.le
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    have hgt' : g (γ t) = (m : ℝ) := by simpa [Function.comp_apply] using hgt
    have hzq : γ t ∈ q := (hmarks (γ t)).mp ⟨m, hgt'⟩
    have hzS : γ t ∈ S := by
      simp only [S, Finset.mem_filter]
      exact ⟨hzq, hgt'⟩
    exact hγa t (h _ hzS)
  obtain ⟨z, hzgt⟩ := (hcross a haq).2
  obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S (fun s => Circle.angleDiff z s) hS_nonempty
  have hxq : x ∈ q := (Finset.mem_filter.mp hxS).1
  have hxm : g x = (m : ℝ) := (Finset.mem_filter.mp hxS).2
  have hz_not_mem (s : Circle) (hs : s ∈ S) : z ≠ s := by
    intro hzs
    rw [hzs] at hzgt
    have hsm : g s = (m : ℝ) := (Finset.mem_filter.mp hs).2
    linarith
  have hzgt' : (m : ℝ) < g z := by
    rw [← hm]
    exact hzgt
  let θ : ℝ := Complex.arg z
  let φ : Circle → ℝ := fun s => θ + Circle.angleDiff z s
  have hφ_exp : ∀ s, Circle.exp (φ s) = s := by
    intro s
    exact angle_exp z s
  have hφ_gt : ∀ s ∈ S, θ < φ s := by
    intro s hs
    dsimp [φ]
    linarith [Circle.angleDiff_pos (hz_not_mem s hs)]
  have hφ_lt : ∀ s ∈ S, φ s < θ + 2 * Real.pi := by
    intro s hs
    dsimp [φ]
    linarith [Circle.angleDiff_lt_two_pi z s]
  have hxminφ : ∀ s ∈ S, φ x ≤ φ s := by
    intro s hs
    dsimp [φ]
    linarith [hxmin s hs]
  have hSx_nonempty : (S.erase x).Nonempty := by
    rcases htwo with ⟨y, hyS, hya⟩
    by_cases hyx : y = x
    · refine ⟨a, Finset.mem_erase.mpr ⟨?_, haS⟩⟩
      intro hax
      exact hya (hyx.trans hax.symm)
    · exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
  obtain ⟨y, hySx, hymax⟩ := Finset.exists_max_image (S.erase x) (fun s => φ s) hSx_nonempty
  have hyS : y ∈ S := Finset.mem_of_mem_erase hySx
  have hyx : y ≠ x := (Finset.mem_erase.mp hySx).1
  have hyq : y ∈ q := (Finset.mem_filter.mp hyS).1
  have hym : g y = (m : ℝ) := (Finset.mem_filter.mp hyS).2
  have hθ_lt_y : θ < φ y := hφ_gt y hyS
  have hx_lt_top : φ x < θ + 2 * Real.pi := hφ_lt x hxS
  have hy_lt_top : φ y < θ + 2 * Real.pi := hφ_lt y hyS
  have hθ_lt_x : θ < φ x := hφ_gt x hxS
  have hfirst_noS : ∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 →
      circleArc (φ y) (θ + 2 * Real.pi) t ∉ S := by
    intro t ht hsS
    obtain ⟨u, hu, hueq⟩ := circleArc_interior_exp (a := φ y) (b := θ + 2 * Real.pi)
      (by linarith [hφ_lt y hyS]) ht
    have hsu : Circle.exp u = circleArc (φ y) (θ + 2 * Real.pi) t := hueq.symm
    have hsu' : Circle.exp u = Circle.exp (φ (circleArc (φ y) (θ + 2 * Real.pi) t)) := by
      rw [hφ_exp]
      exact hsu
    have hu_mem : u ∈ Ioc θ (θ + 2 * Real.pi) :=
      ⟨lt_trans hθ_lt_y hu.1, hu.2.le⟩
    have hs_mem : φ (circleArc (φ y) (θ + 2 * Real.pi) t) ∈ Ioc θ (θ + 2 * Real.pi) :=
      ⟨hφ_gt _ hsS, (hφ_lt _ hsS).le⟩
    have hinj := Circle.exp_injOn_Ioc (a := θ) (b := θ + 2 * Real.pi) (by
      linarith [Real.pi_pos])
    have hangle : u = φ (circleArc (φ y) (θ + 2 * Real.pi) t) :=
      hinj hu_mem hs_mem hsu'
    have hle : φ (circleArc (φ y) (θ + 2 * Real.pi) t) ≤ φ y := by
      by_cases hsx : circleArc (φ y) (θ + 2 * Real.pi) t = x
      · rw [hsx]
        exact hxminφ y hyS
      · exact hymax _ (Finset.mem_erase.mpr ⟨hsx, hsS⟩)
    rw [hangle] at hu
    exact (not_lt_of_ge hle) hu.1
  have hsecond_noS : ∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 →
      circleArc θ (φ x) t ∉ S := by
    intro t ht hsS
    obtain ⟨u, hu, hueq⟩ := circleArc_interior_exp (a := θ) (b := φ x) hθ_lt_x ht
    have hsu : Circle.exp u = circleArc θ (φ x) t := hueq.symm
    have hsu' : Circle.exp u = Circle.exp (φ (circleArc θ (φ x) t)) := by
      rw [hφ_exp]
      exact hsu
    have hu_mem : u ∈ Ioc θ (θ + 2 * Real.pi) :=
      ⟨hu.1, (lt_trans hu.2 hx_lt_top).le⟩
    have hs_mem : φ (circleArc θ (φ x) t) ∈ Ioc θ (θ + 2 * Real.pi) :=
      ⟨hφ_gt _ hsS, (hφ_lt _ hsS).le⟩
    have hinj := Circle.exp_injOn_Ioc (a := θ) (b := θ + 2 * Real.pi) (by
      linarith [Real.pi_pos])
    have hangle : u = φ (circleArc θ (φ x) t) :=
      hinj hu_mem hs_mem hsu'
    rw [hangle] at hu
    exact (not_lt_of_ge (hxminφ _ hsS)) hu.2
  have hupper : ∀ w : Circle, g w < (m : ℝ) + 1 := by
    intro w
    by_contra hnot
    have hge : (m : ℝ) + 1 ≤ g w := le_of_not_gt hnot
    let η : Path a w := PathConnectedSpace.somePath a w
    have hcont : Continuous (g ∘ η) := hg.comp η.continuous
    have hmem : ((m : ℝ) + 1) ∈ Icc ((g ∘ η) 0) ((g ∘ η) 1) := by
      constructor
      · simp only [Function.comp_apply, η, Path.source]
        linarith
      · simp only [Function.comp_apply, η, Path.target]
        exact hge
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    have hgt' : g (η t) = (m : ℝ) + 1 := by simpa [Function.comp_apply] using hgt
    have hqη : η t ∈ q := (hmarks (η t)).mp ⟨m + 1, by push_cast; exact hgt'⟩
    have := hmax' _ hqη
    linarith
  have hleft_band : ∀ t ∈ Ioo (0 : ℝ) 1,
      (m : ℝ) < g ((circleArc (φ y) (θ + 2 * Real.pi)).extend t) := by
    apply lt_of_continuousOn_of_endpoint_values
      (f := fun t : ℝ => g ((circleArc (φ y) (θ + 2 * Real.pi)).extend t))
      (m := (m : ℝ))
    · exact (hg.comp (circleArc _ _).continuous_extend).continuousOn
    · right
      rw [(circleArc _ _).extend_one, Circle.exp_add_two_pi, Circle.exp_arg]
      exact hzgt' 
    · intro t ht hgt
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hpath : (circleArc (φ y) (θ + 2 * Real.pi)).extend t =
          circleArc (φ y) (θ + 2 * Real.pi) ⟨t, htIcc⟩ :=
        (circleArc _ _).extend_apply htIcc
      rw [hpath] at hgt
      have hmemS : circleArc (φ y) (θ + 2 * Real.pi) ⟨t, htIcc⟩ ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨(hmarks _).mp ⟨m, hgt⟩, hgt⟩
      exact hfirst_noS ⟨t, htIcc⟩ ht hmemS
  have hright_band : ∀ t ∈ Ioo (0 : ℝ) 1,
      (m : ℝ) < g ((circleArc θ (φ x)).extend t) := by
    apply lt_of_continuousOn_of_endpoint_values
      (f := fun t : ℝ => g ((circleArc θ (φ x)).extend t))
      (m := (m : ℝ))
    · exact (hg.comp (circleArc _ _).continuous_extend).continuousOn
    · left
      rw [(circleArc _ _).extend_zero, Circle.exp_arg]
      exact hzgt' 
    · intro t ht hgt
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hpath : (circleArc θ (φ x)).extend t =
          circleArc θ (φ x) ⟨t, htIcc⟩ :=
        (circleArc _ _).extend_apply htIcc
      rw [hpath] at hgt
      have hmemS : circleArc θ (φ x) ⟨t, htIcc⟩ ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨(hmarks _).mp ⟨m, hgt⟩, hgt⟩
      exact hsecond_noS ⟨t, htIcc⟩ ht hmemS
  let p₁ : Path (Circle.exp (φ y)) (Circle.exp (θ + 2 * Real.pi)) :=
    circleArc (φ y) (θ + 2 * Real.pi)
  let p₂ : Path (Circle.exp θ) (Circle.exp (φ x)) := circleArc θ (φ x)
  have hzexp : Circle.exp (θ + 2 * Real.pi) = Circle.exp θ := by
    rw [Circle.exp_add_two_pi]
  let p : Path (Circle.exp (φ y)) (Circle.exp (φ x)) :=
    p₁.trans (p₂.cast hzexp rfl)
  let γ : Path y x := p.cast (hφ_exp y).symm (hφ_exp x).symm
  have hband_interior : ∀ t ∈ Ioo (0 : ℝ) 1,
      (m : ℝ) < g (γ.extend t) ∧ g (γ.extend t) < (m : ℝ) + 1 := by
    intro t ht
    have hγp : γ.extend t = p.extend t := by
      change (p.cast (hφ_exp y).symm (hφ_exp x).symm).extend t = p.extend t
      rw [Path.extend_cast]
    constructor
    · rcases le_or_gt t (1 / 2) with hle | hgt
      · by_cases hhalf : t = 1 / 2
        · have hp : p.extend t = p₁.extend 1 := by
            have h := Path.extend_trans_of_le_half p₁ (p₂.cast hzexp rfl)
              (t := (1 / 2 : ℝ)) (by norm_num)
            simpa [hhalf] using h
          rw [hγp, hp, Path.extend_one, hzexp, Circle.exp_arg]
          exact hzgt' 
        · have htlt : t < 1 / 2 := lt_of_le_of_ne hle hhalf
          have hu : 2 * t ∈ Ioo (0 : ℝ) 1 := by
            constructor <;> nlinarith [ht.1, ht.2, htlt]
          have hp : p.extend t = p₁.extend (2 * t) :=
            Path.extend_trans_of_le_half p₁ (p₂.cast hzexp rfl) hle
          rw [hγp, hp]
          exact hleft_band (2 * t) hu
      · have hu : 2 * t - 1 ∈ Ioo (0 : ℝ) 1 := by
          constructor <;> nlinarith [ht.1, ht.2, hgt]
        have hp : p.extend t = (p₂.cast hzexp rfl).extend (2 * t - 1) :=
          Path.extend_trans_of_half_le p₁ (p₂.cast hzexp rfl) hgt.le
        rw [hγp, hp, Path.extend_cast]
        exact hright_band (2 * t - 1) hu
    · rw [hγp]
      exact hupper (γ.extend t)
  have hband_strict : ∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 →
      (m : ℝ) < g (γ t) ∧ g (γ t) < (m : ℝ) + 1 := by
    intro t ht
    have h := hband_interior t ht
    have hγt : γ t = γ.extend t := ((γ).extend_apply t.2).symm
    rwa [hγt]
  have hband : ∀ t : unitInterval,
      (m : ℝ) ≤ g (γ t) ∧ g (γ t) ≤ (m : ℝ) + 1 := by
    intro t
    by_cases ht : (t : ℝ) ∈ Ioo 0 1
    · exact ⟨(hband_strict t ht).1.le, (hband_strict t ht).2.le⟩
    · have ht0 : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
        rcases lt_or_eq_of_le t.2.1 with h | h
        · rcases lt_or_eq_of_le t.2.2 with h' | h'
          · exact (ht ⟨h, h'⟩).elim
          · exact Or.inr h'
        · exact Or.inl h.symm
      rcases ht0 with h | h
      · have ht' : t = 0 := Subtype.ext h
        rw [ht', Path.source γ]
        exact ⟨by rw [hym], (hupper y).le⟩
      · have ht' : t = 1 := Subtype.ext h
        rw [ht', Path.target γ]
        exact ⟨by rw [hxm], (hupper x).le⟩
  refine ⟨y, x, hyx, m, hym, hxm, hmax', γ, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, rfl⟩ := hz
    exact ⟨(hband t).1, (hband t).2⟩
  · intro t htq
    by_contra hnot
    push Not at hnot
    have htIoo : (t : ℝ) ∈ Ioo 0 1 := by
      constructor
      · rcases lt_or_eq_of_le t.2.1 with h | h
        · exact h
        · exfalso
          have ht0 : t = 0 := Subtype.ext h.symm
          have : γ t = y := ht0 ▸ Path.source γ
          exact hnot.1 this
      · rcases lt_or_eq_of_le t.2.2 with h | h
        · exact h
        · exfalso
          have ht1 : t = 1 := Subtype.ext h
          have : γ t = x := ht1 ▸ Path.target γ
          exact hnot.2 this
    have hbandt := hband_strict t htIoo
    have hint : ∃ k : ℤ, g (γ t) = k := (hmarks (γ t)).mpr htq
    exact no_int_between m hbandt.1 hbandt.2 hint

end DifferentialGeometry.Topology
