module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem abs_sub_le_mul_of_abs_deriv_le_of_finite {u : ℝ → ℝ} {L : ℝ} {S : Set ℝ}
    (hS : S.Finite) : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Icc a b, DifferentiableAt ℝ u s) →
      (∀ s ∈ Ioo a b, s ∉ S → |deriv u s| ≤ L) → |u b - u a| ≤ L * (b - a) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro a b hab hdiff hbound
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u hlt
      (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdiff s (Ioo_subset_Icc_self hs)).differentiableWithinAt)
    have hb := hbound c hc (by simp)
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hb
    exact hb
  | @insert p S' hp _ ih =>
    intro a b hab hdiff hbound
    by_cases hpab : p ∈ Ioo a b
    · have h1 := ih hpab.1.le (fun s hs => hdiff s ⟨hs.1, hs.2.trans hpab.2.le⟩)
        (fun s hs hsS => hbound s ⟨hs.1, hs.2.trans hpab.2⟩ (by
          rintro (rfl | h)
          · exact lt_irrefl _ hs.2
          · exact hsS h))
      have h2 := ih hpab.2.le (fun s hs => hdiff s ⟨hpab.1.le.trans hs.1, hs.2⟩)
        (fun s hs hsS => hbound s ⟨hpab.1.trans hs.1, hs.2⟩ (by
          rintro (rfl | h)
          · exact lt_irrefl _ hs.1
          · exact hsS h))
      calc |u b - u a| = |(u b - u p) + (u p - u a)| := by ring_nf
        _ ≤ |u b - u p| + |u p - u a| := abs_add_le _ _
        _ ≤ L * (b - p) + L * (p - a) := add_le_add h2 h1
        _ = L * (b - a) := by ring
    · exact ih hab hdiff (fun s hs hsS => hbound s hs (by
        rintro (rfl | h)
        · exact hpab hs
        · exact hsS h))

theorem le_two_mul_of_abs_deriv_le_mul_sq_of_right_le_of_finite {u : ℝ → ℝ} {B K a b : ℝ}
    {S : Set ℝ} (hS : S.Finite) (hB : 0 < B) (hK : 0 ≤ K)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, s ∉ S → B < u s → |deriv u s| ≤ K * u s ^ 2) (hb : u b ≤ B)
    (hlen : K * (b - a) ≤ 1 / (2 * B)) : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
  intro s₁ hs₁
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn u (Icc a b) := fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
  let T := {s ∈ Icc s₁ b | u s ≤ B}
  have hsub : Icc s₁ b ⊆ Icc a b := Icc_subset_Icc_left hs₁.1
  have hTclosed : IsClosed T :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨b, ⟨hs₁.2, le_rfl⟩, hb⟩
  have hTbdd : BddBelow T := ⟨s₁, fun s hs => hs.1.1⟩
  set c := sInf T with hc
  have hcT : c ∈ T := hTclosed.csInf_mem hTne hTbdd
  have hs₁c : s₁ < c := by
    rcases hcT.1.1.eq_or_lt with h | h
    · rw [← h] at hcT
      linarith [hcT.2]
    · exact h
  have hgt : ∀ s ∈ Ico s₁ c, B < u s := by
    intro s hs
    by_contra hle
    push Not at hle
    exact absurd (csInf_le hTbdd ⟨⟨hs.1, hs.2.le.trans hcT.1.2⟩, hle⟩) (not_le.mpr hs.2)
  have hsc : Icc s₁ c ⊆ Icc a b := fun s hs => hsub ⟨hs.1, hs.2.trans hcT.1.2⟩
  have hge : ∀ s ∈ Icc s₁ c, B ≤ u s := by
    have hclosed : IsClosed {s ∈ Icc s₁ c | B ≤ u s} :=
      (hcont.mono hsc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hIco : Ico s₁ c ⊆ {s ∈ Icc s₁ c | B ≤ u s} :=
      fun s hs => ⟨Ico_subset_Icc_self hs, (hgt s hs).le⟩
    have hcl := hclosed.closure_subset_iff.mpr hIco
    rw [closure_Ico hs₁c.ne] at hcl
    exact fun s hs => (hcl hs).2
  have hpos : ∀ s ∈ Icc s₁ c, 0 < u s := fun s hs => hB.trans_le (hge s hs)
  have hmvt := abs_sub_le_mul_of_abs_deriv_le_of_finite (u := fun s => (u s)⁻¹) (L := K) hS
    hs₁c.le (fun s hs => ((hdiff s (hsc hs)).inv (hpos s hs).ne'))
    (fun s hs hsS => by
      have hs' := Ioo_subset_Icc_self hs
      change |deriv (u⁻¹) s| ≤ K
      rw [((hdiff s (hsc hs')).hasDerivAt.inv (hpos s hs').ne').deriv, abs_div, abs_neg,
        abs_of_pos (pow_pos (hpos s hs') 2), div_le_iff₀ (pow_pos (hpos s hs') 2)]
      exact hder s (hsc hs') hsS (hgt s (Ioo_subset_Ico_self hs)))
  have hcb : c - s₁ ≤ b - a := by linarith [hcT.1.2, hs₁.1]
  have hKlen : K * (c - s₁) ≤ 1 / (2 * B) := (mul_le_mul_of_nonneg_left hcb hK).trans hlen
  have hinvc : 1 / B ≤ (u c)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (hpos c ⟨hs₁c.le, le_rfl⟩) hcT.2
  have hdiffle : (u c)⁻¹ - (u s₁)⁻¹ ≤ K * (c - s₁) := (le_abs_self _).trans hmvt
  have hfinal : 1 / (2 * B) ≤ (u s₁)⁻¹ := by
    have : 1 / B - 1 / (2 * B) = 1 / (2 * B) := by field_simp; ring
    linarith
  have hu1 : 0 < u s₁ := by linarith
  rw [one_div, inv_le_inv₀ (by positivity) hu1] at hfinal
  linarith

theorem half_lt_of_abs_deriv_le_mul_sq_of_le_right_of_finite {u : ℝ → ℝ} {A K a b : ℝ}
    {S : Set ℝ} (hS : S.Finite) (hA : 0 < A) (hK : 0 ≤ K)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, s ∉ S → A / 2 < u s → |deriv u s| ≤ K * u s ^ 2) (hb : A ≤ u b)
    (hlen : K * (b - a) ≤ 1 / (2 * A)) : ∀ s ∈ Icc a b, A / 2 < u s := by
  intro s₁ hs₁
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn u (Icc a b) := fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
  let T := {s ∈ Icc s₁ b | u s ≤ A / 2}
  have hsub : Icc s₁ b ⊆ Icc a b := Icc_subset_Icc_left hs₁.1
  have hTclosed : IsClosed T :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨s₁, ⟨le_rfl, hs₁.2⟩, hle⟩
  have hTbdd : BddAbove T := ⟨b, fun s hs => hs.1.2⟩
  set c := sSup T with hc
  have hcT : c ∈ T := hTclosed.csSup_mem hTne hTbdd
  have hcb : c < b := by
    rcases hcT.1.2.eq_or_lt with h | h
    · rw [h] at hcT
      linarith [hcT.2]
    · exact h
  have hgt : ∀ s ∈ Ioc c b, A / 2 < u s := by
    intro s hs
    by_contra hle'
    push Not at hle'
    exact absurd (le_csSup hTbdd ⟨⟨hcT.1.1.trans hs.1.le, hs.2⟩, hle'⟩) (not_le.mpr hs.1)
  have hsc : Icc c b ⊆ Icc a b := fun s hs => hsub ⟨hcT.1.1.trans hs.1, hs.2⟩
  have hge : ∀ s ∈ Icc c b, A / 2 ≤ u s := by
    have hclosed : IsClosed {s ∈ Icc c b | A / 2 ≤ u s} :=
      (hcont.mono hsc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hIoc : Ioc c b ⊆ {s ∈ Icc c b | A / 2 ≤ u s} :=
      fun s hs => ⟨Ioc_subset_Icc_self hs, (hgt s hs).le⟩
    have hcl := hclosed.closure_subset_iff.mpr hIoc
    rw [closure_Ioc hcb.ne] at hcl
    exact fun s hs => (hcl hs).2
  have hpos : ∀ s ∈ Icc c b, 0 < u s := fun s hs => (half_pos hA).trans_le (hge s hs)
  have hmvt := abs_sub_le_mul_of_abs_deriv_le_of_finite (u := fun s => (u s)⁻¹) (L := K) hS
    hcb.le (fun s hs => ((hdiff s (hsc hs)).inv (hpos s hs).ne'))
    (fun s hs hsS => by
      have hs' := Ioo_subset_Icc_self hs
      change |deriv (u⁻¹) s| ≤ K
      rw [((hdiff s (hsc hs')).hasDerivAt.inv (hpos s hs').ne').deriv, abs_div, abs_neg,
        abs_of_pos (pow_pos (hpos s hs') 2), div_le_iff₀ (pow_pos (hpos s hs') 2)]
      exact hder s (hsc hs') hsS (hgt s (Ioo_subset_Ioc_self hs)))
  have hlenc : b - c ≤ b - a := by linarith [hcT.1.1, hs₁.1]
  have hKlen : K * (b - c) ≤ 1 / (2 * A) := (mul_le_mul_of_nonneg_left hlenc hK).trans hlen
  have hinvb : (u b)⁻¹ ≤ 1 / A := by
    rw [one_div]
    exact inv_anti₀ hA hb
  have hinvc : 2 / A ≤ (u c)⁻¹ := by
    have hu : 0 < u c := hpos c ⟨le_rfl, hcb.le⟩
    have h1 := inv_anti₀ hu hcT.2
    have h2 : (A / 2)⁻¹ = 2 / A := by field_simp
    linarith
  have hdiffle : (u c)⁻¹ - (u b)⁻¹ ≤ K * (b - c) := by
    rw [abs_sub_comm] at hmvt
    exact (le_abs_self _).trans hmvt
  have : 1 / A + 1 / (2 * A) < 2 / A := by
    have : 1 / A + 1 / (2 * A) = 3 / (2 * A) := by field_simp; ring
    rw [this, div_lt_div_iff₀ (by positivity) hA]
    nlinarith
  linarith

theorem finite_preimage_neg_and_differentiableAt_comp_neg {u : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s) :
    (Neg.neg ⁻¹' S).Finite ∧
      ∀ s ∈ Icc (-b) (-a), DifferentiableAt ℝ (fun v => u (-v)) s := by
  refine ⟨hS.preimage (neg_injective.injOn), fun s hs => ?_⟩
  exact (hdiff (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
    (differentiableAt_neg_iff.mpr differentiableAt_id)

theorem le_two_mul_of_abs_deriv_le_mul_sq_of_left_le_of_finite {u : ℝ → ℝ} {B K a b : ℝ}
    {S : Set ℝ} (hS : S.Finite) (hB : 0 < B) (hK : 0 ≤ K)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, s ∉ S → B < u s → |deriv u s| ≤ K * u s ^ 2) (ha : u a ≤ B)
    (hlen : K * (b - a) ≤ 1 / (2 * B)) : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
  obtain ⟨hS', hdiff'⟩ := finite_preimage_neg_and_differentiableAt_comp_neg hS hdiff
  have hmem : ∀ s ∈ Icc (-b) (-a), -s ∈ Icc a b :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv := le_two_mul_of_abs_deriv_le_mul_sq_of_right_le_of_finite (u := fun s => u (-s))
    (a := -b) (b := -a) hS' hB hK hdiff'
    (fun s hs hsS hlt => by
      rw [deriv_comp_neg, abs_neg]
      exact hder (-s) (hmem s hs) hsS hlt)
    (by simpa only [neg_neg] using ha) (by linarith)
  intro s hs
  simpa only [neg_neg] using hv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem half_lt_of_abs_deriv_le_mul_sq_of_le_left_of_finite {u : ℝ → ℝ} {A K a b : ℝ}
    {S : Set ℝ} (hS : S.Finite) (hA : 0 < A) (hK : 0 ≤ K)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, s ∉ S → A / 2 < u s → |deriv u s| ≤ K * u s ^ 2) (ha : A ≤ u a)
    (hlen : K * (b - a) ≤ 1 / (2 * A)) : ∀ s ∈ Icc a b, A / 2 < u s := by
  obtain ⟨hS', hdiff'⟩ := finite_preimage_neg_and_differentiableAt_comp_neg hS hdiff
  have hmem : ∀ s ∈ Icc (-b) (-a), -s ∈ Icc a b :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv := half_lt_of_abs_deriv_le_mul_sq_of_le_right_of_finite (u := fun s => u (-s))
    (a := -b) (b := -a) hS' hA hK hdiff'
    (fun s hs hsS hlt => by
      rw [deriv_comp_neg, abs_neg]
      exact hder (-s) (hmem s hs) hsS hlt)
    (by simpa only [neg_neg] using ha) (by linarith)
  intro s hs
  simpa only [neg_neg] using hv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem abs_sub_le_of_abs_deriv_le_mul_sq_of_finite {u : ℝ → ℝ} {A B K a b t₀ : ℝ}
    {S : Set ℝ} (hS : S.Finite) (hA : 0 < A) (hAB : A ≤ B) (hK : 0 ≤ K)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, s ∉ S → A / 2 < u s → |deriv u s| ≤ K * u s ^ 2)
    (ht₀ : t₀ ∈ Icc a b) (hlow : A ≤ u t₀) (hup : u t₀ ≤ B) (hlen : K * (b - a) ≤ 1 / (2 * B)) :
    ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, |u s - u s'| ≤ K * (2 * B) ^ 2 * |s - s'| := by
  have hB : 0 < B := hA.trans_le hAB
  have hlenA : K * (b - a) ≤ 1 / (2 * A) :=
    hlen.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hsub1 : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hsub2 : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  have hl1 : K * (t₀ - a) ≤ K * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht₀.2]) hK
  have hl2 : K * (b - t₀) ≤ K * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht₀.1]) hK
  have hlower : ∀ s ∈ Icc a b, A / 2 < u s := by
    intro s hs
    rcases le_total s t₀ with hst | hst
    · exact half_lt_of_abs_deriv_le_mul_sq_of_le_right_of_finite hS hA hK
        (fun v hv => hdiff v (hsub1 hv)) (fun v hv => hder v (hsub1 hv)) hlow
        (hl1.trans hlenA) s ⟨hs.1, hst⟩
    · exact half_lt_of_abs_deriv_le_mul_sq_of_le_left_of_finite hS hA hK
        (fun v hv => hdiff v (hsub2 hv)) (fun v hv => hder v (hsub2 hv)) hlow
        (hl2.trans hlenA) s ⟨hst, hs.2⟩
  have hderB : ∀ s ∈ Icc a b, s ∉ S → B < u s → |deriv u s| ≤ K * u s ^ 2 :=
    fun s hs hsS hBs => hder s hs hsS (lt_of_lt_of_le (by linarith) hBs.le)
  have hupper : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
    intro s hs
    rcases le_total s t₀ with hst | hst
    · exact le_two_mul_of_abs_deriv_le_mul_sq_of_right_le_of_finite hS hB hK
        (fun v hv => hdiff v (hsub1 hv)) (fun v hv => hderB v (hsub1 hv)) hup
        (hl1.trans hlen) s ⟨hs.1, hst⟩
    · exact le_two_mul_of_abs_deriv_le_mul_sq_of_left_le_of_finite hS hB hK
        (fun v hv => hdiff v (hsub2 hv)) (fun v hv => hderB v (hsub2 hv)) hup
        (hl2.trans hlen) s ⟨hst, hs.2⟩
  have hbound : ∀ s ∈ Icc a b, s ∉ S → |deriv u s| ≤ K * (2 * B) ^ 2 := by
    intro s hs hsS
    refine (hder s hs hsS (hlower s hs)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h0 : 0 ≤ u s := (half_pos hA).le.trans (hlower s hs).le
    exact pow_le_pow_left₀ h0 (hupper s hs) 2
  have hmain : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' →
      |u s' - u s| ≤ K * (2 * B) ^ 2 * (s' - s) := by
    intro s hs s' hs' hss'
    exact abs_sub_le_mul_of_abs_deriv_le_of_finite hS hss'
      (fun v hv => hdiff v ⟨hs.1.trans hv.1, hv.2.trans hs'.2⟩)
      (fun v hv hvS => hbound v ⟨hs.1.trans hv.1.le, hv.2.le.trans hs'.2⟩ hvS)
  intro s hs s' hs'
  rcases le_total s s' with h | h
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : s - s' ≤ 0), neg_sub]
    exact hmain s hs s' hs' h
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - s')]
    exact hmain s' hs' s hs h

theorem abs_derivWithin_le_of_eventually_abs_deriv_le_sq
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} {C q T : ℝ}
    (_hT : 0 < T)
    (hconv : ∀ x ∈ Ioo (-T) 0, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite)
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hdiff : ∀ᶠ n in atTop, ∀ x ∈ Ioo (-T) 0, DifferentiableAt ℝ (f n) x)
    (hderiv : ∀ᶠ n in atTop, ∀ x ∈ Ioo (-T) 0, x ∉ E n → q < f n x →
      |deriv (f n) x| ≤ C * (f n x) ^ 2)
    (hf0 : DifferentiableOn ℝ f₀ (Ioo (-T) 0)) :
    ∀ x ∈ Ioo (-T) 0, 4 * max q 1 < f₀ x →
      |derivWithin f₀ (Iic x) x| ≤ 16 * max C 0 * (f₀ x) ^ 2 := by
  intro x hx hxq
  set a := f₀ x with ha_def
  have ha : 0 < a := by
    linarith [le_max_right q 1]
  set K := max C 0 with hK_def
  have hK : 0 ≤ K := le_max_right _ _
  have hq : q < a / 4 := by
    have hmax : q ≤ max q 1 := le_max_left _ _
    linarith
  set δ := min (min (1 / (8 * (K + 1) * a)) ((x + T) / 2)) (-x / 2) with hδ_def
  have hδ1 : δ ≤ 1 / (8 * (K + 1) * a) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (x + T) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ -x / 2 := min_le_right _ _
  have hδ : 0 < δ :=
    lt_min (lt_min (by positivity) (by linarith [hx.1])) (by linarith [hx.2])
  let J := Icc (x - δ) (x + δ)
  have hJreg : J ⊆ Ioo (-T) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1, hδ2, hx.1], by linarith [hs.2, hδ3, hx.2]⟩
  have hJmem : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hxconv : Tendsto (fun n => f n x) atTop (𝓝 a) := by
    simpa [ha_def] using hconv x hx
  have hlip : ∀ s ∈ J, ∀ s' ∈ J,
      |f₀ s - f₀ s'| ≤ (16 * K * a ^ 2) * |s - s'| := by
    intro s hs s' hs'
    have hsIoo : s ∈ Ioo (-T) 0 := hJreg hs
    have hs'Ioo : s' ∈ Ioo (-T) 0 := hJreg hs'
    have htend : Tendsto (fun n => |f n s - f n s'|) atTop
        (𝓝 |f₀ s - f₀ s'|) :=
      ((hconv s hsIoo).sub (hconv s' hs'Ioo)).abs
    have hev : ∀ᶠ n in atTop,
        |f n s - f n s'| ≤ (16 * K * a ^ 2) * |s - s'| := by
      filter_upwards [hdiff, hderiv,
        hζ.eventually (gt_mem_nhds (show (0 : ℝ) < -(x + δ) by linarith)),
        hxconv.eventually (Icc_mem_nhds (by linarith : a / 2 < a)
          (by linarith : a < 2 * a))]
        with n hdn hderv hζn hboundn
      have hS : (E n ∩ J).Finite := by
        refine (hE n).subset ?_
        intro u hu
        refine ⟨hu.1, ?_⟩
        intro huI
        have hupper : u < -(ζ n) := lt_of_le_of_lt hu.2.2 (by linarith)
        exact (not_le.mpr hupper) huI.1
      have hder' : ∀ u ∈ J, u ∉ E n ∩ J → a / 2 / 2 < f n u →
          |deriv (f n) u| ≤ K * (f n u) ^ 2 := by
        intro u huJ huS huq
        have huE : u ∉ E n := fun huE => huS ⟨huE, huJ⟩
        have hqu : q < f n u := by
          have hqeq : a / 2 / 2 = a / 4 := by ring
          linarith
        exact (hderv u (hJreg huJ) huE hqu).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
      have hlen : K * ((x + δ) - (x - δ)) ≤ 1 / (2 * (2 * a)) := by
        have hlen2 : K * (2 * δ) ≤ 1 / (4 * a) := by
          calc
            K * (2 * δ) = 2 * K * δ := by ring
            _ ≤ 2 * (K + 1) * (1 / (8 * (K + 1) * a)) := by
              apply mul_le_mul _ hδ1 (by positivity) (by positivity)
              linarith
            _ = 1 / (4 * a) := by
              field_simp
              ring
        have hlen3 : (x + δ) - (x - δ) = 2 * δ := by ring
        rw [hlen3]
        calc
          K * (2 * δ) ≤ 1 / (4 * a) := hlen2
          _ = 1 / (2 * (2 * a)) := by ring
      have hmain := abs_sub_le_of_abs_deriv_le_mul_sq_of_finite
        (u := fun u => f n u) (A := a / 2) (B := 2 * a) (K := K)
        (a := x - δ) (b := x + δ) (t₀ := x) hS (by positivity)
        (by linarith) hK (fun u hu => hdn u (hJreg hu)) hder'
        (by exact ⟨by linarith, by linarith⟩) hboundn.1 hboundn.2 hlen
      have hconst : K * (2 * (2 * a)) ^ 2 = 16 * K * a ^ 2 := by ring
      simpa only [hconst] using hmain s hs s' hs'
    exact le_of_tendsto htend hev
  have hLip : LipschitzOnWith (Real.toNNReal (16 * K * a ^ 2)) f₀ J := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hlip s hs s' hs'
  have hbound := norm_deriv_le_of_lipschitzOn hJmem hLip
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at hbound
  have hf0at : DifferentiableAt ℝ f₀ x :=
    (hf0 x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  have hderivWithin : derivWithin f₀ (Iic x) x = deriv f₀ x :=
    (hf0at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x))
  rw [hderivWithin]
  simpa [K, a] using hbound

end DifferentialGeometry.Analysis
