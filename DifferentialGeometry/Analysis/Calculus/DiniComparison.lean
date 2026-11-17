module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

def UpperRightDiniLE (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ y in 𝓝[>] x, slope f x y ≤ d + ε

theorem upperRightDiniLE_iff_eventually_lt {f : ℝ → ℝ} {x d : ℝ} :
    UpperRightDiniLE f x d ↔ ∀ r > d, ∀ᶠ y in 𝓝[>] x, slope f x y < r := by
  constructor
  · intro h r hr
    filter_upwards [h ((r - d) / 2) (by linarith)] with y hy
    linarith
  · intro h ε hε
    exact (h (d + ε) (by linarith)).mono fun _ hy => hy.le

theorem upperRightDiniLE_iff_before {f : ℝ → ℝ} {x d H : ℝ} (hx : x < H) :
    UpperRightDiniLE f x d ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝[>] x, y ≤ H → (f y - f x) / (y - x) ≤ d + ε := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with y hy _
    simpa only [slope_def_field] using hy
  · intro h ε hε
    filter_upwards [h ε hε, Ioc_mem_nhdsGT hx] with y hy hyH
    simpa only [slope_def_field] using hy hyH.2

theorem upperRightDiniLE_iff_increment {f : ℝ → ℝ} {x d H : ℝ} (hx : x < H) :
    UpperRightDiniLE f x d ↔ ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x + h ≤ H → (f (x + h) - f x) / h ≤ d + ε := by
  have hplus : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun h : ℝ => x + h) 0 from
        continuousAt_const.add continuousAt_id).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact lt_add_of_pos_right x hh.out
  have hminus : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun y : ℝ => y - x) x from
        continuousAt_id.sub continuousAt_const).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy.out
  rw [upperRightDiniLE_iff_before hx]
  constructor
  · intro h ε hε
    simpa using hplus.eventually (h ε hε)
  · intro h ε hε
    simpa using hminus.eventually (h ε hε)

theorem antitoneOn_of_upperRightDiniLE {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, UpperRightDiniLE f x 0) : AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (hc.mono (Icc_subset_Icc hx.1 hy.2)) (B := fun _ => f x) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun z _ => hasDerivWithinAt_const z _ (f x))
  · intro z hz r hr
    exact ((upperRightDiniLE_iff_eventually_lt.mp
      (hd z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩)) r hr).frequently
  · exact ⟨hxy, le_rfl⟩

private theorem endpoint_le_of_no_events {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ∀ x ∈ Ioo a b, ContinuousAt f x)
    (hd : ∀ x ∈ Ioo a b, UpperRightDiniLE f x 0)
    (hr : ContinuousWithinAt f (Ici a) a)
    (hl : ∀ r < f b, ∀ᶠ s in 𝓝[<] b, r < f s) : f b ≤ f a := by
  have hm : AntitoneOn f (Ioo a b) := by
    intro x hx y hy hxy
    apply antitoneOn_of_upperRightDiniLE
      (fun z hz => (hc z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩).continuousWithinAt)
      (fun z hz => hd z ⟨hx.1.trans_le hz.1, hz.2.trans hy.2⟩)
      ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hu : ∀ y ∈ Ioo a b, f y ≤ f a := by
    intro y hy
    apply ge_of_tendsto (hr.mono Ioi_subset_Ici_self)
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    exact hm ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le
  by_contra hn
  obtain ⟨r, har, hrb⟩ := exists_between (lt_of_not_ge hn)
  obtain ⟨s, hrs, hs⟩ := ((hl r hrb).and (Ioo_mem_nhdsLT hab)).exists
  exact (hu s hs).not_gt (har.trans hrs)

private theorem endpoint_le_of_finite_events {f : ℝ → ℝ} {E : Set ℝ} (hE : E.Finite) :
    ∀ {a b : ℝ}, a < b →
      (∀ x ∈ Ioo a b, x ∉ E → ContinuousAt f x) →
      (∀ x ∈ Ioo a b, x ∉ E → UpperRightDiniLE f x 0) →
      (∀ x ∈ Ico a b, ContinuousWithinAt f (Ici x) x) →
      (∀ x ∈ Ioc a b, ∀ r < f x, ∀ᶠ s in 𝓝[<] x, r < f s) → f b ≤ f a := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro a b hab hc hd hr hl
    exact endpoint_le_of_no_events hab (fun x hx => hc x hx (by simp))
      (fun x hx => hd x hx (by simp)) (hr a ⟨le_rfl, hab⟩)
      (hl b ⟨hab, le_rfl⟩)
  | @insert e E he hE ih =>
    intro a b hab hc hd hr hl
    by_cases heab : e ∈ Ioo a b
    · have hleft : f e ≤ f a := by
        apply ih heab.1
        · intro x hx hxE
          exact hc x ⟨hx.1, hx.2.trans heab.2⟩
            (by simp only [mem_insert_iff, not_or]; exact ⟨ne_of_lt hx.2, hxE⟩)
        · intro x hx hxE
          exact hd x ⟨hx.1, hx.2.trans heab.2⟩
            (by simp only [mem_insert_iff, not_or]; exact ⟨ne_of_lt hx.2, hxE⟩)
        · intro x hx
          exact hr x ⟨hx.1, hx.2.trans heab.2⟩
        · intro x hx
          exact hl x ⟨hx.1, hx.2.trans heab.2.le⟩
      have hright : f b ≤ f e := by
        apply ih heab.2
        · intro x hx hxE
          exact hc x ⟨heab.1.trans hx.1, hx.2⟩
            (by simp only [mem_insert_iff, not_or]; exact ⟨ne_of_gt hx.1, hxE⟩)
        · intro x hx hxE
          exact hd x ⟨heab.1.trans hx.1, hx.2⟩
            (by simp only [mem_insert_iff, not_or]; exact ⟨ne_of_gt hx.1, hxE⟩)
        · intro x hx
          exact hr x ⟨heab.1.le.trans hx.1, hx.2⟩
        · intro x hx
          exact hl x ⟨heab.1.trans hx.1, hx.2⟩
      exact hright.trans hleft
    · apply ih hab
      · intro x hx hxE
        apply hc x hx
        simp only [mem_insert_iff, not_or]
        exact ⟨fun h => heab (h ▸ hx), hxE⟩
      · intro x hx hxE
        apply hd x hx
        simp only [mem_insert_iff, not_or]
        exact ⟨fun h => heab (h ▸ hx), hxE⟩
      · exact hr
      · exact hl

theorem eventually_lt_of_le_incoming_liminf {f : ℝ → ℝ} {e : ℝ}
    (hj : (f e : EReal) ≤ liminf (fun s => (f s : EReal)) (𝓝[<] e))
    {r : ℝ} (hr : r < f e) : ∀ᶠ s in 𝓝[<] e, r < f s := by
  have hh := eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hr).trans_le hj)
  exact hh.mono fun _ hs => EReal.coe_lt_coe_iff.mp hs

theorem antitoneOn_of_finite_jumps_upperRightDiniLE {f : ℝ → ℝ} {H : ℝ} {E : Set ℝ}
    (hE : E.Finite)
    (hc : ∀ x ∈ Icc 0 H, x ∉ E → ContinuousWithinAt f (Icc 0 H) x)
    (hr : ∀ x ∈ Ico 0 H, ContinuousWithinAt f (Ici x) x)
    (hd : ∀ x ∈ Ico 0 H, x ∉ E → UpperRightDiniLE f x 0)
    (hj : ∀ e ∈ E, (f e : EReal) ≤ liminf (fun s => (f s : EReal)) (𝓝[<] e)) :
    AntitoneOn f (Icc 0 H) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  apply endpoint_le_of_finite_events hE hab
  · intro x hx hxE
    exact (hc x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩ hxE).continuousAt
      (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))
  · intro x hx hxE
    exact hd x ⟨ha.1.trans hx.1.le, hx.2.trans_le hb.2⟩ hxE
  · intro x hx
    exact hr x ⟨ha.1.trans hx.1, hx.2.trans_le hb.2⟩
  · intro x hx r hrx
    by_cases hxE : x ∈ E
    · exact eventually_lt_of_le_incoming_liminf (hj x hxE) hrx
    · have ht : Tendsto f (𝓝[<] x) (𝓝 (f x)) :=
        (hc x ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩ hxE).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem
            ⟨ha.1.trans_lt hx.1, hx.2.trans hb.2⟩))
      exact ht.eventually_const_lt hrx

theorem incoming_limit_of_antitoneOn {f : ℝ → ℝ} {H e : ℝ}
    (hm : AntitoneOn f (Icc 0 H)) (hb : BddBelow (f '' Icc 0 H))
    (he : e ∈ Ioc 0 H) :
    ∃ L : ℝ, Tendsto f (𝓝[<] e) (𝓝 L) ∧ f e ≤ L := by
  have hsub : Ioo 0 e ⊆ Icc 0 H := fun _ hx => ⟨hx.1.le, hx.2.le.trans he.2⟩
  have ht := (hm.mono hsub).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr he.1)
    (hb.mono (image_mono hsub))
  refine ⟨sInf (f '' Ioo 0 e), ht, ?_⟩
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT he.1] with s hs
  exact hm (hsub hs) ⟨he.1.le, he.2⟩ hs.2.le

theorem finite_jumps_incoming_limit {f : ℝ → ℝ} {H : ℝ} {E : Set ℝ}
    (hE : E.Finite) (hEH : E ⊆ Ioc 0 H) (hb : BddBelow (f '' Icc 0 H))
    (hc : ∀ x ∈ Icc 0 H, x ∉ E → ContinuousWithinAt f (Icc 0 H) x)
    (hr : ∀ x ∈ Ico 0 H, ContinuousWithinAt f (Ici x) x)
    (hd : ∀ x ∈ Ico 0 H, x ∉ E → UpperRightDiniLE f x 0)
    (hj : ∀ e ∈ E, (f e : EReal) ≤ liminf (fun s => (f s : EReal)) (𝓝[<] e)) :
    AntitoneOn f (Icc 0 H) ∧
      ∀ e ∈ E, ∃ L : ℝ, Tendsto f (𝓝[<] e) (𝓝 L) ∧ f e ≤ L := by
  have hm := antitoneOn_of_finite_jumps_upperRightDiniLE hE hc hr hd hj
  exact ⟨hm, fun e he => incoming_limit_of_antitoneOn hm hb (hEH he)⟩

private theorem tendsto_mul_nhdsGT {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (fun s : ℝ => r * s) (𝓝[>] t) (𝓝[>] (r * t)) := by
  exact (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin
    (fun _ hs => mul_lt_mul_of_pos_left hs hr)

private theorem tendsto_mul_nhdsLT {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (fun s : ℝ => r * s) (𝓝[<] t) (𝓝[<] (r * t)) := by
  exact (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin
    (fun _ hs => mul_lt_mul_of_pos_left hs hr)

private theorem slope_rescale (r : ℝ) (W : ℝ → ℝ) (x y : ℝ) :
    slope (fun s => r⁻¹ * W (r * s)) x y = slope W (r * x) (r * y) := by
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [show r * y - r * x = r * (y - x) by ring, mul_inv_rev]
  ring

theorem upperRightDiniLE_rescale {W : ℝ → ℝ} {r t L : ℝ} (hr : 0 < r)
    (h : UpperRightDiniLE W (r * t) L) :
    UpperRightDiniLE (fun s => r⁻¹ * W (r * s)) t L := by
  intro ε hε
  have hevent := (tendsto_mul_nhdsGT hr t).eventually (h ε hε)
  filter_upwards [hevent] with s hs
  simpa only [slope_rescale] using hs

theorem incoming_liminf_rescale {W : ℝ → ℝ} {r t : ℝ} (hr : 0 < r)
    (h : (W (r * t) : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] (r * t))) :
    (r⁻¹ * W (r * t) : EReal) ≤
      liminf (fun s => (r⁻¹ * W (r * s) : EReal)) (𝓝[<] t) := by
  have hbase := h.trans ((tendsto_mul_nhdsLT hr t).liminf_le_liminf_comp
    (u := fun s => (W s : EReal)))
  have hr0 : (0 : EReal) ≤ (r⁻¹ : ℝ) := by
    exact_mod_cast (inv_pos.mpr hr).le
  have hm := mul_le_mul_of_nonneg_left hbase hr0
  rw [← EReal.liminf_const_mul_of_nonneg_of_ne_top hr0 (EReal.coe_ne_top _)] at hm
  simpa only [Function.comp_def, EReal.coe_mul] using hm

section

variable {f g : ℝ → ℝ} {x d e c : ℝ}

private theorem slope_const_mul (c : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    slope (fun z : ℝ => c * f z) x y = c * slope f x y := by
  rw [slope_def_field, slope_def_field]
  ring

theorem upperRightDiniLE_of_forall_lt
    (h : ∀ ε > 0, ∀ᶠ y in 𝓝[>] x, slope f x y < d + ε) :
    UpperRightDiniLE f x d :=
  fun ε hε => (h ε hε).mono fun _ hy => hy.le

theorem upperRightDiniLE_const_mul (hc : 0 ≤ c)
    (h : UpperRightDiniLE f x d) :
    UpperRightDiniLE (fun y => c * f y) x (c * d) := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · rw [← hc0]
    intro ε hε
    filter_upwards with y
    rw [slope_const_mul]
    simp only [zero_mul, zero_add]
    exact hε.le
  · intro ε hε
    have hεc : 0 < ε / c := div_pos hε hcpos
    filter_upwards [h (ε / c) hεc] with y hy
    rw [slope_const_mul]
    calc c * slope f x y ≤ c * (d + ε / c) :=
          mul_le_mul_of_nonneg_left hy hcpos.le
      _ = c * d + ε := by field_simp

theorem upperRightDiniLE_add
    (hf : UpperRightDiniLE f x d) (hg : UpperRightDiniLE g x e) :
    UpperRightDiniLE (fun y => f y + g y) x (d + e) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with y hfy hgy
  rw [slope_def_field] at hfy hgy ⊢
  have hsplit : ((f y + g y) - (f x + g x)) / (y - x) =
      (f y - f x) / (y - x) + (g y - g x) / (y - x) := by
    ring
  rw [hsplit]
  linarith

end


theorem upperRightDiniLE_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    UpperRightDiniLE f x d := by
  intro ε hε
  have ht : Tendsto (slope f x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp h
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  exact ht'.eventually (Iic_mem_nhds (by linarith : d < d + ε))

theorem upperRightDiniLE_comp_add {g : ℝ → ℝ} {x c d : ℝ}
    (h : UpperRightDiniLE g (x + c) d) : UpperRightDiniLE (fun y => g (y + c)) x d := by
  intro ε hε
  have hmap : Tendsto (fun y => y + c) (𝓝[>] x) (𝓝[>] (x + c)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous fun y : ℝ => y + c := continuous_id.add continuous_const
      exact (hcont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_Ioi] at hy ⊢
      linarith
  filter_upwards [hmap.eventually (h ε hε)] with y hy
  have hs : slope (fun y => g (y + c)) x y = slope g (x + c) (y + c) := by
    simp only [slope_def_field]
    congr 1
    ring
  rw [hs]
  exact hy

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Calculus

theorem upperRightDiniLE_of_sub_le_integral {f G : ℝ → ℝ} {t : ℝ}
    (hG : ContinuousWithinAt G (Ici t) t)
    (hGnear : ∀ᶠ s in 𝓝[>] t, ContinuousAt G s)
    (h : ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ,
      f (t + h') - f t ≤ ∫ v in t..t + h', G v) :
    UpperRightDiniLE f t (G t) := by
  rw [upperRightDiniLE_iff_increment (by linarith : t < t + 1)]
  intro ε hε
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hG (ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff] at hGnear
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hGnear
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := h (ε / 2) (by linarith)
  set δ : ℝ := min (min δ₀ (min δ₁ δ₂)) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₀pos (lt_min hδ₁pos hδ₂pos)) one_pos
  have hδ₀le : δ ≤ δ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ₁le : δ ≤ δ₁ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₂le : δ ≤ δ₂ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  filter_upwards [Ioo_mem_nhdsGT hδpos] with h' hh'
  intro hle
  have hh'0 : 0 < h' := hh'.1
  have hcont : ContinuousOn G (Icc t (t + h')) := by
    intro v hv
    by_cases hvt : v = t
    · subst hvt
      exact hG.mono (fun x hx => hx.1)
    · have hvt' : t < v := lt_of_le_of_ne hv.1 (Ne.symm hvt)
      have hvδ : v - t < δ₀ := by linarith [hv.2, hh'.2, hδ₀le]
      have hvball : v ∈ Metric.ball t δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hvt')]
        exact hvδ
      exact ((hδ₀ hvball) (show v ∈ Ioi t from hvt')).continuousWithinAt
  have hbound : ∀ v ∈ Icc t (t + h'), G v ≤ G t + ε / 2 := by
    intro v hv
    by_cases hvt : v = t
    · subst hvt
      linarith
    · have hvt' : t < v := lt_of_le_of_ne hv.1 (Ne.symm hvt)
      have hvδ : v - t < δ₁ := by linarith [hv.2, hh'.2, hδ₁le]
      have hdist : dist v t < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvt'.le)]
        exact hvδ
      have hc := hδ₁ (show v ∈ Ici t from hvt'.le) hdist
      linarith [(abs_lt.mp hc).2]
  have hmono : (∫ v in t..t + h', G v) ≤ ∫ v in t..t + h', (fun _ : ℝ => G t + ε / 2) v := by
    apply intervalIntegral.integral_mono_on (a := t) (b := t + h')
      (by linarith : t ≤ t + h')
    · have hcont' : ContinuousOn G (uIcc t (t + h')) := by
        simpa only [uIcc_of_le (by linarith : t ≤ t + h')] using hcont
      exact hcont'.intervalIntegrable
    · exact intervalIntegrable_const
    · exact hbound
  have hconst : (∫ v in t..t + h', (fun _ : ℝ => G t + ε / 2) v) = h' * (G t + ε / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hle' : f (t + h') - f t ≤ h' * (G t + ε / 2) := by
    have h2 := hδ₂ h' ⟨hh'.1, lt_of_lt_of_le hh'.2 hδ₂le⟩
    linarith
  have hdiv : (f (t + h') - f t) / h' ≤ G t + ε / 2 := by
    rw [div_le_iff₀ hh'0]
    linarith
  linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Calculus

theorem upperRightDiniLE_const_iff {A x d : ℝ} :
    UpperRightDiniLE (fun _ : ℝ => A) x d ↔ 0 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    simp only [not_le] at hlt
    have hε : 0 < -d / 2 := by linarith
    obtain ⟨y, hy⟩ := (h (-d / 2) hε).exists
    rw [slope_def_field, sub_self, zero_div] at hy
    linarith
  · intro hd ε hε
    filter_upwards with y
    rw [slope_def_field, sub_self, zero_div]
    linarith

theorem exists_upperRightDiniLE_not_le_liminf :
    ∃ W : ℝ → ℝ, UpperRightDiniLE W 1 0 ∧
      ¬ ((W 1 : ℝ) : EReal) ≤ liminf (fun s => ((W s : ℝ) : EReal)) (𝓝[<] 1) := by
  refine ⟨fun t => if (1 : ℝ) ≤ t then 1 else 0, ?_, ?_⟩
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h0 : (if (1 : ℝ) ≤ y then (1 : ℝ) else 0) = 1 := ite_eq_left (le_of_lt hy)
    have h1 : (if (1 : ℝ) ≤ (1 : ℝ) then (1 : ℝ) else 0) = 1 := ite_eq_left le_rfl
    rw [slope_def_field, h0, h1, sub_self, zero_div]
    linarith
  · intro hj
    have hconst : (fun s : ℝ => (((fun t : ℝ => if (1 : ℝ) ≤ t then (1 : ℝ) else 0) s
        : ℝ) : EReal)) =ᶠ[𝓝[<] (1 : ℝ)] fun _ => (((0 : ℝ)) : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      have hs1 : ¬ ((1 : ℝ) ≤ s) := not_le.mpr hs.2
      simp [hs1]
    rw [Filter.liminf_congr hconst, liminf_const] at hj
    have h1 : (((fun t : ℝ => if (1 : ℝ) ≤ t then (1 : ℝ) else 0) 1 : ℝ) : EReal) =
        (((1 : ℝ)) : EReal) := by simp
    rw [h1, EReal.coe_le_coe_iff] at hj
    norm_num at hj

theorem exists_le_liminf_not_upperRightDiniLE :
    ∃ W : ℝ → ℝ, (((W 1 : ℝ)) : EReal) ≤
        liminf (fun s : ℝ => ((W s : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) ∧
      ¬ UpperRightDiniLE W 1 0 := by
  refine ⟨fun t : ℝ => t, ?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => ((s : ℝ) : EReal)) (𝓝[<] (1 : ℝ))
        (𝓝 (((1 : ℝ)) : EReal)) :=
      EReal.tendsto_coe.mpr ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [h.liminf_eq]
  · intro hd
    obtain ⟨y, hy, hygt⟩ := ((hd (1 / 2) (by norm_num)).and self_mem_nhdsWithin).exists
    have hyne : y ≠ 1 := ne_of_gt hygt
    have hslope : slope (fun t : ℝ => t) 1 y = 1 := by
      rw [slope_def_field]
      exact div_self (sub_ne_zero.mpr hyne)
    rw [hslope] at hy
    norm_num at hy

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Calculus

theorem upperRightDiniLE_of_incrementBound {V W : ℝ → ℝ} {t m c : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (hVW : V =ᶠ[𝓝[>] t] W) (hVt : V t = W t) (hWt : 0 ≤ W t)
    (hm : -3 / (4 * (t + c)) ≤ m)
    (hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - m * W t + ε) :
    UpperRightDiniLE V t (-2 * Real.pi + 3 * V t / (4 * (t + c))) := by
  have htc : 0 < 4 * (t + c) := by linarith
  have hmul : -m * W t ≤ 3 * V t / (4 * (t + c)) := by
    have h1 : -W t * m ≤ -W t * (-3 / (4 * (t + c))) :=
      mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hWt)
    have h2 : -W t * (-3 / (4 * (t + c))) = 3 * W t / (4 * (t + c)) := by
      field_simp
    rw [h2] at h1
    rw [hVt]
    linarith
  intro ε hε
  obtain ⟨δ, hδpos, hb⟩ := hbound (ε / 2) (by linarith)
  filter_upwards [hVW, Ioo_mem_nhdsGT (show t < t + δ by linarith)] with y hVy hy
  obtain ⟨hy1, hy2⟩ := hy
  have hsub : y - t ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hstep := hb (y - t) hsub
  have hyt2 : t + (y - t) = y := by ring
  rw [hyt2] at hstep
  have hslope : slope V t y = (W y - W t) / (y - t) := by
    rw [slope_def_field, hVy, hVt]
  rw [hslope]
  linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Calculus

theorem upperRightDiniSlopeBound_linear {H c t : ℝ} (hc : 0 < c)
    (hcpi : 2 * Real.pi ≤ c) (ht : t ∈ Icc (0 : ℝ) H) :
    ∃ m : ℝ, -3 / (4 * (t + c)) ≤ m ∧
      ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
        (c * (H - (t + h)) - c * (H - t)) / h ≤
          -2 * Real.pi - m * (c * (H - t)) + ε := by
  refine ⟨-3 / (4 * (t + c)), le_rfl, ?_⟩
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro h hh
  have hslope : (c * (H - (t + h)) - c * (H - t)) / h = -c := by
    field_simp [ne_of_gt hh.1]
    ring
  rw [hslope]
  have hden : 0 < 4 * (t + c) := by linarith [ht.1, hc]
  have hm : -3 / (4 * (t + c)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  have hprod : 0 ≤ -(-3 / (4 * (t + c))) * (c * (H - t)) :=
    mul_nonneg (neg_nonneg.mpr hm) (mul_nonneg hc.le (by linarith [ht.2]))
  linarith [hε, hcpi, hprod]

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Calculus

private theorem integral_slope_ge {g : ℝ → ℝ} {a b x : ℝ} (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hxb : x < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, x + h ≤ b →
      g x - ε ≤ h⁻¹ * ∫ y in x..(x + h), g y := by
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hg x hx)) ε hε
  refine ⟨min δ (b - x), lt_min hδpos (sub_pos.mpr hxb), ?_⟩
  intro h hh hB
  have hh0 : 0 < h := hh.1
  have hδ₁ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hz : x + h ≤ b := by linarith [lt_of_lt_of_le hh.2 (min_le_right _ _)]
  have hxle : x ≤ x + h := by linarith
  have hsub : Icc x (x + h) ⊆ Icc a b := by
    intro y hy
    exact ⟨le_trans hx.1 hy.1, le_trans hy.2 hz⟩
  have hgi : IntervalIntegrable g volume x (x + h) := by
    have hcont : ContinuousOn g (uIcc x (x + h)) := by
      rw [uIcc_of_le hxle]
      exact hg.mono hsub
    exact hcont.intervalIntegrable
  have hci : IntervalIntegrable (fun _ : ℝ => g x - ε) volume x (x + h) := intervalIntegrable_const
  have hle : ∀ y ∈ Icc x (x + h), g x - ε ≤ g y := by
    intro y hy
    have hyd : dist y x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    have hyε : dist (g y) (g x) < ε := hδ (hsub hy) hyd
    rw [Real.dist_eq, abs_lt] at hyε
    linarith [hyε.1]
  have hconst : (∫ y in x..(x + h), (fun _ : ℝ => g x - ε) y) = h * (g x - ε) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hineq : h * (g x - ε) ≤ ∫ y in x..(x + h), g y := by
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hxle hci hgi hle
  calc g x - ε = h⁻¹ * (h * (g x - ε)) := by field_simp
    _ ≤ h⁻¹ * ∫ y in x..(x + h), g y :=
      mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hh0.le)

private theorem sub_sub_sub_swap (a b c d : ℝ) : (a - b) - (c - d) = (a - c) - (b - d) := by
  ring

private theorem inv_mul_sub (t a c : ℝ) : t⁻¹ * (a - c) = a * t⁻¹ - c * t⁻¹ := by
  ring

private theorem le_integral_of_dini_right_aux {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ico a b, ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b →
      (f (x + h') - f x) / h' ≤ g x + ε) :
    f b - f a ≤ ∫ x in a..b, g x := by
  have hPc : ContinuousOn (fun v : ℝ => ∫ y in a..v, g y) (Icc a b) := by
    have hgu : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hgu
  have hlim : ∀ x ∈ Ico a b, ∀ r : ℝ, (0 : ℝ) < r → ∃ᶠ z in 𝓝[>] x,
      (z - x)⁻¹ * ((f z - ∫ y in a..z, g y) - (f x - ∫ y in a..x, g y)) < r := by
    intro x hx r hr
    have hxab : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
    have hxb : x < b := hx.2
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := h x hx (r / 4) (by linarith)
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := integral_slope_ge hg hxab hxb (by linarith : (0 : ℝ) < r / 4)
    have hδpos : 0 < min (min δ₁ δ₂) (b - x) := lt_min (lt_min hδ₁pos hδ₂pos) (sub_pos.mpr hxb)
    have hx1 : x - 1 < x := by linarith
    have hx2 : x < x + min (min δ₁ δ₂) (b - x) := by linarith
    have hev : ∀ᶠ z in 𝓝[>] x,
        (z - x)⁻¹ * ((f z - ∫ y in a..z, g y) - (f x - ∫ y in a..x, g y)) < r := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds hx1 hx2] with z hz hzx
      have hh0 : 0 < z - x := sub_pos.mpr hzx
      have hxz : x + (z - x) = z := by ring
      have hzδ : z - x < min (min δ₁ δ₂) (b - x) := by linarith [hz.2]
      have hz₁ : z - x < δ₁ := lt_of_lt_of_le hzδ (le_trans (min_le_left _ _) (min_le_left _ _))
      have hz₂ : z - x < δ₂ := lt_of_lt_of_le hzδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hzb : z ≤ b := by linarith [lt_of_lt_of_le hzδ (min_le_right _ _)]
      have hfbound : (f z - f x) / (z - x) ≤ g x + r / 4 :=
        (by have h := hδ₁ (z - x) ⟨hh0, hz₁⟩ (by linarith); rwa [hxz] at h)
      have hgbound : g x - r / 4 ≤ (z - x)⁻¹ * ∫ y in x..z, g y :=
        (by have h := hδ₂ (z - x) ⟨hh0, hz₂⟩ (by linarith); rwa [hxz] at h)
      have hzab : z ∈ Icc a b := ⟨le_trans hx.1 hzx.le, hzb⟩
      have hiz : IntervalIntegrable g volume a z := by
        have hcont : ContinuousOn g (uIcc a z) := by
          rw [uIcc_of_le (le_trans hx.1 hzx.le)]
          exact hg.mono (fun y hy => ⟨hy.1, le_trans hy.2 hzb⟩)
        exact hcont.intervalIntegrable
      have hix : IntervalIntegrable g volume a x := by
        have hcont : ContinuousOn g (uIcc a x) := by
          rw [uIcc_of_le hx.1]
          exact hg.mono (Icc_subset_Icc_right hx.2.le)
        exact hcont.intervalIntegrable
      have hPsub : (∫ y in a..z, g y) - (∫ y in a..x, g y) = ∫ y in x..z, g y :=
        intervalIntegral.integral_interval_sub_left hiz hix
      rw [sub_sub_sub_swap (f z) (∫ y in a..z, (g y)) (f x) (∫ y in a..x, (g y))]
      rw [inv_mul_sub (z - x) (f z - f x) ((∫ y in a..z, (g y)) - ∫ y in a..x, (g y)), hPsub]
      have hA : (f z - f x) * (z - x)⁻¹ ≤ g x + r / 4 := by
        rw [div_eq_mul_inv] at hfbound
        exact hfbound
      have hB : g x - r / 4 ≤ (∫ y in x..z, g y) * (z - x)⁻¹ := by
        rw [mul_comm]
        exact hgbound
      linarith
    exact hev.frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun v : ℝ => f v - ∫ y in a..v, g y) (f' := fun _ => (0 : ℝ))
    (δ := f a) (K := 0) (ε := 0) (hf.sub hPc) (fun x hx r hr => hlim x hx r hr)
    (by simp [intervalIntegral.integral_same])
    (fun x _ => by norm_num)
  have hb := hgron b ⟨hab, le_rfl⟩
  rw [gronwallBound_K0] at hb
  simp only [zero_mul, add_zero] at hb
  linarith

private theorem le_of_dini_interior {C : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hC : ContinuousOn C (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b →
      (C (x + h') - C x) / h' ≤ ε) :
    C b ≤ C a := by
  rcases eq_or_lt_of_le hab with hEq | hLt
  · rw [← hEq]
  have hkey : ∀ c ∈ Ioo a b, C b ≤ C c := by
    intro c hc
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1.le le_rfl
    have h1 := le_integral_of_dini_right_aux (f := C) (g := fun _ : ℝ => (0 : ℝ)) hc.2.le
      (hC.mono hsub) continuousOn_const ?_
    · simp only [intervalIntegral.integral_zero, sub_nonpos] at h1
      exact h1
    · intro y hy ε hε
      obtain ⟨δ, hδpos, hδ⟩ := h y ⟨lt_of_lt_of_le hc.1 hy.1, hy.2⟩ ε hε
      exact ⟨δ, hδpos, fun h' hh' hb' => by simpa using hδ h' hh' hb'⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hC a ⟨le_rfl, hLt.le⟩)) ε hε
  have hpos : (0 : ℝ) < min (δ / 2) ((b - a) / 2) :=
    lt_min (by linarith) (by linarith)
  have hle : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
  have hle' : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
  have hmem : a + min (δ / 2) ((b - a) / 2) ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hltb : a + min (δ / 2) ((b - a) / 2) < b := by linarith
  have hgta : a < a + min (δ / 2) ((b - a) / 2) := by linarith
  have hnear : C (a + min (δ / 2) ((b - a) / 2)) < C a + ε := by
    have hd : dist (a + min (δ / 2) ((b - a) / 2)) a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have h1 := hδ hmem hd
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2]
  have h2 := hkey (a + min (δ / 2) ((b - a) / 2)) ⟨hgta, hltb⟩
  linarith

private theorem le_of_dini_off_finset : ∀ (n : ℕ) (a b : ℝ) (C : ℝ → ℝ) (E : Finset ℝ),
    a ≤ b → ContinuousOn C (Icc a b) → E.card ≤ n →
    (∀ x ∈ Ioo a b, x ∉ E → ∀ ε : ℝ, ε > 0 → ∃ δ > 0,
      ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b → (C (x + h') - C x) / h' ≤ ε) → C b ≤ C a := by
  intro n
  induction n with
  | zero =>
    intro a b C E hab hC hcard h
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hE
    exact le_of_dini_interior hab hC fun x hx => h x hx (by simp)
  | succ n ih =>
    intro a b C E hab hC hcard h
    by_cases hemp : E.filter (fun x => a < x ∧ x < b) = ∅
    · refine le_of_dini_interior hab hC fun x hx => h x hx fun hxE => ?_
      have hm : x ∈ E.filter (fun y => a < y ∧ y < b) := Finset.mem_filter.mpr ⟨hxE, hx⟩
      rw [hemp] at hm
      exact Finset.notMem_empty x hm
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rw [Finset.mem_filter] at he
      obtain ⟨heE, hae, heb⟩ := he
      have hcard₁ : (E.filter (fun x => a < x ∧ x < e)).card ≤ n := by
        have hsub : E.filter (fun x => a < x ∧ x < e) ⊆ E.erase e := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨ne_of_lt hy.2.2, hy.1⟩
        have h1 : (E.filter (fun x => a < x ∧ x < e)).card ≤ (E.erase e).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem heE] at h1
        omega
      have hcard₂ : (E.filter (fun x => e < x ∧ x < b)).card ≤ n := by
        have hsub : E.filter (fun x => e < x ∧ x < b) ⊆ E.erase e := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨ne_of_gt hy.2.1, hy.1⟩
        have h1 : (E.filter (fun x => e < x ∧ x < b)).card ≤ (E.erase e).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem heE] at h1
        omega
      have h1 : C e ≤ C a := ih a e C (E.filter (fun x => a < x ∧ x < e)) hae.le
        (hC.mono (Icc_subset_Icc le_rfl heb.le)) hcard₁
        (fun x hx hxE ε hε => by
          obtain ⟨δ, hδpos, hδ⟩ := h x ⟨hx.1, lt_trans hx.2 heb⟩
            (fun hxE' => hxE (Finset.mem_filter.mpr ⟨hxE', hx⟩)) ε hε
          exact ⟨δ, hδpos, fun h' hh' hxe => hδ h' hh' (le_trans hxe heb.le)⟩)
      have h2 : C b ≤ C e := ih e b C (E.filter (fun x => e < x ∧ x < b)) heb.le
        (hC.mono (Icc_subset_Icc hae.le le_rfl)) hcard₂
        (fun x hx hxE => h x ⟨lt_trans hae hx.1, hx.2⟩
          (fun hxE' => hxE (Finset.mem_filter.mpr ⟨hxE', hx⟩)))
      linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

theorem sub_le_integral_of_upper_slope_bound_off_finset {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (E : Finset ℝ)
    (h : ∀ x ∈ Ioo a b, x ∉ E → ∀ ε : ℝ, ε > 0 → ∃ δ > 0,
      ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b → (f (x + h') - f x) / h' ≤ g x + ε) :
    f b - f a ≤ ∫ x in a..b, g x := by
  have hPc : ContinuousOn (fun v : ℝ => ∫ y in a..v, g y) (Icc a b) := by
    have hgu : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hgu
  let C : ℝ → ℝ := fun v => f v - ∫ y in a..v, g y
  have hC : ContinuousOn C (Icc a b) := hf.sub hPc
  have hCdini : ∀ x ∈ Ioo a b, x ∉ E → ∀ ε : ℝ, ε > 0 → ∃ δ > 0,
      ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b → (C (x + h') - C x) / h' ≤ ε := by
    intro x hx hxE ε hε
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := h x hx hxE (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := integral_slope_ge hg ⟨hx.1.le, hx.2.le⟩ hx.2
      (by linarith : (0 : ℝ) < ε / 2)
    refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, ?_⟩
    intro h' hh' hb
    have hh'0 : 0 < h' := hh'.1
    have hlt₁ : h' < δ₁ := lt_of_lt_of_le hh'.2 (min_le_left _ _)
    have hlt₂ : h' < δ₂ := lt_of_lt_of_le hh'.2 (min_le_right _ _)
    have hfs := hδ₁ h' ⟨hh'.1, hlt₁⟩ hb
    have hgs := hδ₂ h' ⟨hh'.1, hlt₂⟩ hb
    have hxle : x ≤ x + h' := by linarith
    have hiz : IntervalIntegrable g volume a (x + h') := by
      have hcont : ContinuousOn g (uIcc a (x + h')) := by
        rw [uIcc_of_le (hx.1.le.trans hxle)]
        exact hg.mono (fun y hy => ⟨hy.1, hy.2.trans hb⟩)
      exact hcont.intervalIntegrable
    have hix : IntervalIntegrable g volume a x := by
      have hcont : ContinuousOn g (uIcc a x) := by
        rw [uIcc_of_le hx.1.le]
        exact hg.mono (Icc_subset_Icc_right hx.2.le)
      exact hcont.intervalIntegrable
    have hPsub : (∫ y in a..x + h', g y) - (∫ y in a..x, g y) = ∫ y in x..x + h', g y :=
      intervalIntegral.integral_interval_sub_left hiz hix
    have hCdiff : (C (x + h') - C x) / h' =
        (f (x + h') - f x) / h' - h'⁻¹ * ∫ y in x..x + h', g y := by
      dsimp only [C]
      rw [sub_sub_sub_swap, hPsub]
      field_simp [ne_of_gt hh'0]
    rw [hCdiff]
    linarith
  have hmain := le_of_dini_off_finset E.card a b C E hab hC le_rfl hCdini
  dsimp only [C] at hmain
  rw [intervalIntegral.integral_same, sub_zero] at hmain
  linarith

end DifferentialGeometry.Analysis
