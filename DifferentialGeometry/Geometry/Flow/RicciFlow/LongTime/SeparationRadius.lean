module

public import DifferentialGeometry.Analysis.Real.Inequalities
public import DifferentialGeometry.Analysis.Real.Reciprocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedCapWindowAbsence
public import DifferentialGeometry.Analysis.Estimates.ProfileBounds
public import DifferentialGeometry.Analysis.Estimates.WindowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem late_of_Ldomain {c Tno Tn σ R L t : ℝ} (hc : 0 < c) (hTn : Tn = Tno / c)
    (h2 : 2 * c < Tno) (hR : 1 ≤ R) (hL : Tn - 1 ^ 2 / 2 ≤ σ - L ^ 2 / R)
    (ht : c * (σ - L / R) ≤ t) : Tno / 2 < t := by
  have h := DifferentialGeometry.Analysis.three_quarters_mul_lt_mul_of_window
    (B := L ^ 2) (v := σ - L ^ 2 / R) hc hTn h2 hL le_rfl
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hq : L / R - L ^ 2 / R ≤ 1 / 4 := by
    have hLL : L - L ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (L - 1 / 2)]
    have h1 : L / R - L ^ 2 / R = (L - L ^ 2) / R := by ring
    rw [h1]
    calc (L - L ^ 2) / R ≤ (1 / 4) / R := div_le_div_of_nonneg_right hLL hR0.le
      _ ≤ 1 / 4 := div_le_self (by norm_num) hR
  nlinarith [mul_le_mul_of_nonneg_left hq hc.le, h, ht]

theorem neck_scale_half_le_static {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) :
    (R.neck b.1.1).scale / 2 ≤ (R.static b).neck.scale := by
  have hnpos := R.nominal_pos ⟨b.1.1⟩
  have hcmp := R.recenter_scale_comparison b
  have hsc := R.scale_eq b.1.1
  have hdα := R.delta_le b.1.1
  have hΛ : (4 : ℝ) ≤ p.recenterConstant := p.recenterConstant_ge_four
  have hNpos : 0 < (R.neck b.1.1).scale := by
    rw [hsc]
    positivity
  have hΛδα : p.recenterConstant * R.delta b.1.1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdα (by linarith)).trans hΛδ
  have hhalf : 1 / 2 ≤ (R.static b).neck.scale / (R.neck b.1.1).scale := by
    have := (abs_le.mp (hcmp.trans hΛδα)).1
    linarith
  rw [le_div_iff₀ hNpos] at hhalf
  linarith

theorem sepRhoPlus'_of_recent {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {ρT η N : ℝ} (hρT : 0 < ρT)
    (hrec : ∀ h, R.nominalRadius h ≤ η * ρT) (hηN : 2 * η ^ 2 * N ≤ 1) :
    N * (ρT ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hS := neck_scale_half_le_static R b hΛδ
  have hsc := R.scale_eq b.1.1
  have hrpos : 0 < R.nominalRadius ⟨b.1.1⟩ := R.nominal_pos _
  have hrle : R.nominalRadius ⟨b.1.1⟩ ≤ η * ρT := hrec _
  set r := R.nominalRadius ⟨b.1.1⟩ with hr
  rw [hsc] at hS
  have hr2 : r ^ 2 ≤ (η * ρT) ^ 2 := pow_le_pow_left₀ hrpos.le hrle 2
  have h1 : N * (2 * r ^ 2) ≤ ρT ^ 2 := by
    rcases le_or_gt 0 N with hN | hN
    · calc N * (2 * r ^ 2) ≤ N * (2 * (η * ρT) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hN
        _ = (2 * η ^ 2 * N) * ρT ^ 2 := by ring
        _ ≤ 1 * ρT ^ 2 := mul_le_mul_of_nonneg_right hηN (sq_nonneg _)
        _ = ρT ^ 2 := one_mul _
    · have : N * (2 * r ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hN.le (by positivity)
      linarith [sq_nonneg ρT]
  have h2 := DifferentialGeometry.Analysis.Real.mul_inv_sq_le_inv (by positivity : (0 : ℝ) < 2 * r ^ 2) hρT h1
  have h3 : (2 * r ^ 2)⁻¹ = (r ^ 2)⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [h3] at h2
  exact h2.trans hS

theorem sepRhoPlus'_of_construction {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {c T N : ℝ} (hc : 0 < c) (hT : 0 < T) (hlate : T < 2 * H.time i.succ) (hN : N ≤ c * T)
    (hPC : ∀ t' t : ℝ, 0 < t' → t' ≤ t → t ≤ 2 * t' →
      2 * (c * t) * p.delta t' ^ 4 * p.neckRadius t' ^ 2 ≤ p.neckRadius t ^ 2) :
    N * (p.neckRadius T ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hS := static_scale_gt_birth R b hΛδ
  have hti : 0 < H.time i.succ := by linarith
  exact DifferentialGeometry.Analysis.mul_inv_sq_le_of_profile_bound
    (ρ := p.neckRadius) (δ := p.delta) (c := c) (T := T) (N := N)
    (S := (R.static b).neck.scale) (ti := H.time i.succ)
    (p.neckRadius_pos T hT.le) (p.neckRadius_pos _ hti.le) (p.delta_pos _ hti.le)
    hanti hc hT hti hlate.le hN hPC hS.le

theorem c127c_of_accuracy {p : Surgery.Topology.CutoffParameters} (hanti : AntitoneOn p.neckRadius (Ici 0))
    {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ℝ, 0 ≤ u →
      p.delta u ^ 2 * p.neckRadius u < p.neckRadius (2 * u) / (c * u + 1)) :
    ∀ t' t : ℝ, 0 < t' → t' ≤ t → t ≤ 2 * t' →
      2 * (c * t) * p.delta t' ^ 4 * p.neckRadius t' ^ 2 ≤ p.neckRadius t ^ 2 := by
  exact DifferentialGeometry.Analysis.profile_sq_le_of_delta_sq_mul_lt
    p.neckRadius_pos p.delta_pos hanti hc hacc

theorem hacc_rescale {q : Surgery.Topology.CutoffParameters} {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1)) :
    ∀ u : ℝ, 0 ≤ u → (q.rescale c hc).delta u ^ 2 * (q.rescale c hc).neckRadius u <
      (q.rescale c hc).neckRadius (2 * u) / (c * u + 1) := by
  intro u hu
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h := hacc (c * u) (mul_nonneg hc.le hu)
  change q.delta (c * u) ^ 2 * (q.neckRadius (c * u) / Real.sqrt c) <
    q.neckRadius (c * (2 * u)) / Real.sqrt c / (c * u + 1)
  rw [show c * (2 * u) = 2 * (c * u) by ring]
  have h' := div_lt_div_of_pos_right h hs
  calc q.delta (c * u) ^ 2 * (q.neckRadius (c * u) / Real.sqrt c) =
        q.delta (c * u) ^ 2 * q.neckRadius (c * u) / Real.sqrt c := by ring
    _ < q.neckRadius (2 * (c * u)) / (c * u + 1) / Real.sqrt c := h'
    _ = q.neckRadius (2 * (c * u)) / Real.sqrt c / (c * u + 1) := by ring

theorem anti_rescale {q : Surgery.Topology.CutoffParameters} {c : ℝ} (hc : 0 < c)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) :
    AntitoneOn (q.rescale c hc).neckRadius (Ici 0) := by
  intro a ha b hb hab
  change q.neckRadius (c * b) / Real.sqrt c ≤ q.neckRadius (c * a) / Real.sqrt c
  exact div_le_div_of_nonneg_right
    (hanti (mem_Ici.mpr (mul_nonneg hc.le ha)) (mem_Ici.mpr (mul_nonneg hc.le hb))
      (mul_le_mul_of_nonneg_left hab hc.le)) (Real.sqrt_nonneg c)

theorem hacc_anti_of_link {p q : Surgery.Topology.CutoffParameters}
    (hlink : ∀ t : ℝ, 0 ≤ t → p.delta t = q.delta t ∧ p.neckRadius t = q.neckRadius t)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hacc : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1)) :
    AntitoneOn p.neckRadius (Ici 0) ∧ ∀ u : ℝ, 0 ≤ u →
      p.delta u ^ 2 * p.neckRadius u < p.neckRadius (2 * u) / (u + 1) := by
  refine ⟨fun a ha b hb hab => ?_, fun u hu => ?_⟩
  · rw [(hlink a ha).2, (hlink b hb).2]
    exact hanti ha hb hab
  · rw [(hlink u hu).1, (hlink u hu).2, (hlink (2 * u) (by linarith)).2]
    exact hacc u hu

theorem sepRhoPlus_old_of_new {q : Surgery.Topology.CutoffParameters}
    (hanti : AntitoneOn q.neckRadius (Ici 0)) {t T N S : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hN : 0 ≤ N) (h : N * max N (q.neckRadius T ^ 2)⁻¹ ≤ S) :
    N * max N (q.neckRadius t ^ 2)⁻¹ ≤ S :=
  (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (inv_sq_neckRadius_le hanti ht htT)) hN).trans h

theorem youngCap_age_lt {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) {θ₀ t : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hage : t - H.time i.succ ≤ θ₀ * ((R.static b).neck.scale)⁻¹) :
    t - H.time i.succ ≤ θ₀ * (2 * p.neckRadius 0 ^ 2) := by
  have hS := static_scale_gt_birth R b hΛδ
  have ht0 : 0 ≤ H.time i.succ := H.time_nonneg i.succ
  have hρi := p.neckRadius_pos _ ht0
  have hρ0 := p.neckRadius_pos 0 le_rfl
  have hδi := p.delta_pos _ ht0
  have hδ1 := p.delta_lt_one _ ht0
  have hi0 : p.neckRadius (H.time i.succ) ≤ p.neckRadius 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht0) ht0
  have hA : p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ) ≤ p.neckRadius 0 := by
    have hδ2 : p.delta (H.time i.succ) ^ 2 ≤ 1 := by nlinarith
    calc p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ) ≤
          1 * p.neckRadius (H.time i.succ) := mul_le_mul_of_nonneg_right hδ2 hρi.le
      _ ≤ p.neckRadius 0 := by linarith
  have hX : 2 * (p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2 ≤
      2 * p.neckRadius 0 ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hA 2
    linarith
  have hXpos : 0 < 2 * (p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2 := by
    positivity
  have hS' : (2 * p.neckRadius 0 ^ 2)⁻¹ < (R.static b).neck.scale :=
    (inv_anti₀ hXpos hX).trans_lt hS
  have hSpos : 0 < (R.static b).neck.scale := lt_trans (by positivity) hS'
  have hinv : ((R.static b).neck.scale)⁻¹ ≤ 2 * p.neckRadius 0 ^ 2 := by
    have := inv_anti₀ (by positivity) hS'.le
    rwa [inv_inv] at this
  exact hage.trans (mul_le_mul_of_nonneg_left hinv hθ₀)

theorem neck_scale_lower_bound_of_accuracy {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
    {T₀ σ N c : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 0 < N) (hc : 0 < c)
    (hρc : p.neckRadius σ ^ 2 ≤ c / N) (hlate : σ ≤ 2 * T₀) (hNσ : N ≤ σ)
    (hacc : ∀ u : ℝ, 0 ≤ u →
      p.delta u ^ 2 * p.neckRadius u < p.neckRadius (2 * u) / (u + 1))
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) :
    ∀ i hi b, N * max (N / c) (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale := by
  intro i hi b
  have hρ := p.neckRadius_pos σ hσ0
  have habs : N / c ≤ (p.neckRadius σ ^ 2)⁻¹ := by
    rw [div_le_iff₀ hc, inv_mul_eq_div, le_div_iff₀ (pow_pos hρ 2)]
    have := (le_div_iff₀ hN).mp hρc
    linarith
  rw [max_eq_right habs]
  have hl : σ ≤ 2 * H.time i.succ := hlate.trans (by linarith)
  set ti := H.time i.succ with hti
  have hti0 : 0 ≤ ti := H.toHistory.time_nonneg i.succ
  have hd : 0 < ti + 1 := by positivity
  have hρ2 : p.neckRadius (2 * ti) ≤ p.neckRadius σ :=
    hanti (mem_Ici.mpr hσ0) (mem_Ici.mpr (by linarith)) hl
  have hrec : ∀ h, (records i hi).nominalRadius h ≤ (ti + 1)⁻¹ * p.neckRadius σ := by
    intro h
    have h3 : p.neckRadius (2 * ti) / (ti + 1) ≤ p.neckRadius σ / (ti + 1) :=
      div_le_div_of_nonneg_right hρ2 hd.le
    rw [inv_mul_eq_div]
    exact (((records i hi).nominal_small h).trans ((hacc ti hti0).trans_le h3)).le
  have hsq : (σ / 2 + 1) ^ 2 ≤ (ti + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hd2 : 2 * N ≤ (ti + 1) ^ 2 := by
    have := DifferentialGeometry.Analysis.Real.two_mul_le_sq_half_add_one σ
    linarith
  have hηN : 2 * ((ti + 1)⁻¹) ^ 2 * N ≤ 1 := by
    have hd2pos : 0 < (ti + 1) ^ 2 := by positivity
    calc 2 * ((ti + 1)⁻¹) ^ 2 * N = (2 * N) * ((ti + 1) ^ 2)⁻¹ := by
          rw [inv_pow]
          ring
      _ ≤ (ti + 1) ^ 2 * ((ti + 1) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hd2 (inv_nonneg.mpr hd2pos.le)
      _ = 1 := mul_inv_cancel₀ hd2pos.ne'
  exact sepRhoPlus'_of_recent (records i hi) b (hΛδ i hi) hρ hrec hηN

theorem j6_of_accuracy {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {p : ℕ → Surgery.Topology.CutoffParameters}
    {q : Surgery.Topology.CutoffParameters} {T₀ c σ L R Tno Tn : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n))
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n) (h2 : ∀ n, 2 * c n < Tno n)
    (hNT : ∀ n : ℕ, (n : ℝ) + 1 ≤ Tno n) (hR1 : ∀ n, 1 ≤ R n)
    (hL : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hlink : ∀ n (t : ℝ), 0 ≤ t → (p n).delta t = q.delta t ∧ (p n).neckRadius t = q.neckRadius t)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hacc : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1))
    (hΛδ : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2)
    (hρc : ∀ n : ℕ, q.neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1)) :
    ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n)
        (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  rw [← max_assoc, max_self]
  obtain ⟨hantip, haccp⟩ := hacc_anti_of_link (hlink n) hanti hacc
  have hTno0 : 0 ≤ Tno n := by linarith [hc n, h2 n]
  have hlate : Tno n ≤ 2 * max (T₀ n) (c n * (σ n - L n / R n)) := by
    have := late_of_Ldomain (hc n) (hTn n) (h2 n) (hR1 n) (hL n)
      (le_max_right (T₀ n) (c n * (σ n - L n / R n)))
    linarith
  have hρeq : (p n).neckRadius (Tno n) = q.neckRadius (Tno n) := (hlink n (Tno n) hTno0).2
  have hρc' : (p n).neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1) := hρeq ▸ hρc n
  have h := neck_scale_lower_bound_of_accuracy (recordsK n) hantip hTno0 (Nat.cast_add_one_pos n) (hc n)
    hρc' hlate (hNT n) haccp (hΛδ n) i hi b
  rwa [hρeq] at h

theorem nominal_le_ceiling_of_recent {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) {η Tr T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T)
    (hTr : Tr ≤ T) (hlate : T ≤ 2 * H.time i.succ)
    (hrec : ∀ t : ℝ, Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, R.nominalRadius h ≤ η * p.neckRadius t) :
    ∀ h, R.nominalRadius h ≤ η * p.neckRadius T :=
  fun h => DifferentialGeometry.Analysis.le_mul_of_recent_window hanti hη hT hTr hlate
    (fun t ht hmem => hrec t ht hmem h)

theorem sepRhoPlus'_of_recentSupply {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {η Tr T N : ℝ} (hη : 0 ≤ η) (hηN : 2 * η ^ 2 * N ≤ 1) (hT : 0 ≤ T) (hTr : Tr ≤ T)
    (hlate : T ≤ 2 * H.time i.succ)
    (hrec : ∀ t : ℝ, Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, R.nominalRadius h ≤ η * p.neckRadius t) :
    N * (p.neckRadius T ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  exact sepRhoPlus'_of_recent R b hΛδ (p.neckRadius_pos T hT)
    (fun h => DifferentialGeometry.Analysis.le_mul_of_recent_window hanti hη hT hTr hlate
      (fun t ht hmem => hrec t ht hmem h)) hηN

theorem hscaleK_of_recent {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {T₀ : ℕ → ℝ}
    {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    {Tn Tr η : ℕ → ℝ} (hTn0 : ∀ n, 0 ≤ Tn n) (hT₀ : ∀ n, Tn n ≤ 2 * T₀ n)
    (hanti : ∀ n, AntitoneOn (p n).neckRadius (Ici 0))
    (hΛδ : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (habs : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).neckRadius (Tn n) ^ 2)⁻¹)
    (hη : ∀ n, 0 ≤ η n) (hηN : ∀ n : ℕ, 2 * η n ^ 2 * ((n : ℝ) + 1) ≤ 1)
    (hTr : ∀ n, Tr n ≤ Tn n)
    (hrec : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) (t : ℝ),
      Tr n ≤ t → (K n).time i.succ ∈ Icc (t / 2) t →
      ∀ h, (recordsK n i hi).nominalRadius h ≤ η n * (p n).neckRadius t) :
    ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) ((p n).neckRadius (Tn n) ^ 2)⁻¹ ≤
      ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  rw [max_eq_right (habs n)]
  exact sepRhoPlus'_of_recentSupply (recordsK n i hi) b (hanti n) (hΛδ n i hi) (hη n)
    (hηN n) (hTn0 n) (hTr n) ((hT₀ n).trans (by linarith)) (hrec n i hi)

theorem sepRhoPlusK_branch_of_recent {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    {c Tno Tn R Tr η : ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hR : ∀ n, 0 < R n)
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n) (h2 : ∀ n, 2 * c n < Tno n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, Tn n - 1 ^ 2 / 2 ≤ t n - T / R n)
    (hanti : ∀ n, AntitoneOn (p n).neckRadius (Ici 0))
    (hΛδ : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (hρ0 : ∀ᶠ n in atTop, 8 * θ₀ * (p n).neckRadius 0 ^ 2 ≤ Tn n)
    (habs : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).neckRadius (Tn n) ^ 2)⁻¹)
    (hη : ∀ n, 0 ≤ η n) (hηN : ∀ n : ℕ, 2 * η n ^ 2 * ((n : ℝ) + 1) ≤ 1)
    (hTr : ∀ n, Tr n ≤ Tn n)
    (hrec : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) (s : ℝ),
      Tr n ≤ s → (K n).time i.succ ∈ Icc (s / 2) s →
      ∀ h, (recordsK n i hi).nominalRadius h ≤ η n * (p n).neckRadius s) :
    ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        (t n - B / R n ≤ (K n).time i.succ ∨
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ((n : ℝ) + 1) * max ((n : ℝ) + 1) ((p n).neckRadius (Tn n) ^ 2)⁻¹ ≤
          ((recordsK n i hi).static b).neck.scale := by
  intro B hB
  filter_upwards [hwin B hB, hρ0] with n hw hρn
  intro i hi b hij hbr
  have hcn := hc n
  have hTn2 : 2 < Tn n := by
    rw [hTn n, lt_div_iff₀ hcn]
    linarith [h2 n]
  have hBR : 0 ≤ B / R n := div_nonneg hB.le (hR n).le
  have hlate : Tn n ≤ 2 * (K n).time i.succ := by
    rcases hbr with hwb | hyc
    · linarith
    · have hage := youngCap_age_lt (recordsK n i hi) b (hanti n) (hΛδ n i hi) hθ₀ hyc
      nlinarith
  rw [max_eq_right (habs n)]
  exact sepRhoPlus'_of_recentSupply (recordsK n i hi) b (hanti n) (hΛδ n i hi) (hη n)
    (hηN n) (by linarith) (hTr n) hlate (hrec n i hi)

theorem retained_boundary_scale_ge_of_recent_window {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
    {T₀ σ N c Tr η : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 0 < N) (hc : 0 < c)
    (hρc : p.neckRadius σ ^ 2 ≤ c / N) (hlate : σ ≤ 2 * T₀)
    (hη : 0 ≤ η) (hηN : 2 * η ^ 2 * N ≤ 1) (hTr : Tr ≤ σ)
    (hrec : ∀ i hi (t : ℝ), Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, (records i hi).nominalRadius h ≤ η * p.neckRadius t)
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) :
    ∀ i hi b, N * max (N / c) (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale := by
  intro i hi b
  have hρ := p.neckRadius_pos σ hσ0
  have habs : N / c ≤ (p.neckRadius σ ^ 2)⁻¹ := by
    rw [div_le_iff₀ hc, inv_mul_eq_div, le_div_iff₀ (pow_pos hρ 2)]
    have := (le_div_iff₀ hN).mp hρc
    linarith
  rw [max_eq_right habs]
  have hl : σ ≤ 2 * H.time i.succ := hlate.trans (by linarith)
  exact sepRhoPlus'_of_recentSupply (records i hi) b hanti (hΛδ i hi) hη hηN hσ0 hTr hl
    (hrec i hi)

theorem recent_rescale {K : Surgery.Topology.RetainedCoreHistory.{u}} {c : ℝ} (hc : 0 < c)
    {q : Surgery.Topology.CutoffParameters} {T₀ Tr η : ℝ}
    (recs : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      Surgery.Topology.GeometricCutoffRecord K.toHistory i q)
    (hrec : ∀ i hi (t : ℝ), Tr ≤ t → K.time i.succ ∈ Icc (t / 2) t →
      ∀ h, (recs i hi).nominalRadius h ≤ η * q.neckRadius t)
    (i : Fin (K.rescale c hc).eventCount)
    (hi : max 1 (T₀ / c) ≤ (K.rescale c hc).time i.succ)
    (t : ℝ) (ht : Tr / c ≤ t) (hm : (K.rescale c hc).time i.succ ∈ Icc (t / 2) t) :
    ∀ h, (K.recordsKRescale hc recs i hi).nominalRadius h ≤
      η * (q.rescale c hc).neckRadius t := by
  intro h
  have hi0 : T₀ ≤ K.time i.succ := DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc
    (t := K.time i.succ) hi
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have htm : (K.rescale c hc).time i.succ = K.time i.succ / c := rfl
  rw [htm] at hm
  obtain ⟨hm1, hm2⟩ := hm
  rw [div_le_iff₀ hc] at hm2
  rw [le_div_iff₀ hc] at hm1
  have hTr : Tr ≤ c * t := by
    rw [div_le_iff₀ hc] at ht
    linarith
  have hm1' : c * t / 2 ≤ K.time i.succ := by
    calc c * t / 2 = t / 2 * c := by ring
      _ ≤ _ := hm1
  have hm2' : K.time i.succ ≤ c * t := by
    calc K.time i.succ ≤ t * c := hm2
      _ = c * t := by ring
  have hb := hrec i hi0 (c * t) hTr ⟨hm1', hm2'⟩ h
  change (recs i hi0).nominalRadius h / Real.sqrt c ≤ η * (q.neckRadius (c * t) / Real.sqrt c)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hs.le

end DifferentialGeometry.RicciFlow.LongTime
