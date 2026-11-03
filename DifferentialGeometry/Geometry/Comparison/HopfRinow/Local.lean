module

public import DifferentialGeometry.Topology.MetricSpace.CompactMinimizingCurve
public import DifferentialGeometry.Topology.MetricSpace.PathVariation
public import DifferentialGeometry.Analysis.Calculus.Variation.Comparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace Metric

variable {X : Type*} [MetricSpace X]

private theorem exists_short_curve_of_approx_segment
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    {p q : X} {R : ℝ} (hR : dist p q < R) :
    ∀ ε : ℝ, 0 < ε → ∃ c : unitInterval → X,
      Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      (∀ t, c t ∈ closedBall p R) ∧
      eVariationOn c univ < ENNReal.ofReal (dist p q + ε) := by
  intro ε hε
  let δ : ℝ := min (ε / 2) ((R - dist p q) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hR))
  obtain ⟨γ, hγcont, hγ0, hγ1, hγdist⟩ := hX p q δ hδ
  let c : unitInterval → X := fun t => γ t
  have hc : Continuous c := hγcont.comp continuous_subtype_val
  let P : Path p q :=
    { toFun := c
      continuous_toFun := hc
      source' := hγ0
      target' := hγ1 }
  have hPext (t : Icc (0 : ℝ) 1) : P.extend t = γ t := by
    rw [Path.extend_apply P t.property]
    rfl
  have hvarIcc : eVariationOn P.extend (Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (dist p q + δ) := by
    let C : ℝ := dist p q + δ
    have hC : 0 ≤ C := by positivity
    have hvmono : Monotone fun t : ℝ => t * C := by
      intro x y hxy
      exact mul_le_mul_of_nonneg_right hxy hC
    have hvarv : eVariationOn (fun t : ℝ => t * C) (Icc (0 : ℝ) 1) =
        ENNReal.ofReal C := by
      have h := (hvmono.monotoneOn univ).eVariationOn_eq
        (a := (0 : ℝ)) (b := 1) (mem_univ 0) (mem_univ 1)
      simpa only [univ_inter, zero_mul, one_mul, sub_zero] using h
    have hle : eVariationOn P.extend (Icc (0 : ℝ) 1) ≤
        eVariationOn (fun t : ℝ => t * C) (Icc (0 : ℝ) 1) := by
      apply DifferentialGeometry.Analysis.eVariationOn_le_of_dist_le
        (f := P.extend) (ν := fun t : ℝ => t * C) (s := Icc (0 : ℝ) 1)
      intro x hx y hy
      have hxext : P.extend x = γ x := by
        simpa only using hPext ⟨x, hx⟩
      have hyext : P.extend y = γ y := by
        simpa only using hPext ⟨y, hy⟩
      rw [hxext, hyext]
      rcases le_total x y with hxy | hyx
      · have hdistv : dist (x * C) (y * C) = y * C - x * C := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
            (mul_le_mul_of_nonneg_right hxy hC))]
          ring
        rw [hdistv]
        calc
          dist (γ x) (γ y) ≤ (y - x) * C := hγdist x hx y hy hxy
          _ = y * C - x * C := by ring
      · have hdistv : dist (x * C) (y * C) = x * C - y * C := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (mul_le_mul_of_nonneg_right hyx hC))]
        rw [dist_comm (γ x) (γ y), hdistv]
        calc
          dist (γ y) (γ x) ≤ (x - y) * C := hγdist y hy x hx hyx
          _ = x * C - y * C := by ring
    exact hle.trans_eq hvarv
  have hvar : eVariationOn c univ = eVariationOn P.extend (Icc (0 : ℝ) 1) := by
    rw [Path.eVariationOn_extend P]
    rfl
  refine ⟨c, hc, hγ0, hγ1, ?_, ?_⟩
  · intro t
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.property.1, t.property.2⟩
    have hd : dist (γ 0) (γ t) ≤ (t : ℝ) * (dist p q + δ) := by
      simpa only [sub_zero] using hγdist 0 (by norm_num) t ht t.property.1
    have htle : (t : ℝ) * (dist p q + δ) ≤ dist p q + δ := by
      calc
        (t : ℝ) * (dist p q + δ) ≤ 1 * (dist p q + δ) :=
          mul_le_mul_of_nonneg_right t.property.2 (by positivity)
        _ = dist p q + δ := one_mul _
    have hδR : dist p q + δ ≤ (dist p q + R) / 2 := by
      dsimp only [δ]
      have hmin : min (ε / 2) ((R - dist p q) / 2) ≤ (R - dist p q) / 2 := min_le_right _ _
      linarith
    have hmid : (dist p q + R) / 2 < R := by linarith
    have hlt : dist (γ 0) (γ t) < R :=
      lt_of_le_of_lt (le_trans hd htle) (hδR.trans_lt hmid)
    rw [hγ0] at hlt
    simpa only [c, dist_comm] using (Metric.mem_closedBall'.mpr hlt.le)
  · calc
      eVariationOn c univ = eVariationOn P.extend (Icc (0 : ℝ) 1) := hvar
      _ ≤ ENNReal.ofReal (dist p q + δ) := hvarIcc
      _ < ENNReal.ofReal (dist p q + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < dist p q + ε)).mpr (by
          dsimp only [δ]
          linarith [min_le_left (ε / 2) ((R - dist p q) / 2)])

theorem exists_isometric_segment_of_isCompact_closedBall
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    (p q : X) {R : ℝ} (hR : dist p q < R)
    (hcompact : IsCompact (closedBall p R)) :
    ∃ γ : ℝ → X, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q),
        dist (γ s) (γ t) = |s - t| := by
  by_cases hpq : p = q
  · subst q
    refine ⟨fun _ => p, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [hs0, ht0, dist_self, sub_self, abs_zero]
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hseg := Metric.exists_metric_segment_of_compact_arbitrarily_short_curves
    hcompact (exists_short_curve_of_approx_segment hX hR)
  obtain ⟨f, hfcont, hf0, hf1, hfmem, hfiso⟩ := hseg
  let g : Icc (0 : ℝ) (dist p q) → X := fun t =>
    f ⟨t.1 / dist p q, by
      constructor
      · exact div_nonneg t.2.1 hd.le
      · exact (div_le_one hd).mpr t.2.2⟩
  let γ : ℝ → X := IccExtend hd.le g
  have hγ0 : γ 0 = p := by
    change IccExtend hd.le g 0 = p
    rw [IccExtend_of_mem (h := hd.le) (f := g) (x := (0 : ℝ))
      (hx := show (0 : ℝ) ∈ Icc 0 (dist p q) from ⟨le_rfl, hd.le⟩)]
    dsimp only [g]
    have h0 : (⟨0 / dist p q, by
        constructor
        · exact div_nonneg (le_refl (0 : ℝ)) hd.le
        · exact (div_le_one hd).mpr hd.le⟩ : unitInterval) = 0 := by
      apply Subtype.ext
      norm_num
    rw [h0]
    exact hf0
  have hγend : γ (dist p q) = q := by
    change IccExtend hd.le g (dist p q) = q
    rw [IccExtend_of_mem (h := hd.le) (f := g) (x := dist p q)
      (hx := show dist p q ∈ Icc 0 (dist p q) from ⟨hd.le, le_rfl⟩)]
    dsimp only [g]
    have h1 : (⟨dist p q / dist p q, by
        constructor
        · exact div_nonneg hd.le hd.le
        · exact (div_le_one hd).mpr le_rfl⟩ : unitInterval) = 1 := by
      apply Subtype.ext
      norm_num [hd.ne']
    rw [h1]
    exact hf1
  refine ⟨γ, hγ0, hγend, ?_⟩
  intro s hs t ht
  change dist (IccExtend hd.le g s) (IccExtend hd.le g t) = |s - t|
  rw [IccExtend_of_mem (h := hd.le) (f := g) (x := s) (hx := hs),
    IccExtend_of_mem (h := hd.le) (f := g) (x := t) (hx := ht)]
  dsimp only [g]
  calc
    dist (f ⟨s / dist p q, ⟨div_nonneg hs.1 hd.le,
        (div_le_one hd).mpr hs.2⟩⟩)
      (f ⟨t / dist p q, ⟨div_nonneg ht.1 hd.le,
        (div_le_one hd).mpr ht.2⟩⟩) =
        dist p q * dist (⟨s / dist p q, ⟨div_nonneg hs.1 hd.le,
          (div_le_one hd).mpr hs.2⟩⟩ : unitInterval)
          ⟨t / dist p q, ⟨div_nonneg ht.1 hd.le,
            (div_le_one hd).mpr ht.2⟩⟩ := hfiso _ _
    _ = dist p q * (|s - t| / dist p q) := by
      congr 1
      change dist (s / dist p q) (t / dist p q) = |s - t| / dist p q
      rw [Real.dist_eq]
      have h : s / dist p q - t / dist p q = (s - t) / dist p q := by
        field_simp [hd.ne']
      rw [h, abs_div, abs_of_pos hd]
    _ = |s - t| := by field_simp [hd.ne']


end Metric
