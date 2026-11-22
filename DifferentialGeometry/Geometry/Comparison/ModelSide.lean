module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import DifferentialGeometry.Geometry.Comparison.ModelAngle
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import DifferentialGeometry.Geometry.Comparison.AngleShortening
public import Mathlib.Topology.Bases
public import DifferentialGeometry.Geometry.Comparison.FourPoint

@[expose] public section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

noncomputable def modelSideNegCurvature (κ a b θ : ℝ) : ℝ :=
  if κ = 0 then sqrt (a ^ 2 + b ^ 2 - 2 * a * b * cos θ) else
    arcosh (cosh (sqrt κ * a) * cosh (sqrt κ * b) -
      sinh (sqrt κ * a) * sinh (sqrt κ * b) * cos θ) / sqrt κ

private theorem hyperbolic_cosine_law_ge_one {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 ≤ cosh a * cosh b - sinh a * sinh b * cos θ := by
  have hmul := mul_le_mul_of_nonneg_left (cos_le_one θ)
    (mul_nonneg (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr hb))
  have h := one_le_cosh (a - b)
  rw [cosh_sub] at h
  linarith

theorem modelSideNegCurvature_nonneg {κ a b θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ modelSideNegCurvature κ a b θ := by
  by_cases hk : κ = 0
  · rw [modelSideNegCurvature, ite_eq_left hk]
    exact sqrt_nonneg _
  · rw [modelSideNegCurvature, ite_eq_right hk]
    exact div_nonneg (arcosh_nonneg (hyperbolic_cosine_law_ge_one
      (mul_nonneg (sqrt_nonneg κ) ha) (mul_nonneg (sqrt_nonneg κ) hb))) (sqrt_nonneg κ)

theorem cosh_sqrt_mul_modelSideNegCurvature {κ a b θ : ℝ}
    (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cosh (sqrt κ * modelSideNegCurvature κ a b θ) =
      cosh (sqrt κ * a) * cosh (sqrt κ * b) -
        sinh (sqrt κ * a) * sinh (sqrt κ * b) * cos θ := by
  rw [modelSideNegCurvature, ite_eq_right hκ.ne']
  have hs : sqrt κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
  rw [mul_div_cancel₀ _ hs]
  exact cosh_arcosh (hyperbolic_cosine_law_ge_one
    (mul_nonneg (sqrt_nonneg κ) ha) (mul_nonneg (sqrt_nonneg κ) hb))

theorem modelSideNegCurvature_pi {κ a b : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    modelSideNegCurvature κ a b Real.pi = a + b := by
  by_cases hk : κ = 0
  · rw [modelSideNegCurvature, ite_eq_left hk, cos_pi]
    have heq : a ^ 2 + b ^ 2 - 2 * a * b * (-1) = (a + b) ^ 2 := by ring
    rw [heq, sqrt_sq (add_nonneg ha hb)]
  · have hs : 0 < sqrt κ := sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
    rw [modelSideNegCurvature, ite_eq_right hk, cos_pi, mul_neg_one, sub_neg_eq_add,
      ← cosh_add, ← mul_add, arcosh_cosh (mul_nonneg hs.le (add_nonneg ha hb))]
    exact mul_div_cancel_left₀ _ hs.ne'

theorem modelSideNegCurvature_zero_angle {κ a b : ℝ} (hκ : 0 ≤ κ) :
    modelSideNegCurvature κ a b 0 = |a - b| := by
  by_cases hk : κ = 0
  · rw [modelSideNegCurvature, ite_eq_left hk, cos_zero, mul_one]
    have heq : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring
    rw [heq, sqrt_sq_eq_abs]
  · have hs : 0 < sqrt κ := sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
    rw [modelSideNegCurvature, ite_eq_right hk, cos_zero, mul_one, ← cosh_sub,
      ← mul_sub, ← cosh_abs (sqrt κ * (a - b)), arcosh_cosh (abs_nonneg _),
      abs_mul, abs_of_pos hs]
    exact mul_div_cancel_left₀ _ hs.ne'

theorem modelSideNegCurvature_mono_angle {κ a b θ φ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : 0 ≤ θ) (hφ : φ ≤ Real.pi) (hle : θ ≤ φ) :
    modelSideNegCurvature κ a b θ ≤ modelSideNegCurvature κ a b φ := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi hθ hφ hle
  by_cases hk : κ = 0
  · simp only [modelSideNegCurvature, ite_eq_left hk]
    apply sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * a * b by positivity)
    linarith
  · have hs : 0 < sqrt κ := sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
    simp only [modelSideNegCurvature, ite_eq_right hk]
    apply div_le_div_of_nonneg_right _ hs.le
    apply (arcosh_le_arcosh
      (lt_of_lt_of_le zero_lt_one (hyperbolic_cosine_law_ge_one (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)))
      (lt_of_lt_of_le zero_lt_one (hyperbolic_cosine_law_ge_one (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)))).mpr
    have h := mul_le_mul_of_nonneg_left hcos
      (mul_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hs.le ha))
        (sinh_nonneg_iff.mpr (mul_nonneg hs.le hb)))
    linarith

theorem modelSideNegCurvature_mem_Icc {κ a b θ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    modelSideNegCurvature κ a b θ ∈ Icc |a - b| (a + b) := by
  constructor
  · rw [← modelSideNegCurvature_zero_angle (a := a) (b := b) hκ]
    exact modelSideNegCurvature_mono_angle hκ ha hb le_rfl hθ.2 hθ.1
  · rw [← modelSideNegCurvature_pi (a := a) (b := b) hκ ha hb]
    exact modelSideNegCurvature_mono_angle hκ ha hb hθ.1 le_rfl hθ.2

theorem modelSideNegCurvature_zero_sq {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    modelSideNegCurvature 0 a b θ ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos θ := by
  rw [modelSideNegCurvature, ite_eq_left rfl]
  apply sq_sqrt
  have h := mul_le_mul_of_nonneg_left (cos_le_one θ) (show 0 ≤ 2 * a * b by positivity)
  nlinarith [sq_nonneg (a - b)]

theorem modelSideNegCurvature_comparisonAngle {κ a b c : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hlower : |a - b| ≤ c) (hupper : c ≤ a + b) :
    modelSideNegCurvature κ a b (comparisonAngleNegCurvature κ a b c) = c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans hlower
  by_cases hk : κ = 0
  · subst κ
    rw [modelSideNegCurvature, ite_eq_left rfl, comparisonAngleNegCurvature_zero,
      cos_comparisonAngle ha hb hlower hupper,
      mul_div_cancel₀ _ (show 2 * a * b ≠ 0 by positivity), sub_sub_cancel, sqrt_sq hc]
  · have hkpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hk)
    have hs : 0 < sqrt κ := sqrt_pos.mpr hkpos
    have hden : sinh (sqrt κ * a) * sinh (sqrt κ * b) ≠ 0 :=
      (mul_pos (sinh_pos_iff.mpr (mul_pos hs ha)) (sinh_pos_iff.mpr (mul_pos hs hb))).ne'
    rw [modelSideNegCurvature, ite_eq_right hk,
      cos_comparisonAngleNegCurvature_of_pos hkpos ha hb hlower hupper,
      mul_div_cancel₀ _ hden, sub_sub_cancel, arcosh_cosh (mul_nonneg hs.le hc)]
    exact mul_div_cancel_left₀ _ hs.ne'

theorem comparisonAngleNegCurvature_modelSide {κ a b θ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    comparisonAngleNegCurvature κ a b (modelSideNegCurvature κ a b θ) = θ := by
  by_cases hk : κ = 0
  · subst κ
    rw [comparisonAngleNegCurvature_zero, comparisonAngle, comparisonCosine, modelSideNegCurvature_zero_sq ha.le hb.le,
      sub_sub_cancel, mul_div_cancel_left₀ _ (show 2 * a * b ≠ 0 by positivity), arccos_cos hθ.1 hθ.2]
  · have hkpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hk)
    have hs : 0 < sqrt κ := sqrt_pos.mpr hkpos
    have hden : sinh (sqrt κ * a) * sinh (sqrt κ * b) ≠ 0 :=
      (mul_pos (sinh_pos_iff.mpr (mul_pos hs ha)) (sinh_pos_iff.mpr (mul_pos hs hb))).ne'
    rw [comparisonAngleNegCurvature, ite_eq_right hk,
      cosh_sqrt_mul_modelSideNegCurvature hkpos ha.le hb.le,
      sub_sub_cancel, mul_div_cancel_left₀ _ hden, arccos_cos hθ.1 hθ.2]

theorem modelSideNegCurvature_comm (κ a b θ : ℝ) :
    modelSideNegCurvature κ a b θ = modelSideNegCurvature κ b a θ := by
  unfold modelSideNegCurvature
  split
  · congr 1
    ring
  · congr 2
    ring

theorem modelSideNegCurvature_zero_left {κ b θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    modelSideNegCurvature κ 0 b θ = b := by
  by_cases hk : κ = 0
  · simp only [modelSideNegCurvature, ite_eq_left hk, zero_pow (by decide : 2 ≠ 0),
      zero_add, mul_zero, zero_mul, sub_zero]
    exact sqrt_sq hb
  · have hs : 0 < sqrt κ := sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
    simp only [modelSideNegCurvature, ite_eq_right hk, mul_zero, cosh_zero, one_mul,
      sinh_zero, zero_mul, sub_zero, arcosh_cosh (mul_nonneg hs.le hb)]
    exact mul_div_cancel_left₀ _ hs.ne'

theorem modelSideNegCurvature_zero_right {κ a θ : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    modelSideNegCurvature κ a 0 θ = a := by
  rw [modelSideNegCurvature_comm]
  exact modelSideNegCurvature_zero_left hκ ha

theorem tendsto_modelSideNegCurvature {I : Type*} {l : Filter I}
    {a b θ : I → ℝ} {κ a₀ b₀ θ₀ : ℝ} (hκ : 0 ≤ κ)
    (ha : Filter.Tendsto a l (nhds a₀)) (hb : Filter.Tendsto b l (nhds b₀))
    (hθ : Filter.Tendsto θ l (nhds θ₀)) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) :
    Filter.Tendsto (fun i => modelSideNegCurvature κ (a i) (b i) (θ i)) l
      (nhds (modelSideNegCurvature κ a₀ b₀ θ₀)) := by
  by_cases hk : κ = 0
  · have h := (((ha.pow 2).add (hb.pow 2)).sub
      (((ha.const_mul 2).mul hb).mul ((continuous_cos.tendsto _).comp hθ))).sqrt
    simpa only [modelSideNegCurvature, ite_eq_left hk, Function.comp_def] using h
  · have hs : 0 < sqrt κ := sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
    have hka := ha.const_mul (sqrt κ)
    have hkb := hb.const_mul (sqrt κ)
    have hnum := ((continuous_cosh.tendsto _).comp hka).mul ((continuous_cosh.tendsto _).comp hkb)
    have hprod := (((continuous_sinh.tendsto _).comp hka).mul
      ((continuous_sinh.tendsto _).comp hkb)).mul ((continuous_cos.tendsto _).comp hθ)
    have hinner := hnum.sub hprod
    have hge := hyperbolic_cosine_law_ge_one (θ := θ₀)
      (mul_nonneg hs.le ha₀) (mul_nonneg hs.le hb₀)
    have hlog := (hinner.add ((hinner.pow 2).sub tendsto_const_nhds).sqrt).log
      (show cosh (sqrt κ * a₀) * cosh (sqrt κ * b₀) -
        sinh (sqrt κ * a₀) * sinh (sqrt κ * b₀) * cos θ₀ +
        sqrt ((cosh (sqrt κ * a₀) * cosh (sqrt κ * b₀) -
          sinh (sqrt κ * a₀) * sinh (sqrt κ * b₀) * cos θ₀) ^ 2 - 1) ≠ 0 by
        have hp := zero_lt_one.trans_le hge
        positivity)
    simpa only [modelSideNegCurvature, ite_eq_right hk, arcosh, Function.comp_def] using
      hlog.div_const (sqrt κ)

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_uniform_modelSideNegCurvature_near_sum
    {κ L η : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b θ : ℝ,
      a ∈ Icc (0 : ℝ) L → b ∈ Icc (0 : ℝ) L → θ ∈ Icc (0 : ℝ) Real.pi →
      |θ - Real.pi| < δ → |modelSideNegCurvature κ a b θ - (a + b)| < η := by
  let K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) L ×ˢ (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) Real.pi)
  let f : ℝ × ℝ × ℝ → ℝ := fun z => modelSideNegCurvature κ z.1 z.2.1 z.2.2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : ContinuousOn f K := by
    intro z hz
    have hcont : ContinuousAt f z :=
      tendsto_modelSideNegCurvature hκ continuous_fst.continuousAt.tendsto
        (continuous_fst.comp continuous_snd).continuousAt.tendsto
        (continuous_snd.comp continuous_snd).continuousAt.tendsto hz.1.1 hz.2.1.1
    exact hcont.continuousWithinAt
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, ?_⟩
  intro a b θ ha hb hθ hclose
  have hdist : dist (a, b, θ) (a, b, Real.pi) < δ := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
    exact ⟨hδ, hδ, hclose⟩
  have h := hd (a, b, θ) ⟨ha, hb, hθ⟩ (a, b, Real.pi)
    ⟨ha, hb, pi_nonneg, le_rfl⟩ hdist
  change |modelSideNegCurvature κ a b θ - modelSideNegCurvature κ a b Real.pi| < η at h
  rwa [modelSideNegCurvature_pi hκ ha.1 hb.1] at h

theorem tendsto_modelSideNegCurvature_deficit_of_angle_pi
    {I : Type*} {l : Filter I} {a b θ : I → ℝ} {κ L : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ᶠ i in l, a i ∈ Icc (0 : ℝ) L ∧ b i ∈ Icc (0 : ℝ) L ∧
      θ i ∈ Icc (0 : ℝ) Real.pi) (hθ : Tendsto θ l (𝓝 Real.pi)) :
    Tendsto (fun i => a i + b i - modelSideNegCurvature κ (a i) (b i) (θ i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := exists_uniform_modelSideNegCurvature_near_sum (L := L) hκ hη
  have hsmall := Metric.tendsto_nhds.mp hθ δ hδ
  filter_upwards [hbound, hsmall] with i hi hclose
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  apply hd (a i) (b i) (θ i) hi.1 hi.2.1 hi.2.2
  simpa only [Real.dist_eq] using hclose

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem modelSideNegCurvature_point_on_side_le_dist
    {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 0 ≤ κ) {Ω : Set X}
    (hcomp : fourPointComparison κ Ω) {q u x z : X}
    (hq : q ∈ Ω) (hu : u ∈ Ω) (hx : x ∈ Ω) (hz : z ∈ Ω)
    (hparts : dist q x = dist q u + dist u x) :
    modelSideNegCurvature κ (dist q u) (dist q z)
      (comparisonAngleNegCurvature κ (dist q x) (dist q z) (dist x z)) ≤ dist u z := by
  by_cases huq : u = q
  · subst u
    rw [dist_self, modelSideNegCurvature_zero_left hκ dist_nonneg]
  by_cases hzq : z = q
  · subst z
    rw [dist_self, modelSideNegCurvature_zero_right hκ dist_nonneg, dist_comm u q]
  have ha : 0 < dist q u := dist_pos.mpr (Ne.symm huq)
  have hb : 0 < dist q z := dist_pos.mpr (Ne.symm hzq)
  have hangle := comparisonAngleNegCurvature_le_of_shortening_left hκ hcomp hq hu hx hz ha hzq hparts
  have hlo := abs_dist_sub_le u z q
  rw [dist_comm u q, dist_comm z q] at hlo
  have hhi := dist_triangle u q z
  rw [dist_comm u q] at hhi
  calc
    modelSideNegCurvature κ (dist q u) (dist q z)
        (comparisonAngleNegCurvature κ (dist q x) (dist q z) (dist x z)) ≤
      modelSideNegCurvature κ (dist q u) (dist q z)
        (comparisonAngleNegCurvature κ (dist q u) (dist q z) (dist u z)) :=
      modelSideNegCurvature_mono_angle hκ ha.le hb.le
        (comparisonAngleNegCurvature_mem_Icc _ _ _ _).1
        (comparisonAngleNegCurvature_mem_Icc _ _ _ _).2 hangle
    _ = dist u z := modelSideNegCurvature_comparisonAngle hκ ha hb hlo hhi

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem comparisonAngleNegCurvature_mul_scale {κ t : ℝ} (hκ : 0 ≤ κ)
    (ht : 0 < t) (a b c : ℝ) :
    comparisonAngleNegCurvature κ (a * t) (b * t) c =
      comparisonAngleNegCurvature (κ * t ^ 2) a b (c / t) := by
  by_cases hk : κ = 0
  · subst κ
    simp only [zero_mul, comparisonAngleNegCurvature_zero]
    have hcancel : t * (c / t) = c := by field_simp
    simpa only [mul_comm t a, mul_comm t b, hcancel] using
      comparisonAngle_scale a b (c / t) ht
  · have hkt : κ * t ^ 2 ≠ 0 := mul_ne_zero hk (pow_ne_zero _ ht.ne')
    have hs : Real.sqrt (κ * t ^ 2) = Real.sqrt κ * t := by
      rw [Real.sqrt_mul hκ, Real.sqrt_sq ht.le]
    have hcancel : Real.sqrt κ * t * (c / t) = Real.sqrt κ * c := by
      field_simp
    simp only [comparisonAngleNegCurvature, ite_eq_right hk, ite_eq_right hkt, hs,
      hcancel]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem dist_div_tendsto_of_joint_comparisonAngle
    {X : Type*} [MetricSpace X] {κ R S α : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 < R) (hS : 0 < S)
    (p : X) (γ β : ℝ → X)
    (hγrad : ∀ s ∈ Ioc 0 R, dist p (γ s) = s)
    (hβrad : ∀ s ∈ Ioc 0 S, dist p (β s) = s)
    (hangle : Tendsto (fun z : ℝ × ℝ =>
      comparisonAngleNegCurvature κ z.1 z.2 (dist (γ z.1) (β z.2)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 α))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => dist (γ (a * t)) (β (b * t)) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos α))) := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have htzero : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hatzero : Tendsto (fun t : ℝ => a * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul htzero
  have hbtzero : Tendsto (fun t : ℝ => b * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul htzero
  have hat : Tendsto (fun t : ℝ => a * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hatzero, htpos.mono (fun _ ht => mul_pos ha ht)⟩
  have hbt : Tendsto (fun t : ℝ => b * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbtzero, htpos.mono (fun _ ht => mul_pos hb ht)⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a * t ∈ Ioc 0 R ∧ b * t ∈ Ioc 0 S := by
    filter_upwards [htpos, hatzero.eventually (gt_mem_nhds hR),
      hbtzero.eventually (gt_mem_nhds hS)] with t ht haR hbS
    exact ⟨⟨mul_pos ha ht, haR.le⟩, ⟨mul_pos hb ht, hbS.le⟩⟩
  let d : ℝ → ℝ := fun t => dist (γ (a * t)) (β (b * t)) / t
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d t ∈ Icc |a - b| (a + b) := by
    filter_upwards [htpos, hsmall] with t ht hsmallt
    have hg := hγrad _ hsmallt.1
    have hb' := hβrad _ hsmallt.2
    have hlo := abs_dist_sub_le (γ (a * t)) (β (b * t)) p
    rw [dist_comm _ p, dist_comm _ p, hg, hb', ← sub_mul, abs_mul,
      abs_of_pos ht] at hlo
    have hup := dist_triangle (γ (a * t)) p (β (b * t))
    rw [dist_comm _ p, hg, hb', ← add_mul] at hup
    exact ⟨(le_div_iff₀ ht).mpr hlo, (div_le_iff₀ ht).mpr hup⟩
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbound
  intro c hc hcluster
  obtain ⟨τ, hdτ, hτ⟩ := hcluster.exists_seq_tendsto
  have hτzero := htzero.comp hτ
  have hkτ : Tendsto (fun i => κ * (τ i) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul (hτzero.pow 2)
  have hmodel := tendsto_comparisonAngleNegCurvature_zero hkτ tendsto_const_nhds
    tendsto_const_nhds hdτ (Filter.Eventually.of_forall (fun i => mul_nonneg hκ (sq_nonneg _))) ha hb
  have hactual := (hangle.comp (hat.prodMk hbt)).comp hτ
  have hscaled : Tendsto (fun i => comparisonAngleNegCurvature (κ * (τ i) ^ 2) a b
      (dist (γ (a * τ i)) (β (b * τ i)) / τ i)) atTop (𝓝 α) := by
    apply hactual.congr'
    filter_upwards [hτ.eventually htpos] with i hi
    exact comparisonAngleNegCurvature_mul_scale hκ hi a b _
  have heq : comparisonAngle a b c = α := tendsto_nhds_unique hmodel hscaled
  have hinv := modelSideNegCurvature_comparisonAngle (κ := 0) (by rfl : (0 : ℝ) ≤ 0)
    ha hb hc.1 hc.2
  simpa only [comparisonAngleNegCurvature_zero, heq, modelSideNegCurvature, ite_true] using hinv.symm

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem dist_eq_abs_sub_of_common_opposite {κ : ℝ} (hκ : 0 ≤ κ) {S : Set X}
    (hcomp : fourPointComparison κ S) {p x y z : X}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hzp : z ≠ p)
    (hxz : dist x z = dist x p + dist p z)
    (hyz : dist y z = dist y p + dist p z) :
    dist x y = |dist x p - dist y p| := by
  by_cases hxp : x = p
  · subst x
    simp [dist_comm]
  by_cases hyp : y = p
  · subst y
    simp
  have hpx : 0 < dist p x := dist_pos.mpr (Ne.symm hxp)
  have hpy : 0 < dist p y := dist_pos.mpr (Ne.symm hyp)
  have hpz : 0 < dist p z := dist_pos.mpr hzp.symm
  have hangle_yz : comparisonAngleNegCurvature κ (dist p y) (dist p z) (dist y z) = Real.pi := by
    rw [hyz, dist_comm y p]
    exact comparisonAngleNegCurvature_add hκ hpy hpz
  have hangle_zx : comparisonAngleNegCurvature κ (dist p z) (dist p x) (dist z x) = Real.pi := by
    rw [dist_comm z x, hxz, dist_comm x p, add_comm]
    exact comparisonAngleNegCurvature_add hκ hpz hpx
  have hsum := hcomp p hp x hx y hy z hz hxp hyp hzp
  rw [hangle_yz, hangle_zx] at hsum
  have hzero : comparisonAngleNegCurvature κ (dist p x) (dist p y) (dist x y) = 0 := by
    have hnonneg := (comparisonAngleNegCurvature_mem_Icc κ (dist p x) (dist p y) (dist x y)).1
    linarith
  have hm := modelSideNegCurvature_comparisonAngle hκ hpx hpy
    (show |dist p x - dist p y| ≤ dist x y by
      simpa only [dist_comm p x, dist_comm p y] using abs_dist_sub_le x y p)
    (show dist x y ≤ dist p x + dist p y by
      simpa only [dist_comm x p] using dist_triangle x p y)
  rw [hzero, modelSideNegCurvature_zero_angle hκ] at hm
  simpa only [dist_comm p x, dist_comm p y] using hm.symm

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
