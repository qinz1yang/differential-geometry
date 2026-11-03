module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Analysis.Calculus.ParamVariationGE

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set intervalIntegral
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem hasDerivAt_line (a b : V) (ε : ℝ) : HasDerivAt (fun t : ℝ => a + t • b) b ε := by
  have h := ((hasDerivAt_id ε).smul_const b).const_add a
  simpa only [id, one_smul] using h

private theorem hasDerivAt_norm_line (a b : V) {ε : ℝ} (h : a + ε • b ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖a + t • b‖) (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ε := by
  have h1 := (hasDerivAt_line a b ε).norm_sq
  have hn : ‖a + ε • b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have h2 := h1.sqrt hn
  have h3 : (fun t : ℝ => √(‖a + t • b‖ ^ 2)) = fun t : ℝ => ‖a + t • b‖ := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  refine h2.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  have : ‖a + ε • b‖ ≠ 0 := norm_ne_zero_iff.2 h
  field_simp

private theorem hasDerivAt_ratio_line (a b : V) {ε : ℝ} (h : a + ε • b ≠ 0) :
    HasDerivAt (fun t : ℝ => inner ℝ (a + t • b) b / ‖a + t • b‖)
      ((‖b‖ ^ 2 - (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ^ 2) / ‖a + ε • b‖) ε := by
  have hn := hasDerivAt_norm_line a b h
  have hi : HasDerivAt (fun t : ℝ => inner ℝ (a + t • b) b) (inner ℝ b b) ε := by
    have := (hasDerivAt_line a b ε).inner (𝕜 := ℝ) (hasDerivAt_const ε b)
    simpa using this
  have hne : ‖a + ε • b‖ ≠ 0 := norm_ne_zero_iff.2 h
  refine (hi.div hn hne).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  field_simp

private theorem hasDerivAt_rho_line {ρ : V → ℝ} {p x : V} {ε : ℝ}
    (h : DifferentiableAt ℝ ρ (p + ε • x)) :
    HasDerivAt (fun t : ℝ => ρ (p + t • x)) (fderiv ℝ ρ (p + ε • x) x) ε :=
  h.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_line p x ε)

private theorem hasDerivAt_drho_line {ρ : V → ℝ} {p x : V} {ε : ℝ}
    (h : DifferentiableAt ℝ (fderiv ℝ ρ) (p + ε • x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ ρ (p + t • x) x)
      (fderiv ℝ (fderiv ℝ ρ) (p + ε • x) x x) ε := by
  have h1 := h.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_line p x ε)
  have h2 := h1.clm_apply (hasDerivAt_const ε x)
  simpa using h2

private def weightedLengthIntegrand (ρ : V → ℝ) (p x a b : V) (ε : ℝ) : ℝ := ρ (p + ε • x) * ‖a + ε • b‖

private def weightedLengthFirstVariation (ρ : V → ℝ) (p x a b : V) (ε : ℝ) : ℝ :=
  fderiv ℝ ρ (p + ε • x) x * ‖a + ε • b‖ +
    ρ (p + ε • x) * (inner ℝ (a + ε • b) b / ‖a + ε • b‖)

private def weightedLengthSecondVariation (ρ : V → ℝ) (p x a b : V) (ε : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ ρ) (p + ε • x) x x * ‖a + ε • b‖ +
    2 * fderiv ℝ ρ (p + ε • x) x * (inner ℝ (a + ε • b) b / ‖a + ε • b‖) +
    ρ (p + ε • x) * ((‖b‖ ^ 2 - (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ^ 2) / ‖a + ε • b‖)

private theorem hasDerivAt_weightedLengthIntegrand {ρ : V → ℝ} {p x a b : V} {ε : ℝ}
    (hρ : DifferentiableAt ℝ ρ (p + ε • x)) (h : a + ε • b ≠ 0) :
    HasDerivAt (weightedLengthIntegrand ρ p x a b) (weightedLengthFirstVariation ρ p x a b ε) ε :=
  (hasDerivAt_rho_line hρ).mul (hasDerivAt_norm_line a b h)
    |>.congr_deriv (by simp only [weightedLengthFirstVariation])

private theorem hasDerivAt_weightedLengthFirstVariation {ρ : V → ℝ} {p x a b : V} {ε : ℝ}
    (hρ : DifferentiableAt ℝ ρ (p + ε • x))
    (hρ' : DifferentiableAt ℝ (fderiv ℝ ρ) (p + ε • x)) (h : a + ε • b ≠ 0) :
    HasDerivAt (weightedLengthFirstVariation ρ p x a b) (weightedLengthSecondVariation ρ p x a b ε) ε :=
  (((hasDerivAt_drho_line hρ').mul (hasDerivAt_norm_line a b h)).add
    ((hasDerivAt_rho_line hρ).mul (hasDerivAt_ratio_line a b h)))
    |>.congr_deriv (by simp only [weightedLengthSecondVariation]; ring)

open DifferentialGeometry.Analysis

private theorem exists_variation_window {W : Set V} (hW : IsOpen W) {c X : ℝ → V} {L : ℝ}
    (hc : ContDiff ℝ 1 c) (hX : ContDiff ℝ 1 X)
    (hcW : ∀ s ∈ Icc 0 L, c s ∈ W) (hreg : ∀ s ∈ Icc 0 L, deriv c s ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t ∈ Icc (-ε₀) ε₀, ∀ s ∈ Icc 0 L,
      c s + t • X s ∈ W ∧ deriv c s + t • deriv X s ≠ 0 := by
  have hcd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hXd : Continuous (deriv X) := hX.continuous_deriv le_rfl
  have hq : Continuous fun p : ℝ × ℝ => c p.2 + p.1 • X p.2 :=
    (hc.continuous.comp continuous_snd).add
      (continuous_fst.smul (hX.continuous.comp continuous_snd))
  have hr : Continuous fun p : ℝ × ℝ => deriv c p.2 + p.1 • deriv X p.2 :=
    (hcd.comp continuous_snd).add (continuous_fst.smul (hXd.comp continuous_snd))
  have hN : IsOpen {p : ℝ × ℝ | c p.2 + p.1 • X p.2 ∈ W ∧ deriv c p.2 + p.1 • deriv X p.2 ≠ 0} :=
    (hW.preimage hq).inter (isClosed_singleton.isOpen_compl.preimage hr)
  have hK0 : IsCompact (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) L) := isCompact_singleton.prod isCompact_Icc
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) L ⊆
      {p : ℝ × ℝ | c p.2 + p.1 • X p.2 ∈ W ∧ deriv c p.2 + p.1 • deriv X p.2 ≠ 0} := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht0 : t = 0 := ht
    subst ht0
    simp only [mem_ofPred_eq, zero_smul, add_zero]
    exact ⟨hcW s hs, hreg s hs⟩
  obtain ⟨δ, hδ, hth⟩ := hK0.exists_thickening_subset_open hN hsub
  refine ⟨δ / 2, by positivity, fun t ht s hs => ?_⟩
  have hmem : (t, s) ∈ Metric.thickening δ (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) L) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, s), ⟨rfl, hs⟩, ?_⟩
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, sub_self, abs_zero]
    refine max_lt ?_ hδ
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  exact hth hmem

private theorem weightedLength_continuity {W : Set V} (hW : IsOpen W) {ρ : V → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ W) {c X : ℝ → V} {L ε₀ : ℝ}
    (hc : ContDiff ℝ 1 c) (hX : ContDiff ℝ 1 X)
    (hwin : ∀ t ∈ Icc (-ε₀) ε₀, ∀ s ∈ Icc 0 L,
      c s + t • X s ∈ W ∧ deriv c s + t • deriv X s ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => weightedLengthFirstVariation ρ (c p.2) (X p.2) (deriv c p.2) (deriv X p.2) p.1)
      (Icc (-ε₀) ε₀ ×ˢ Icc 0 L) ∧
    ContinuousOn (fun p : ℝ × ℝ => weightedLengthSecondVariation ρ (c p.2) (X p.2) (deriv c p.2) (deriv X p.2) p.1)
      (Icc (-ε₀) ε₀ ×ˢ Icc 0 L) ∧
    ∀ ε ∈ Icc (-ε₀) ε₀,
      ContinuousOn (fun s => weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε) (Icc 0 L) := by
  have hcd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hXd : Continuous (deriv X) := hX.continuous_deriv le_rfl
  have hcc : Continuous c := hc.continuous
  have hXc : Continuous X := hX.continuous
  set K : Set (ℝ × ℝ) := Icc (-ε₀) ε₀ ×ˢ Icc 0 L with hK
  have hΦ : Continuous fun p : ℝ × ℝ => c p.2 + p.1 • X p.2 := by fun_prop
  have hΦW : ∀ p ∈ K, c p.2 + p.1 • X p.2 ∈ W := fun p hp => (hwin p.1 hp.1 p.2 hp.2).1
  have hXs : Continuous fun p : ℝ × ℝ => X p.2 := by fun_prop
  have hB : Continuous fun p : ℝ × ℝ => ‖deriv c p.2 + p.1 • deriv X p.2‖ := by fun_prop
  have hBne : ∀ p ∈ K, ‖deriv c p.2 + p.1 • deriv X p.2‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.2 (hwin p.1 hp.1 p.2 hp.2).2
  have hM : Continuous fun p : ℝ × ℝ =>
      inner ℝ (deriv c p.2 + p.1 • deriv X p.2) (deriv X p.2) := by fun_prop
  have hA0 : ContinuousOn (fun p : ℝ × ℝ => ρ (c p.2 + p.1 • X p.2)) K :=
    hρ.continuousOn.comp hΦ.continuousOn hΦW
  have hA1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ ρ (c p.2 + p.1 • X p.2) (X p.2)) K :=
    ((hρ.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hΦ.continuousOn hΦW).clm_apply
      hXs.continuousOn
  have hA2 : ContinuousOn
      (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ ρ) (c p.2 + p.1 • X p.2) (X p.2) (X p.2)) K := by
    have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) W :=
      (hρ.fderiv_of_isOpen hW (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hW le_rfl
    exact (((hfd2.comp hΦ.continuousOn hΦW).clm_apply hXs.continuousOn).clm_apply
      hXs.continuousOn)
  have hB1 : ContinuousOn (fun p : ℝ × ℝ =>
      inner ℝ (deriv c p.2 + p.1 • deriv X p.2) (deriv X p.2) /
        ‖deriv c p.2 + p.1 • deriv X p.2‖) K :=
    hM.continuousOn.div hB.continuousOn hBne
  have hN2 : Continuous fun p : ℝ × ℝ => ‖deriv X p.2‖ ^ 2 := by fun_prop
  have hB2 : ContinuousOn (fun p : ℝ × ℝ =>
      (‖deriv X p.2‖ ^ 2 - (inner ℝ (deriv c p.2 + p.1 • deriv X p.2) (deriv X p.2) /
        ‖deriv c p.2 + p.1 • deriv X p.2‖) ^ 2) / ‖deriv c p.2 + p.1 • deriv X p.2‖) K :=
    (hN2.continuousOn.sub (hB1.pow 2)).div hB.continuousOn hBne
  refine ⟨?_, ?_, ?_⟩
  · exact (hA1.mul hB.continuousOn).add (hA0.mul hB1)
  · exact ((hA2.mul hB.continuousOn).add ((continuousOn_const.mul hA1).mul hB1)).add
      (hA0.mul hB2)
  · intro ε hε
    have hmaps : ∀ s ∈ Icc 0 L, c s + ε • X s ∈ W := fun s hs => (hwin ε hε s hs).1
    have hηc : Continuous fun s => c s + ε • X s := by fun_prop
    have h0 : ContinuousOn (fun s => ρ (c s + ε • X s)) (Icc 0 L) :=
      hρ.continuousOn.comp hηc.continuousOn hmaps
    have hn : Continuous fun s => ‖deriv c s + ε • deriv X s‖ := by fun_prop
    exact h0.mul hn.continuousOn

private theorem weightedLength_minimality {W : Set V} {ρ : V → ℝ} {c X : ℝ → V} {L ε₀ : ℝ}
    (hc : ContDiff ℝ 1 c) (hX : ContDiff ℝ 1 X) (hX0 : X 0 = 0) (hXL : X L = 0)
    (hwin : ∀ t ∈ Icc (-ε₀) ε₀, ∀ s ∈ Icc 0 L,
      c s + t • X s ∈ W ∧ deriv c s + t • deriv X s ≠ 0)
    (hmin : ∀ η : ℝ → V, ContDiff ℝ 1 η → (∀ s ∈ Icc 0 L, η s ∈ W) → η 0 = c 0 → η L = c L →
      ∫ s in (0 : ℝ)..L, ρ (c s) * ‖deriv c s‖ ≤ ∫ s in (0 : ℝ)..L, ρ (η s) * ‖deriv η s‖) :
    ∀ ε ∈ Icc (-ε₀) ε₀, ∫ s in (0 : ℝ)..L, weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) 0 ≤
      ∫ s in (0 : ℝ)..L, weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε := by
  have hdη : ∀ ε : ℝ, ∀ s, deriv (fun s => c s + ε • X s) s = deriv c s + ε • deriv X s := by
    intro ε s
    exact (((hc.differentiable one_ne_zero) s).hasDerivAt.add
      (((hX.differentiable one_ne_zero) s).hasDerivAt.const_smul ε)).deriv
  have hFeq : ∀ ε : ℝ, (∫ s in (0 : ℝ)..L, weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε) =
      ∫ s in (0 : ℝ)..L, ρ (c s + ε • X s) * ‖deriv (fun s => c s + ε • X s) s‖ := by
    intro ε
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [weightedLengthIntegrand, hdη ε s]
  intro ε hε
  rw [hFeq 0, hFeq ε]
  have hηd : ContDiff ℝ 1 fun s => c s + ε • X s := by fun_prop
  have := hmin (fun s => c s + ε • X s) hηd
    (fun s hs => (hwin ε hε s hs).1) (by simp [hX0]) (by simp [hXL])
  simpa using this

private theorem weightedLength_slice_derivs {W : Set V} (hW : IsOpen W) {ρ : V → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ W) {c X : ℝ → V} {L ε₀ : ℝ}
    (hwin : ∀ t ∈ Icc (-ε₀) ε₀, ∀ s ∈ Icc 0 L,
      c s + t • X s ∈ W ∧ deriv c s + t • deriv X s ≠ 0) :
    (∀ s ∈ Icc 0 L, ∀ t ∈ Icc (-ε₀) ε₀,
      HasDerivAt (fun ε => weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε)
        (weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) t) t) ∧
    (∀ s ∈ Icc 0 L, ∀ t ∈ Icc (-ε₀) ε₀,
      HasDerivAt (fun ε => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε)
        (weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) t) t) := by
  have hρ1 : ∀ z ∈ W, DifferentiableAt ℝ ρ z := fun z hz =>
    (hρ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by norm_num)
  have hρ2 : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ ρ) z := fun z hz =>
    ((hρ.fderiv_of_isOpen hW (m := 1) (by norm_num)).contDiffAt (hW.mem_nhds hz)).differentiableAt
      (by norm_num)
  exact ⟨fun s hs t ht => hasDerivAt_weightedLengthIntegrand (hρ1 _ (hwin t ht s hs).1) (hwin t ht s hs).2,
    fun s hs t ht => hasDerivAt_weightedLengthFirstVariation (hρ1 _ (hwin t ht s hs).1) (hρ2 _ (hwin t ht s hs).1)
      (hwin t ht s hs).2⟩

theorem continuousOn_slice_zero {G : ℝ → ℝ → ℝ} {L ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc (-ε₀) ε₀ ×ˢ Icc 0 L)) :
    ContinuousOn (fun s => G 0 s) (Icc 0 L) := by
  have h00 : ∀ s ∈ Icc 0 L, ((0 : ℝ), s) ∈ Icc (-ε₀) ε₀ ×ˢ Icc 0 L := fun s hs =>
    ⟨⟨by linarith, hε₀.le⟩, hs⟩
  have hpair : ContinuousOn (fun s : ℝ => ((0 : ℝ), s)) (Icc 0 L) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have := ContinuousOn.comp (g := fun p : ℝ × ℝ => G p.1 p.2) (f := fun s : ℝ => ((0 : ℝ), s))
    hG hpair h00
  exact this

private theorem weightedLength_variation {W : Set V} (hW : IsOpen W) {ρ : V → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ W) {c X : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContDiff ℝ 1 c) (hX : ContDiff ℝ 1 X)
    (hcW : ∀ s ∈ Icc 0 L, c s ∈ W) (hreg : ∀ s ∈ Icc 0 L, deriv c s ≠ 0)
    (hX0 : X 0 = 0) (hXL : X L = 0)
    (hmin : ∀ η : ℝ → V, ContDiff ℝ 1 η → (∀ s ∈ Icc 0 L, η s ∈ W) → η 0 = c 0 → η L = c L →
      ∫ s in (0 : ℝ)..L, ρ (c s) * ‖deriv c s‖ ≤ ∫ s in (0 : ℝ)..L, ρ (η s) * ‖deriv η s‖) :
    IntervalIntegrable (fun s => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0)
        MeasureTheory.volume 0 L ∧
    IntervalIntegrable (fun s => weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0)
        MeasureTheory.volume 0 L ∧
    (∫ s in (0 : ℝ)..L, weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0) = 0 ∧
    0 ≤ ∫ s in (0 : ℝ)..L, weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0 := by
  obtain ⟨ε₀, hε₀, hwin⟩ := exists_variation_window hW hc hX hcW hreg
  obtain ⟨hG1c, hG2c, hFc⟩ := weightedLength_continuity hW hρ hc hX hwin
  have hmin' := weightedLength_minimality hc hX hX0 hXL hwin hmin
  obtain ⟨h1, h2⟩ := weightedLength_slice_derivs hW hρ hwin
  have hc1 : ContinuousOn (fun s => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0) (Icc 0 L) :=
    continuousOn_slice_zero
      (G := fun ε s => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε) hε₀ hG1c
  have hc2 : ContinuousOn (fun s => weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) 0) (Icc 0 L) :=
    continuousOn_slice_zero
      (G := fun ε s => weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε) hε₀ hG2c
  refine ⟨hc1.intervalIntegrable_of_Icc hL, hc2.intervalIntegrable_of_Icc hL, ?_, ?_⟩
  · exact integral_first_eq_zero
      (F := fun ε s => weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε)
      (G1 := fun ε s => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε) hL hε₀ h1 hG1c hFc hmin'
  · exact integral_second_nonneg
      (F := fun ε s => weightedLengthIntegrand ρ (c s) (X s) (deriv c s) (deriv X s) ε)
      (G1 := fun ε s => weightedLengthFirstVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε)
      (G2 := fun ε s => weightedLengthSecondVariation ρ (c s) (X s) (deriv c s) (deriv X s) ε) hL hε₀ h1 h2 hG2c hFc hmin'

theorem weightedLength_firstVariation_eq_zero_and_secondVariation_nonneg
    {W : Set V} (hW : IsOpen W) {ρ : V → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ W) {c X : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContDiff ℝ 1 c) (hX : ContDiff ℝ 1 X)
    (hcW : ∀ s ∈ Icc 0 L, c s ∈ W) (hreg : ∀ s ∈ Icc 0 L, deriv c s ≠ 0)
    (hX0 : X 0 = 0) (hXL : X L = 0)
    (hmin : ∀ η : ℝ → V, ContDiff ℝ 1 η → (∀ s ∈ Icc 0 L, η s ∈ W) → η 0 = c 0 → η L = c L →
      ∫ s in (0 : ℝ)..L, ρ (c s) * ‖deriv c s‖ ≤ ∫ s in (0 : ℝ)..L, ρ (η s) * ‖deriv η s‖) :
    (∫ s in (0 : ℝ)..L, (fderiv ℝ ρ (c s) (X s) * ‖deriv c s‖ +
        ρ (c s) * (inner ℝ (deriv c s) (deriv X s) / ‖deriv c s‖))) = 0 ∧
    0 ≤ ∫ s in (0 : ℝ)..L, (fderiv ℝ (fderiv ℝ ρ) (c s) (X s) (X s) * ‖deriv c s‖ +
        2 * fderiv ℝ ρ (c s) (X s) * (inner ℝ (deriv c s) (deriv X s) / ‖deriv c s‖) +
        ρ (c s) * ((‖deriv X s‖ ^ 2 - (inner ℝ (deriv c s) (deriv X s) / ‖deriv c s‖) ^ 2) /
          ‖deriv c s‖)) := by
  obtain ⟨-, -, h1, h2⟩ :=
    weightedLength_variation hW hρ hL hc hX hcW hreg hX0 hXL hmin
  simpa only [weightedLengthFirstVariation, weightedLengthSecondVariation, zero_smul, add_zero]
    using And.intro h1 h2

end DifferentialGeometry.Analysis
