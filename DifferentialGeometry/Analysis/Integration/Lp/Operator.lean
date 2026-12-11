module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section

set_option autoImplicit false

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

open Filter Set
open scoped _root_.Topology

theorem aestronglyMeasurable_apply_of_ae_continuous
    {α β γ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ] {μ : Measure α}
    {F : α → β → γ} (hF : ∀ y, AEStronglyMeasurable (fun a => F a y) μ)
    (hcont : ∀ᵐ a ∂μ, Continuous (F a)) {f : α → β} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a => F a (f a)) μ := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hα =>
    let := hα
    exact StronglyMeasurable.of_subsingleton_dom.aestronglyMeasurable
  | inr hα =>
    let : Nonempty β := ⟨f (Classical.choice hα)⟩
    have hs (s : SimpleFunc α β) : AEStronglyMeasurable (fun a => F a (s a)) μ := by
      induction s with
      | const y => exact hF y
      | @pcw s t A hA hs ht =>
        have hh := AEStronglyMeasurable.piecewise hA.nullMeasurableSet hs.restrict ht.restrict
        simpa only [SimpleFunc.coe_piecewise, Set.apply_piecewise] using hh
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (fun n => hs (hf.stronglyMeasurable_mk.approx n))
    filter_upwards [hf.ae_eq_mk, hcont] with a ha hca
    rw [ha]
    exact (hca.tendsto _).comp (hf.stronglyMeasurable_mk.tendsto_approx a)

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {μ : Measure α} {p : ℝ≥0∞}

theorem MemLp.clm_apply_of_bound {f : α → E} (hf : MemLp f p μ)
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    {C : ℝ} (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) :
    MemLp (fun a => A a (f a)) p μ := by
  have hm := aestronglyMeasurable_apply_of_ae_continuous hA
    (Filter.Eventually.of_forall (fun a => (A a).continuous)) hf.aestronglyMeasurable
  apply MemLp.of_le_mul (c := C) hf hm
  filter_upwards [hC] with a ha
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

variable [Fact (1 ≤ p)]

noncomputable def Lp.multiplicationOperator
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) :
    Lp E p μ →L[𝕜] Lp F p μ := by
  let M : Lp E p μ → Lp F p μ := fun f =>
    ((Lp.memLp f).clm_apply_of_bound A hA hC).toLp (fun a => A a (f a))
  have hM (f : Lp E p μ) : M f =ᵐ[μ] fun a => A a (f a) :=
    ((Lp.memLp f).clm_apply_of_bound A hA hC).coeFn_toLp
  let L : Lp E p μ →ₗ[𝕜] Lp F p μ := {
    toFun := M
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hM (f + g), hM f, hM g, Lp.coeFn_add f g, Lp.coeFn_add (M f) (M g)]
        with a hfg hf hg hfgin hfgout
      rw [hfg, hfgout, hfgin]
      simp only [Pi.add_apply]
      rw [hf, hg, map_add]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [hM (c • f), hM f, Lp.coeFn_smul c f, Lp.coeFn_smul c (M f)]
        with a hcf hf hcfin hcfout
      simp only [RingHom.id_apply]
      rw [hcf, hcfout, hcfin]
      simp only [Pi.smul_apply]
      rw [hf, map_smul] }
  apply L.mkContinuous (C : ℝ)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM f, hC] with a hfa ha
  change ‖M f a‖ ≤ _
  rw [hfa]
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem Lp.multiplicationOperator_apply_ae
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) (f : Lp E p μ) :
    Lp.multiplicationOperator A hA C hC f =ᵐ[μ] fun a => A a (f a) :=
  ((Lp.memLp f).clm_apply_of_bound A hA hC).coeFn_toLp

theorem Lp.multiplicationOperator_norm_le
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) :
    ‖Lp.multiplicationOperator (p := p) A hA C hC‖ ≤ (C : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.multiplicationOperator_apply_ae A hA C hC f, hC] with a hfa ha
  rw [hfa]
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem Lp.multiplicationOperator_sub
    (A B : α → E →L[𝕜] F)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (CA CB C : ℝ≥0)
    (hCA : ∀ᵐ a ∂μ, ‖A a‖ ≤ (CA : ℝ))
    (hCB : ∀ᵐ a ∂μ, ‖B a‖ ≤ (CB : ℝ))
    (hC : ∀ᵐ a ∂μ, ‖A a - B a‖ ≤ (C : ℝ)) :
    Lp.multiplicationOperator (p := p) A (fun v => hA.apply_continuousLinearMap v) CA hCA -
      Lp.multiplicationOperator (p := p) B (fun v => hB.apply_continuousLinearMap v) CB hCB =
        Lp.multiplicationOperator (p := p) (fun a => A a - B a)
          (fun v => (hA.sub hB).apply_continuousLinearMap v) C hC := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_apply_ae (p := p) A
      (fun v => hA.apply_continuousLinearMap v) CA hCA f,
    Lp.multiplicationOperator_apply_ae (p := p) B
      (fun v => hB.apply_continuousLinearMap v) CB hCB f,
    Lp.multiplicationOperator_apply_ae (p := p) (fun a => A a - B a)
      (fun v => (hA.sub hB).apply_continuousLinearMap v) C hC f,
    Lp.coeFn_sub
      (Lp.multiplicationOperator (p := p) A
        (fun v => hA.apply_continuousLinearMap v) CA hCA f)
      (Lp.multiplicationOperator (p := p) B
        (fun v => hB.apply_continuousLinearMap v) CB hCB f)]
    with a hA' hB' hAB' hsub
  rw [sub_apply]
  rw [hsub, Pi.sub_apply, hA', hB', hAB']
  rfl

theorem Lp.multiplicationOperator_congr
    {A B : α → E →L[𝕜] F}
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (hB : ∀ v, AEStronglyMeasurable (fun a => B a v) μ)
    {C D : ℝ≥0} (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ))
    (hD : ∀ᵐ a ∂μ, ‖B a‖ ≤ (D : ℝ)) (hAB : A =ᵐ[μ] B) :
    Lp.multiplicationOperator (p := p) A hA C hC =
      Lp.multiplicationOperator B hB D hD := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_apply_ae A hA C hC f,
    Lp.multiplicationOperator_apply_ae B hB D hD f, hAB] with a ha hb hab
  rw [ha, hb, hab]

theorem Lp.multiplicationOperator_const (A : E →L[𝕜] F) :
    Lp.multiplicationOperator (μ := μ) (p := p) (fun _ => A)
      (fun _ => aestronglyMeasurable_const) ‖A‖₊ (Filter.Eventually.of_forall (fun _ => le_rfl)) =
        A.compLpL p μ := by
  ext1 f
  apply Lp.ext
  exact (Lp.multiplicationOperator_apply_ae (fun _ => A)
    (fun _ => aestronglyMeasurable_const) ‖A‖₊
      (Filter.Eventually.of_forall (fun _ => le_rfl)) f).trans (A.coeFn_compLpL f).symm

end MeasureTheory


namespace DifferentialGeometry.Analysis.Integration.Lp

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem multiplicationOperator_weak_tendsto
    (A : ℕ → α → E →L[ℝ] F) (A_lim : α → E →L[ℝ] F)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hA_lim : AEStronglyMeasurable A_lim μ)
    (C : ℕ → ℝ≥0) (C_lim : ℝ≥0)
    (hC : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ (C n : ℝ))
    (hC_lim : ∀ᵐ t ∂μ, ‖A_lim t‖ ≤ (C_lim : ℝ))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ, ‖A n t - A_lim t‖ ≤ δ)
    (u : ℕ → MeasureTheory.Lp E 2 μ) (u_lim : MeasureTheory.Lp E 2 μ)
    (hu : ∀ z, Tendsto (fun n => inner ℝ (u n) z) atTop
      (𝓝 (inner ℝ u_lim z))) :
    ∀ z, Tendsto
      (fun n => inner ℝ
        (MeasureTheory.Lp.multiplicationOperator (A n)
          (fun v => (hA n).apply_continuousLinearMap v) (C n) (hC n) (u n)) z)
      atTop
      (𝓝 (inner ℝ
        (MeasureTheory.Lp.multiplicationOperator A_lim
          (fun v => hA_lim.apply_continuousLinearMap v) C_lim hC_lim u_lim) z)) := by
  let L : MeasureTheory.Lp E 2 μ →L[ℝ] MeasureTheory.Lp F 2 μ :=
    MeasureTheory.Lp.multiplicationOperator A_lim
      (fun v => hA_lim.apply_continuousLinearMap v) C_lim hC_lim
  let Ln : ℕ → MeasureTheory.Lp E 2 μ →L[ℝ] MeasureTheory.Lp F 2 μ :=
    fun n => MeasureTheory.Lp.multiplicationOperator (A n)
      (fun v => (hA n).apply_continuousLinearMap v) (C n) (hC n)
  obtain ⟨D, huD⟩ := banach_steinhaus (g := fun n => innerSL ℝ (u n)) fun z => by
    simpa only [innerSL_apply_apply, forall_mem_range] using
      (isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto
          (fun n => inner ℝ (u n) z) (hu z)))
  have hu_norm (n : ℕ) : ‖u n‖ ≤ D := by
    simpa only [innerSL_apply_norm] using huD n
  have hD : 0 ≤ D := (norm_nonneg (u 0)).trans (hu_norm 0)
  have herr_norm : Tendsto (fun n => ‖(Ln n - L) (u n)‖) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    let δ : ℝ := e / (D + 1)
    have hden : 0 < D + 1 := by linarith
    have hδ : 0 < δ := div_pos he hden
    let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
    filter_upwards [hconv δ hδ] with n hn
    have hop : ‖Ln n - L‖ ≤ δ := by
      rw [show Ln n - L = MeasureTheory.Lp.multiplicationOperator
        (fun t => A n t - A_lim t)
        (fun v => ((hA n).sub hA_lim).apply_continuousLinearMap v)
        δnn hn by
          simpa only [Ln, L] using
            MeasureTheory.Lp.multiplicationOperator_sub (A n) A_lim
              (hA n) hA_lim (C n) C_lim δnn (hC n) hC_lim hn]
      exact MeasureTheory.Lp.multiplicationOperator_norm_le _ _ δnn hn
    have hmul : δ * D < e := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    have hnorm : ‖(Ln n - L) (u n)‖ < e :=
      ((Ln n - L).le_opNorm (u n)).trans_lt
        ((mul_le_mul hop (hu_norm n) (norm_nonneg _) hδ.le).trans_lt hmul)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hnorm
  have herr : Tendsto (fun n => (Ln n - L) (u n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 herr_norm
  intro z
  have herr_inner : Tendsto (fun n => inner ℝ ((Ln n - L) (u n)) z) atTop
      (nhds 0) := by
    simpa only [inner_zero_left] using herr.inner tendsto_const_nhds
  have hfixed : Tendsto (fun n => inner ℝ (L (u n)) z) atTop
      (nhds (inner ℝ (L u_lim) z)) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right] using hu (L.adjoint z)
  simpa only [Ln, L, sub_apply, inner_sub_left,
    sub_add_cancel, zero_add] using
    herr_inner.add hfixed

end DifferentialGeometry.Analysis.Integration.Lp
