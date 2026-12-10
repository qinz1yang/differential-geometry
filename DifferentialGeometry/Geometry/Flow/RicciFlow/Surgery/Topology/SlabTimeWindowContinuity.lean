module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DerivativeBoundExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSlabCapBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPointPicking
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private theorem exists_forall_abs_sub_lt_of_continuousOn {f : ℝ × P.Carrier → ℝ}
    (hf : ContinuousOn f (Ico a s ×ˢ univ)) {t₀ ζ : ℝ} (ht₀ : t₀ ∈ Ico a s) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico a s, |t - t₀| < δ → ∀ x : P.Carrier,
      |f (t, x) - f (t₀, x)| < ζ := by
  let τ₀ : Ico a s := ⟨t₀, ht₀⟩
  let g : Ico a s × P.Carrier → ℝ := fun z => f (z.1.1, z.2)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun z => ⟨z.1.2, mem_univ _⟩
  have hP : ∀ y ∈ (univ : Set P.Carrier),
      ∀ᶠ z : Ico a s × P.Carrier in 𝓝 (τ₀, y), |g (z.1, z.2) - g (τ₀, z.2)| < ζ := by
    intro y _
    have h1 : ∀ᶠ z : Ico a s × P.Carrier in 𝓝 (τ₀, y), g z ∈ Metric.ball (g (τ₀, y)) (ζ / 2) :=
      hg.continuousAt.eventually (Metric.ball_mem_nhds (g (τ₀, y)) (half_pos hζ))
    have hc : Continuous fun z : Ico a s × P.Carrier => g (τ₀, z.2) :=
      hg.comp ((continuous_const : Continuous fun _ : Ico a s × P.Carrier => τ₀).prodMk
        continuous_snd)
    have h2 : ∀ᶠ z : Ico a s × P.Carrier in 𝓝 (τ₀, y),
        g (τ₀, z.2) ∈ Metric.ball (g (τ₀, y)) (ζ / 2) :=
      (hc.continuousAt (x := (τ₀, y))).eventually (Metric.ball_mem_nhds _ (half_pos hζ))
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Metric.mem_ball, Real.dist_eq] at hz1 hz2
    rw [abs_sub_lt_iff] at hz1 hz2 ⊢
    constructor <;> linarith
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => |g (t, x) - g (τ₀, x)| < ζ) hP)
  refine ⟨δ, hδ, fun t ht htd x => ?_⟩
  exact hball (y := ⟨t, ht⟩) (by rw [Subtype.dist_eq, Real.dist_eq]; exact htd) x (mem_univ x)

theorem exists_forall_Icc_scalar_riemannNorm_metric_close {t₀ ζ : ℝ} (ht₀ : t₀ ∈ Ico a s)
    (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ t₀ + δ < s ∧
      ∀ t ∈ Icc (max a (t₀ - δ)) (t₀ + δ), ∀ t' ∈ Icc (max a (t₀ - δ)) (t₀ + δ),
        ∀ x : P.Carrier,
          |G.flow.scalar t x - G.flow.scalar t' x| ≤ ζ ∧
          |G.riemannNorm t x - G.riemannNorm t' x| ≤ ζ ∧
          ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            (G.flow.metric t).inner x v v ≤ (1 + ζ) * (G.flow.metric t').inner x v v := by
  have hsc : ContinuousOn (fun z : ℝ × P.Carrier => G.flow.scalar z.1 z.2) (Ico a s ×ˢ univ) :=
    G.equation.scalarCont
  have hrn : ContinuousOn (fun z : ℝ × P.Carrier => G.riemannNorm z.1 z.2) (Ico a s ×ˢ univ) :=
    G.continuousOn_riemannNorm
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_abs_sub_lt_of_continuousOn hsc ht₀ (half_pos hζ)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_abs_sub_lt_of_continuousOn hrn ht₀ (half_pos hζ)
  have hb : (t₀ + s) / 2 < s := by linarith only [ht₀.2]
  obtain ⟨K, hK⟩ := G.exists_forall_Icc_riemannNorm_le hb
  set K' : ℝ := max K 0 with hK'def
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set L : ℝ := Real.log (1 + ζ) with hLdef
  have hL : 0 < L := Real.log_pos (by linarith only [hζ])
  have hs : 0 < s - t₀ := sub_pos.mpr ht₀.2
  set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min ((s - t₀) / 2) (L / (36 * (K' + 1))))
    with hδdef
  have hδa : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ (s - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ L / (36 * (K' + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
    (lt_min (half_pos hs) (div_pos hL (by positivity)))
  refine ⟨δ, hδ, by linarith only [hδc, ht₀.2], fun t ht t' ht' x => ?_⟩
  have hmem : ∀ r ∈ Icc (max a (t₀ - δ)) (t₀ + δ), r ∈ Ico a s ∧ |r - t₀| < δ₁ ∧
      |r - t₀| < δ₂ ∧ r ∈ Icc a ((t₀ + s) / 2) := by
    intro r hr
    have hra : a ≤ r := (le_max_left _ _).trans hr.1
    have hrl : t₀ - δ ≤ r := (le_max_right _ _).trans hr.1
    have habs : |r - t₀| ≤ δ :=
      abs_sub_le_iff.mpr ⟨by linarith only [hr.2], by linarith only [hrl]⟩
    exact ⟨⟨hra, by linarith only [hr.2, hδc, ht₀.2]⟩,
      by linarith only [habs, hδa, hδ₁], by linarith only [habs, hδb, hδ₂],
      ⟨hra, by linarith only [hr.2, hδc]⟩⟩
  obtain ⟨hti, ht1, ht2, htK⟩ := hmem t ht
  obtain ⟨hti', ht1', ht2', htK'⟩ := hmem t' ht'
  refine ⟨?_, ?_, fun v => ?_⟩
  · have e := h₁ t hti ht1 x
    have e' := h₁ t' hti' ht1' x
    simp only at e e'
    rw [abs_sub_lt_iff] at e e'
    rw [abs_le]
    constructor <;> linarith only [e.1, e.2, e'.1, e'.2]
  · have e := h₂ t hti ht2 x
    have e' := h₂ t' hti' ht2' x
    simp only at e e'
    rw [abs_sub_lt_iff] at e e'
    rw [abs_le]
    constructor <;> linarith only [e.1, e.2, e'.1, e'.2]
  · have hRm : ∀ r ∈ Icc (max a (t₀ - δ)) (t₀ + δ),
        normSq0S (G.flow.metric r) x 4 (G.flow.rm04 r x) ≤ K' ^ 2 := by
      intro r hr
      have hle : G.riemannNorm r x ≤ K' := (hK r (hmem r hr).2.2.2 x).trans (le_max_left _ _)
      have hsq := Real.sq_sqrt (normSq0S_nonneg (G.flow.metric r) x 4
        (G.flow.rm04 r x))
      have hn : 0 ≤ G.riemannNorm r x := Real.sqrt_nonneg _
      rw [riemannNorm] at hle hn
      nlinarith only [hsq, hle, hn, hK'0]
    have hcmp := (RicciFlow.metric_inner_exp_bounds_of_curvature_bound G.flow G.equation
      (a := max a (t₀ - δ)) (b := t₀ + δ) (C := K' ^ 2)
      (fun r hr => (hmem r hr).1)
      (fun r hr => ⟨(le_max_left _ _).trans_lt hr.1,
        by linarith only [hr.2, hδc, ht₀.2]⟩) x hRm ht ht' v).2
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
    rw [hdim, Real.sqrt_sq hK'0] at hcmp
    have habs : |t - t'| ≤ 2 * δ := by
      have h1 := (le_max_right a (t₀ - δ)).trans ht.1
      have h2 := (le_max_right a (t₀ - δ)).trans ht'.1
      exact abs_sub_le_iff.mpr
        ⟨by linarith only [ht.2, h2], by linarith only [ht'.2, h1]⟩
    have hKδ : 36 * (K' + 1) * δ ≤ L := by
      rw [le_div_iff₀ (by positivity)] at hδd
      linarith only [hδd]
    have hexp : 2 * (3 : ℝ) ^ 2 * K' * |t - t'| ≤ L := by
      have := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 18 * K')
      nlinarith only [this, hKδ, hδ]
    have hL1 : Real.exp L = 1 + ζ := Real.exp_log (by linarith only [hζ])
    calc (G.flow.metric t).inner x v v
        ≤ Real.exp (2 * (3 : ℝ) ^ 2 * K' * |t - t'|) * (G.flow.metric t').inner x v v :=
          hcmp
      _ ≤ Real.exp L * (G.flow.metric t').inner x v v :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp)
            (metric_inner_self_nonneg (G.flow.metric t') x v)
      _ = (1 + ζ) * (G.flow.metric t').inner x v v := by rw [hL1]

theorem exists_sliver_data {Ctime Cgrad : ℝ≥0} {q t₀ ζ : ℝ} (hCt : 0 < Ctime) (hCg : 0 < Cgrad)
    (hq : 0 < q) (hζ : 0 < ζ) (ht₀ : t₀ ∈ Ioo a s)
    (hder : G.DerivativeBoundBefore Ctime q t₀) (hgrad : G.GradientBoundBefore Cgrad q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧
      G.DerivativeBoundBefore (2 * Ctime) (2 * q) (t₀ + η) ∧
      G.GradientBoundBefore (2 * Cgrad) (2 * q) (t₀ + η) ∧
      ∀ t ∈ Icc t₀ (t₀ + η), ∀ x : P.Carrier,
        G.flow.scalar t x * η ≤ ζ ∧
        |G.flow.scalar t x - G.flow.scalar t₀ x| ≤ ζ ∧
        |G.riemannNorm t x - G.riemannNorm t₀ x| ≤ ζ ∧
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (G.flow.metric t).inner x v v ≤ Real.exp 1 * (G.flow.metric t₀).inner x v v ∧
          (G.flow.metric t₀).inner x v v ≤ Real.exp 1 * (G.flow.metric t).inner x v v := by
  have ht₀' : t₀ ∈ Ico a s := ⟨ht₀.1.le, ht₀.2⟩
  obtain ⟨η₁, hη₁, -, h₁⟩ := G.exists_derivative_gradientBoundBefore_extend hCt hCg hq ht₀ hder hgrad
  obtain ⟨K, hK⟩ := G.exists_forall_Icc_riemannNorm_le ht₀.2
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  obtain ⟨η₂, hη₂, -, -, h₂⟩ := G.exists_sliver_forward_comparison hK1 hζ ht₀'
    fun x => (hK t₀ ⟨ht₀.1.le, le_rfl⟩ x).trans (le_max_left _ _)
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  obtain ⟨δ, hδ, hs₃, h₃⟩ := G.exists_forall_Icc_scalar_riemannNorm_metric_close ht₀'
    (lt_min hζ he)
  set ζ' : ℝ := min ζ (Real.exp 1 - 1) with hζ'def
  have hζ'ζ : ζ' ≤ ζ := min_le_left _ _
  have hζ'e : 1 + ζ' ≤ Real.exp 1 := by linarith [min_le_right ζ (Real.exp 1 - 1)]
  set η : ℝ := min (η₁ / 2) (min η₂ δ) with hηdef
  have hηa : η ≤ η₁ / 2 := min_le_left _ _
  have hηb : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hη : 0 < η := lt_min (half_pos hη₁) (lt_min hη₂ hδ)
  have hlt : t₀ + η < t₀ + η₁ := by linarith
  refine ⟨η, hη, by linarith, (h₁ _ hlt).1, (h₁ _ hlt).2, fun t ht x => ?_⟩
  have hw : ∀ r ∈ Icc t₀ (t₀ + η), r ∈ Icc (max a (t₀ - δ)) (t₀ + δ) := fun r hr =>
    ⟨max_le (ht₀.1.le.trans hr.1) (by linarith [hr.1]), by linarith [hr.2]⟩
  have hmt := hw t ht
  have hm₀ := hw t₀ ⟨le_rfl, by linarith⟩
  obtain ⟨hR, hRm, -⟩ := h₃ t hmt t₀ hm₀ x
  refine ⟨?_, hR.trans hζ'ζ, hRm.trans hζ'ζ, fun v => ⟨?_, ?_⟩⟩
  · have hs := ((h₂ t ⟨ht.1, ht.2.trans (by linarith)⟩).2.1 x).2
    rcases le_or_gt (G.flow.scalar t x) 0 with hneg | hpos
    · nlinarith
    · exact (mul_le_mul_of_nonneg_left hηb hpos.le).trans hs
  · exact ((h₃ t hmt t₀ hm₀ x).2.2 v).trans (mul_le_mul_of_nonneg_right hζ'e
      (metric_inner_self_nonneg (G.flow.metric t₀) x v))
  · exact ((h₃ t₀ hm₀ t hmt x).2.2 v).trans (mul_le_mul_of_nonneg_right hζ'e
      (metric_inner_self_nonneg (G.flow.metric t) x v))

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
