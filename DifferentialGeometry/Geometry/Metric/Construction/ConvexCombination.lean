import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set ContinuousLinearMap Bornology
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Geometry

private def convexCombForm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  χ x • g₁.inner x + (1 - χ x) • g₂.inner x

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_apply (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  simp [convexCombForm, add_apply, smul_apply]

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_symm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w = convexCombForm (I := I) g₁ g₂ χ x w v := by
  rw [convexCombForm_apply, convexCombForm_apply, g₁.symm x v w, g₂.symm x v w]

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_pos (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < convexCombForm (I := I) g₁ g₂ χ x v v := by
  rw [convexCombForm_apply]
  simp only [smul_eq_mul]
  have h1 := g₁.pos x v hv
  have h2 := g₂.pos x v hv
  have ha : 0 ≤ χ x := (hχ01 x).1
  have hb : 0 ≤ 1 - χ x := by linarith [(hχ01 x).2]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · have hb1 : 0 < χ x * g₁.inner x v v := mul_pos ha' h1
    have hb2 : 0 ≤ (1 - χ x) * g₂.inner x v v := mul_nonneg hb h2.le
    positivity
  · rw [← ha']
    have hb1 : (1 : ℝ) - 0 = 1 := by ring
    rw [hb1]
    simpa using h2

private lemma frameVec_contMDiffAt (x₀ : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (frameVec (I := I) x₀ i y)) x := by
  set e := trivializationAt E (TangentSpace I) x₀ with he
  set b := Module.finBasis ℝ E with hb
  have hfr : frameVec (I := I) x₀ i =ᶠ[𝓝 x] e.localFrame b i := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e.symmL ℝ y) (b i) = e.localFrame b i y
    rw [Bundle.Trivialization.localFrame, dite_eq_left hy]
    rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    exact e.symmL_apply hy (b i)
  refine (contMDiffAt_localFrame_of_mem (I := I) (n := (∞ : WithTop ℕ∞)) (e := e) (b := b)
    (i := i) hx).congr_of_eventuallyEq ?_
  exact hfr.mono (fun y hy => congrArg (TotalSpace.mk' E y) hy)

private lemma convexCombForm_coeff_contMDiffOn (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hrw : (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      = (fun x => χ x * g₁.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)
          + (1 - χ x) * g₂.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)) := by
    funext x
    rw [convexCombForm_apply]
    simp [smul_eq_mul]
  rw [hrw]
  intro x hx
  have hfri := frameVec_contMDiffAt (I := I) x₀ i hx
  have hfrj := frameVec_contMDiffAt (I := I) x₀ j hx
  have hg1 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₁.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₁ hfri hfrj le_rfl
  have hg2 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₂.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₂ hfri hfrj le_rfl
  have hχx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ x := hχ x
  have hχ1x : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : M => 1 - χ y) x :=
    contMDiffAt_const.sub hχx
  exact ((hχx.mul hg1).add (hχ1x.mul hg2)).contMDiffWithinAt

end Geometry

open Geometry

noncomputable def SmoothRiemannianMetric.convexComb
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    SmoothRiemannianMetric I M :=
  (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
    (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
    (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
    (fun x₀ i j => convexCombForm_coeff_contMDiffOn (I := I) g₁ g₂ χ hχ x₀ i j)).choose

@[simp] theorem convexComb_inner
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v w : TangentSpace I x) :
    (g₁.convexComb g₂ χ hχ hχ01).inner x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  rw [show (g₁.convexComb g₂ χ hχ hχ01).inner x v w
        = convexCombForm (I := I) g₁ g₂ χ x v w from
      (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
        (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
        (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
        (fun x₀ i j => convexCombForm_coeff_contMDiffOn
          (I := I) g₁ g₂ χ hχ x₀ i j)).choose_spec x v w]
  exact convexCombForm_apply (I := I) g₁ g₂ χ x v w

theorem SmoothRiemannianMetric.convexComb_inner_sub_le
    (g₀ g₁ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * g₁.inner x v v)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace I x) :
    |(g₀.convexComb g₁ (fun _ => t) contMDiff_const (fun _ => ht)).inner x v v -
        (g₀.convexComb g₁ (fun _ => s) contMDiff_const (fun _ => hs)).inner x v v| ≤
      |t - s| * (Λ * (Λ - 1)) *
        (g₀.convexComb g₁ (fun _ => s) contMDiff_const (fun _ => hs)).inner x v v := by
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  rw [convexComb_inner, convexComb_inner]
  simp only [smul_eq_mul]
  set a := g₀.inner x v v with ha_def
  set b := g₁.inner x v v with hb_def
  have hb0 : 0 ≤ b := metric_inner_self_nonneg (I := I) (M := M) g₁ x v
  have ha0 : 0 ≤ a := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  obtain ⟨hlo, hhi⟩ := hcomp x v
  have hlo' : b ≤ Λ * a := by
    have h := mul_le_mul_of_nonneg_left hlo hΛ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul] at h
  have hab : |a - b| ≤ (Λ - 1) * b := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rcases le_total Λ 2 with hle | hge
      · have hp2 : (0 : ℝ) ≤ (2 - Λ) * (Λ * a - b) :=
          mul_nonneg (by linarith) (by linarith [hlo'])
        nlinarith [mul_nonneg (sq_nonneg (Λ - 1)) ha0, hp2]
      · nlinarith [ha0, mul_nonneg (by linarith : (0 : ℝ) ≤ Λ - 2) hb0]
    · nlinarith [hhi, hb0]
  obtain ⟨hs0, hs1⟩ := hs
  have hgs : b ≤ Λ * (s * a + (1 - s) * b) := by
    have hsb : s * b ≤ s * (Λ * a) := mul_le_mul_of_nonneg_left hlo' hs0
    have hbb : b ≤ Λ * b := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Λ - 1) hb0]
    have h1sb : (1 - s) * b ≤ (1 - s) * (Λ * b) :=
      mul_le_mul_of_nonneg_left hbb (by linarith)
    nlinarith [hsb, h1sb]
  have hts : 0 ≤ |t - s| := abs_nonneg _
  have hΛ1 : (0 : ℝ) ≤ Λ - 1 := by linarith
  have hGdiff : t * a + (1 - t) * b - (s * a + (1 - s) * b) = (t - s) * (a - b) := by ring
  rw [hGdiff, abs_mul]
  calc |t - s| * |a - b|
      ≤ |t - s| * ((Λ - 1) * b) := mul_le_mul_of_nonneg_left hab hts
    _ ≤ |t - s| * ((Λ - 1) * (Λ * (s * a + (1 - s) * b))) := by
        refine mul_le_mul_of_nonneg_left ?_ hts
        exact mul_le_mul_of_nonneg_left hgs hΛ1
    _ = |t - s| * (Λ * (Λ - 1)) * (s * a + (1 - s) * b) := by ring

theorem convexComb_eq_left_on
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (V : Set M) (hV : ∀ x ∈ V, χ x = 1) (x : M) (hx : x ∈ V) (v w : TangentSpace I x) :
    (g₁.convexComb g₂ χ hχ hχ01).inner x v w = g₁.inner x v w := by
  rw [convexComb_inner, hV x hx]
  simp

end DifferentialGeometry
