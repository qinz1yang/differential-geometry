module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Approximation.EuclideanProductScale
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleComposition

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

def rawScaleQuality (δ C : ℝ) : ℝ :=
  min (δ / 12) (1 / (2 * (C + 2 * δ⁻¹ + 2)))

theorem rawScaleQuality_pos {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    0 < rawScaleQuality δ C := by
  unfold rawScaleQuality
  positivity

theorem rawScaleQuality_budgets {δ C ε c : ℝ} (hδ : 0 < δ) (hδone : δ < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεq : ε ≤ rawScaleQuality δ C)
    (hc : (1 / 2 : ℝ) ≤ c) (hc2 : c ≤ 2) :
    3 * c * ε ≤ δ ∧ C + δ⁻¹ / c + 2 * ε ≤ ε⁻¹ := by
  have hc0 : 0 < c := by linarith
  have heδ : ε ≤ δ / 12 := hεq.trans (min_le_left _ _)
  have hD : 0 < 2 * (C + 2 * δ⁻¹ + 2) := by positivity
  have heD : ε ≤ 1 / (2 * (C + 2 * δ⁻¹ + 2)) :=
    hεq.trans (min_le_right _ _)
  have hinv : 2 * (C + 2 * δ⁻¹ + 2) ≤ ε⁻¹ := by
    have hm : ε * (2 * (C + 2 * δ⁻¹ + 2)) ≤ 1 := (le_div_iff₀ hD).mp heD
    have hh : 2 * (C + 2 * δ⁻¹ + 2) ≤ 1 / ε :=
      (le_div_iff₀ hε).mpr (by nlinarith only [hm])
    simpa only [one_div] using hh
  have hci : δ⁻¹ / c ≤ 2 * δ⁻¹ := by
    apply (div_le_iff₀ hc0).mpr
    nlinarith [inv_pos.mpr hδ]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hc2 hε.le]
  · have he1 : ε ≤ 1 := by linarith
    linarith [inv_pos.mpr hδ]

theorem exists_uniform_rescaled_raw_splitting {δ C : ℝ}
    (hδ : 0 < δ) (hδone : δ < 1) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {X : Type u} {A : Type v} [mX : MetricSpace X] [mA : MetricSpace A]
        (k : ℕ) (p : X) (q : A) (a : X) {ε c : ℝ},
        (1 / 2 : ℝ) ≤ c → c ≤ 2 → dist a p ≤ C → ε ≤ η →
        ∀ f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), q)) ε,
        ∃ hc : 0 < c,
        ∃ F : @KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
          (mX.rescale c hc) (MetricSpace.scaledProduct inferInstance mA c hc)
          a (WithLp.toLp 2 (0, (f.toFun a).snd)) δ,
          ∀ x, @KleinerLottApproximation.KleinerLottApprox.toFun X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
            (mX.rescale c hc) (MetricSpace.scaledProduct inferInstance mA c hc)
            a (WithLp.toLp 2 (0, (f.toFun a).snd)) δ F x = WithLp.toLp 2
              (c • ((f.toFun x).fst - (f.toFun a).fst), (f.toFun x).snd) := by
  refine ⟨rawScaleQuality δ C, rawScaleQuality_pos hδ hC, ?_⟩
  intro X A mX mA k p q a ε c hc hc2 ha hε f
  have hc0 : 0 < c := by linarith
  obtain ⟨hbudget, hdomain⟩ := rawScaleQuality_budgets hδ hδone hC f.error_pos hε hc hc2
  let F := f.recenterRescaleNormedProduct a hc0 hbudget hδone
    (by linarith only [ha, hdomain])
  exact ⟨hc0, F, fun x => f.recenterRescaleNormedProduct_apply a hc0 hbudget hδone
    (by linarith only [ha, hdomain]) x⟩

theorem exists_reference_scaled_raw_splitting {X : Type u} {A : Type v}
    [mX : MetricSpace X] [mA : MetricSpace A] {k : ℕ} {p : X} {q : A}
    {ε δ c : ℝ} (hc : 0 < c)
    (f : @KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
      (mX.rescale c⁻¹ (inv_pos.mpr hc)) inferInstance p (WithLp.toLp 2 (0, q)) ε)
    (a : X) (hcmin : (1 / 2 : ℝ) ≤ c) (hcmax : c ≤ 2) (hδ : 0 < δ) (hδone : δ < 1)
    (C : ℝ) (hC : 0 ≤ C) (ha : dist a p ≤ C) (hε : ε ≤ rawScaleQuality δ (2 * C)) :
    let raw := @KleinerLottApproximation.KleinerLottApprox.toFun X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
      (mX.rescale c⁻¹ (inv_pos.mpr hc)) inferInstance p (WithLp.toLp 2 (0, q)) ε f
    ∃ F : @KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
      mX (MetricSpace.scaledProduct inferInstance mA c hc)
      a (WithLp.toLp 2 (0, (raw a).snd)) δ,
      ∀ x, @KleinerLottApproximation.KleinerLottApprox.toFun X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
        mX (MetricSpace.scaledProduct inferInstance mA c hc)
        a (WithLp.toLp 2 (0, (raw a).snd)) δ F x =
          WithLp.toLp 2 (c • ((raw x).fst - (raw a).fst), (raw x).snd) := by
  have hci : c⁻¹ ≤ 2 := by
    have hdiv : 1 / c ≤ 2 := (div_le_iff₀ hc).mpr (by linarith)
    simpa only [one_div] using hdiv
  have haold : @dist X (mX.rescale c⁻¹ (inv_pos.mpr hc)).toDist a p ≤ 2 * C := by
    rw [MetricSpace.rescale_dist]
    calc
      c⁻¹ * dist a p ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left ha (inv_pos.mpr hc).le
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right hci hC
  have hsource : (mX.rescale c⁻¹ (inv_pos.mpr hc)).rescale c hc = mX := by
    rw [MetricSpace.rescale_mul]
    simp only [mul_inv_cancel₀ hc.ne', MetricSpace.rescale_one]
  let ownSourceMetric : MetricSpace X := mX.rescale c⁻¹ (inv_pos.mpr hc)
  obtain ⟨hbudget, hdomain⟩ := rawScaleQuality_budgets hδ hδone
    (by positivity : 0 ≤ 2 * C) f.error_pos hε hcmin hcmax
  let F := f.recenterRescaleNormedProduct a hc hbudget hδone
    (by linarith only [haold, hdomain])
  have hF := f.recenterRescaleNormedProduct_apply a hc hbudget hδone
    (by linarith only [haold, hdomain])
  have hresult : ∃ G : @KleinerLottApproximation.KleinerLottApprox X
      (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
      ((mX.rescale c⁻¹ (inv_pos.mpr hc)).rescale c hc)
      (MetricSpace.scaledProduct inferInstance mA c hc)
      a (WithLp.toLp 2 (0, (f.toFun a).snd)) δ,
      ∀ x, @KleinerLottApproximation.KleinerLottApprox.toFun X (WithLp 2 (EuclideanSpace ℝ (Fin k) × A))
        ((mX.rescale c⁻¹ (inv_pos.mpr hc)).rescale c hc)
        (MetricSpace.scaledProduct inferInstance mA c hc)
        a (WithLp.toLp 2 (0, (f.toFun a).snd)) δ G x =
          WithLp.toLp 2 (c • ((f.toFun x).fst - (f.toFun a).fst), (f.toFun x).snd) :=
    ⟨F, hF⟩
  rw [hsource] at hresult
  exact hresult

end DifferentialGeometry.Geometry.Metric.Approximation
