module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
public import DifferentialGeometry.Geometry.Metric.VolumeDensity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace MeasureTheory

theorem tendsto_lintegral_of_local_uniform_and_tight
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [SigmaCompactSpace α]
    {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)]
    (mus : ∀ i, Measure (β i)) (fs : ∀ i, β i → ℝ≥0∞)
    (sets : ∀ i, Set α → Set (β i)) (mu : Measure α) (f : α → ℝ≥0∞)
    {b : ℝ≥0∞}
    (hlocal : ∀ K : Set α, IsCompact K →
      Tendsto (fun i => ∫⁻ y in sets i K, fs i y ∂mus i) atTop
        (𝓝 (∫⁻ x in K, f x ∂mu)))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in atTop,
        ∫⁻ y, fs i y ∂mus i ≤ ∫⁻ y in sets i K, fs i y ∂mus i + ε)
    (htotal : Tendsto (fun i => ∫⁻ y, fs i y ∂mus i) atTop (𝓝 b)) :
    ∫⁻ x, f x ∂mu = b := by
  apply le_antisymm
  · calc
      (∫⁻ x, f x ∂mu) = ∫⁻ x in ⋃ n, compactCovering α n, f x ∂mu := by
        rw [iUnion_compactCovering, setLIntegral_univ]
      _ = ⨆ n, ∫⁻ x in compactCovering α n, f x ∂mu :=
        setLIntegral_iUnion_of_directed f (fun m n => ⟨max m n,
          compactCovering_subset α (le_max_left _ _),
          compactCovering_subset α (le_max_right _ _)⟩)
      _ ≤ b := iSup_le fun n => by
        apply le_of_tendsto_of_tendsto (hlocal _ (isCompact_compactCovering α n)) htotal
        exact Eventually.of_forall fun i => setLIntegral_le_lintegral _ _
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨K, hK, htail⟩ := htight (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
    have hle : ∀ᶠ i in atTop,
        (∫⁻ y, fs i y ∂mus i) ≤
          (∫⁻ y in sets i K, fs i y ∂mus i) + (ε : ℝ≥0∞) := htail
    have hb_le := le_of_tendsto_of_tendsto htotal
      ((hlocal K hK).add tendsto_const_nhds) hle
    exact hb_le.trans (add_le_add (setLIntegral_le_lintegral _ _) le_rfl)

end MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

local instance metricConvergenceMeasurableM : MeasurableSpace M := borel M
local instance metricConvergenceBorelM : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem tendsto_integral_of_quadratic_close (k : ℕ → SmoothRiemannianMetric I M)
    (kInf : SmoothRiemannianMetric I M)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x (v : TangentSpace I x),
      |(k j).inner x v v - kInf.inner x v v| ≤ δ * kInf.inner x v v)
    (φ : ℕ → M → ℝ) (φInf : M → ℝ) (hφc : ∀ j, Continuous (φ j)) (hφInf : Continuous φInf)
    (hφ : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, |φ j x - φInf x| ≤ ε) :
    Tendsto (fun j => ∫ x, φ j x ∂riemannianVolumeMeasure I M (k j)) atTop
      (𝓝 (∫ x, φInf x ∂riemannianVolumeMeasure I M kInf)) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  set μI := riemannianVolumeMeasure I M kInf with hμI
  have hfmc : ∀ r : SmoothRiemannianMetric I M,
      IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M r) :=
    fun r => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) r
  have hint : ∀ (r : SmoothRiemannianMetric I M) {G : M → ℝ}, Continuous G →
      Integrable G (riemannianVolumeMeasure I M r) :=
    fun r G hG => hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set V := μI.real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set A := ∫ x, |φInf x| ∂μI with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set η₁ : ℝ := ε / (4 * (V + 1)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  set η₂ : ℝ := min (1 / 2) (ε / (4 * (A + 1))) with hη₂
  have hη₂0 : 0 < η₂ := lt_min (by norm_num) (by positivity)
  obtain ⟨δ, hδ0, -, hδρ⟩ :=
    DifferentialGeometry.Geometry.Metric.riemannianVolumeDensity_close (I := I) kInf η₂ hη₂0
  obtain ⟨j₁, hj₁⟩ := hclose δ hδ0
  obtain ⟨j₂, hj₂⟩ := hφ η₁ hη₁0
  refine ⟨max j₁ j₂, fun j hj => ?_⟩
  have hρ := hδρ (k j) (hj₁ j ((le_max_left _ _).trans hj))
  have hφj := hj₂ j ((le_max_right _ _).trans hj)
  have hρcont : Continuous fun x => riemannianVolumeDensity kInf (k j) x :=
    (riemannianVolumeDensity_contMDiff (I := I) kInf (k j)).continuous
  have hvolj : (riemannianVolumeMeasure I M (k j)).real Set.univ ≤ 2 * V := by
    have h1 := integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (I := I) kInf
      (k j) (fun _ : M => (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    calc (∫ x, riemannianVolumeDensity kInf (k j) x ∂μI) ≤ ∫ _x, (2 : ℝ) ∂μI :=
          integral_mono (hint kInf hρcont) (integrable_const _) fun x => by
            have hρx := (abs_le.1 (hρ x)).2
            have hη₂12 : η₂ ≤ 1 / 2 := min_le_left _ _
            linarith only [hρx, hη₂12]
      _ = 2 * V := by rw [integral_const, smul_eq_mul, mul_comm]
  have hfirst : |∫ x, (φ j x - φInf x) ∂riemannianVolumeMeasure I M (k j)| ≤ η₁ * (2 * V) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc (∫ x, |φ j x - φInf x| ∂riemannianVolumeMeasure I M (k j)) ≤
        ∫ _x, η₁ ∂riemannianVolumeMeasure I M (k j) :=
          integral_mono (hint (k j) ((hφc j).sub hφInf).abs) (integrable_const _) hφj
      _ = η₁ * (riemannianVolumeMeasure I M (k j)).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ η₁ * (2 * V) := mul_le_mul_of_nonneg_left hvolj hη₁0.le
  have hsecond : |(∫ x, φInf x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI| ≤
      η₂ * A := by
    have h1 : (∫ x, φInf x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI =
        ∫ x, (riemannianVolumeDensity kInf (k j) x - 1) * φInf x ∂μI := by
      have hI1 : Integrable (fun x => riemannianVolumeDensity kInf (k j) x * φInf x) μI :=
        hint kInf (hρcont.mul hφInf)
      have heq : (fun x => (riemannianVolumeDensity kInf (k j) x - 1) * φInf x) =
          fun x => riemannianVolumeDensity kInf (k j) x * φInf x - φInf x := by
        funext x; ring
      rw [heq, integral_sub hI1 (hint kInf hφInf),
        integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (I := I) kInf (k j)]
      simp only [smul_eq_mul]
      rfl
    rw [h1]
    refine (abs_integral_le_integral_abs).trans ?_
    calc (∫ x, |(riemannianVolumeDensity kInf (k j) x - 1) * φInf x| ∂μI) ≤
        ∫ x, η₂ * |φInf x| ∂μI := by
          refine integral_mono (hint kInf ((hρcont.sub continuous_const).mul hφInf).abs)
            (hint kInf (continuous_const.mul hφInf.abs)) fun x => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hρ x) (abs_nonneg _)
      _ = η₂ * A := by rw [integral_const_mul]
  have hsplit : (∫ x, φ j x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI =
      (∫ x, (φ j x - φInf x) ∂riemannianVolumeMeasure I M (k j)) +
        ((∫ x, φInf x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI) := by
    rw [integral_sub (hint (k j) (hφc j)) (hint (k j) hφInf)]; ring
  rw [Real.dist_eq, hsplit]
  have h3 : η₁ * (2 * V) < ε / 2 := by
    rw [hη₁, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, hV0]
  have h4 : η₂ * A ≤ ε / 4 := by
    have : η₂ ≤ ε / (4 * (A + 1)) := min_le_right _ _
    calc η₂ * A ≤ ε / (4 * (A + 1)) * A := mul_le_mul_of_nonneg_right this hA0
      _ ≤ ε / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hε, hA0]
  calc |(∫ x, (φ j x - φInf x) ∂riemannianVolumeMeasure I M (k j)) +
        ((∫ x, φInf x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI)|
      ≤ |∫ x, (φ j x - φInf x) ∂riemannianVolumeMeasure I M (k j)| +
        |(∫ x, φInf x ∂riemannianVolumeMeasure I M (k j)) - ∫ x, φInf x ∂μI| := abs_add_le _ _
    _ < ε := by linarith only [hfirst, hsecond, h3, h4, hε]

end DifferentialGeometry.Analysis.Integration.Measure

end
