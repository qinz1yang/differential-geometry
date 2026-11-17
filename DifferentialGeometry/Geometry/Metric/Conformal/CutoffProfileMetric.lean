module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

def smoothCutoff (a r : ℝ) : ℝ := 1 - Real.smoothTransition (2 * r / a - 1)

def logWeight (a r : ℝ) : ℝ := -Real.log (smoothCutoff a r)

def barrier (a r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, (smoothCutoff a s)⁻¹ ^ 2

theorem cutoff_smooth (a : ℝ) : ContDiff ℝ ∞ (smoothCutoff a) := by
  unfold smoothCutoff
  fun_prop

theorem smoothCutoff_pos_iff {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < smoothCutoff a r ↔ r < a := by
  constructor
  · intro h
    by_contra hn
    have hh : 1 ≤ 2 * r / a - 1 := by
      have hh : 2 ≤ 2 * r / a := (le_div_iff₀ ha).2 (by linarith)
      linarith
    simp only [smoothCutoff, Real.smoothTransition.one_of_one_le hh, sub_self] at h
    exact lt_irrefl _ h
  · intro hr
    have hh : 2 * r / a - 1 < 1 := by
      have hh : 2 * r / a < 2 := (div_lt_iff₀ ha).2 (by linarith)
      linarith
    exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hh)

theorem cutoff_eq_one_of_le_half {a r : ℝ} (ha : 0 < a) (hr : r ≤ a / 2) :
    smoothCutoff a r = 1 := by
  have h : 2 * r / a - 1 ≤ 0 := by
    have h2 : 2 * r / a ≤ 1 := by
      rw [div_le_one ha]
      linarith
    linarith
  simp only [smoothCutoff, Real.smoothTransition.zero_of_nonpos h, sub_zero]

theorem cutoff_eq_one_of_nonpos {a r : ℝ} (ha : 0 < a) (hr : r ≤ 0) :
    smoothCutoff a r = 1 := by
  have h : 2 * r / a - 1 ≤ 0 := by
    have : 2 * r / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    linarith
  simp only [smoothCutoff, Real.smoothTransition.zero_of_nonpos h, sub_zero]

theorem logWeight_smoothOn {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (logWeight a) (Iio a) :=
  ((cutoff_smooth a).contDiffOn.log
    (fun r hr => ((smoothCutoff_pos_iff ha r).2 hr).ne')).neg

section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem contMDiff_comp_of_contDiffOn
    {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hmem : ∀ x, u x ∈ s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => f (u x)) := by
  intro x
  exact ((hf (u x) (hmem x)).contDiffAt (hs.mem_nhds (hmem x))).comp_contMDiffAt
    hu.contMDiffAt

def profileMetric (g : SmoothRiemannianMetric I M) (a : ℝ) (ha : 0 < a)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρa : ∀ x, ρ x < a) :
    SmoothRiemannianMetric I M :=
  conformalMetricOfContDiff g (fun x => logWeight a (ρ x))
    (contMDiff_comp_of_contDiffOn isOpen_Iio (logWeight_smoothOn ha) hρ hρa)

end Geometry

section PositiveDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem contMDiff_neg_log_on_positive_domain {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : U => -Real.log (δ (x : M))) := by
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : U => δ (x : M)) :=
    hδ.comp contMDiff_subtype_val
  have hlog : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : U => Real.log (δ (x : M))) := by
    intro x
    exact (Real.contDiffAt_log.mpr ((hU x).1 x.property).ne').contMDiffAt.comp x
      hd.contMDiffAt
  exact hlog.neg

end PositiveDomain

end DifferentialGeometry.Geometry.Metric
