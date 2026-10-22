import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTop
import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff
import DifferentialGeometry.Geometry.Operator.Restriction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

def cutoff_P2A (a r : ℝ) : ℝ := 1 - Real.smoothTransition (2 * r / a - 1)

def logWeight_P2A (a r : ℝ) : ℝ := -Real.log (cutoff_P2A a r)

def barrier_P2A (a r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, (cutoff_P2A a s)⁻¹ ^ 2

theorem cutoff_smooth_P2A (a : ℝ) : ContDiff ℝ ∞ (cutoff_P2A a) := by
  unfold cutoff_P2A
  fun_prop

theorem cutoff_pos_iff_P2A {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < cutoff_P2A a r ↔ r < a := by
  constructor
  · intro h
    by_contra hn
    have hh : 1 ≤ 2 * r / a - 1 := by
      have hh : 2 ≤ 2 * r / a := (le_div_iff₀ ha).2 (by linarith)
      linarith
    simp only [cutoff_P2A, Real.smoothTransition.one_of_one_le hh, sub_self] at h
    exact lt_irrefl _ h
  · intro hr
    have hh : 2 * r / a - 1 < 1 := by
      have hh : 2 * r / a < 2 := (div_lt_iff₀ ha).2 (by linarith)
      linarith
    exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hh)

theorem logWeight_smoothOn_P2A {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (logWeight_P2A a) (Iio a) :=
  ((cutoff_smooth_P2A a).contDiffOn.log
    (fun r hr => ((cutoff_pos_iff_P2A ha r).2 hr).ne')).neg

section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem contMDiff_comp_of_contDiffOn_P2A
    {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hmem : ∀ x, u x ∈ s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => f (u x)) := by
  intro x
  exact ((hf (u x) (hmem x)).contDiffAt (hs.mem_nhds (hmem x))).comp_contMDiffAt
    hu.contMDiffAt

def profileMetric_P2A (g : SmoothRiemannianMetric I M) (a : ℝ) (ha : 0 < a)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρa : ∀ x, ρ x < a) :
    SmoothRiemannianMetric I M :=
  conformalMetricOfContDiff g (fun x => logWeight_P2A a (ρ x))
    (contMDiff_comp_of_contDiffOn_P2A isOpen_Iio (logWeight_smoothOn_P2A ha) hρ hρa)

end Geometry

section PositiveDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem contMDiff_neg_log_on_positive_domain_P2A {δ : M → ℝ}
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

def canonicalPositiveDomainMetric_P2A (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {δ : M → ℝ} (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x) :
    SmoothRiemannianMetric 𝓘(ℝ, E) U :=
  DifferentialGeometry.Geometry.Metric.conformalMetricOfContDiff (g.restrictOpen U)
    (fun x : U => -Real.log (δ (x : M)))
    (contMDiff_neg_log_on_positive_domain_P2A hδ U hU)

end PositiveDomain

end DifferentialGeometry.RicciFlow.LongTime
