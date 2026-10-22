import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.Measure.Area.OpenTarget

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set TopologicalSpace Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem cutoff_eq_one_of_le_half_MY {a r : ℝ} (ha : 0 < a) (hr : r ≤ a / 2) :
    cutoff_P2A a r = 1 := by
  have h : 2 * r / a - 1 ≤ 0 := by
    have h2 : 2 * r / a ≤ 1 := by
      rw [div_le_one ha]
      linarith
    linarith
  simp only [cutoff_P2A, Real.smoothTransition.zero_of_nonpos h, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem canonicalPositiveDomainMetric_inner_eq_of_le_half_MY
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ a / 2 →
      (canonicalPositiveDomainMetric_P2A g hδ U hU).inner x =
        (g.restrictOpen U).inner x := by
  intro U δ hδ hU x hx
  have h1 : δ (x : M) = 1 := cutoff_eq_one_of_le_half_MY ha hx
  ext v w
  change Real.exp (2 * -Real.log (δ (x : M))) * (g.restrictOpen U).inner x v w = _
  rw [h1, Real.log_one, neg_zero, mul_zero, Real.exp_zero, one_mul]

theorem canonicalPositiveDomainMetric_inner_eq_of_nonpos_MY
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ 0 →
      (canonicalPositiveDomainMetric_P2A g hδ U hU).inner x =
        (g.restrictOpen U).inner x := by
  intro U δ hδ hU x hx
  exact canonicalPositiveDomainMetric_inner_eq_of_le_half_MY g ha hρ x
    (hx.trans (by positivity))

theorem canonicalPositiveDomainMetric_inner_eventuallyEq_MY
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ 0 → ∀ᶠ y : U in 𝓝 x,
      (canonicalPositiveDomainMetric_P2A g hδ U hU).inner y =
        (g.restrictOpen U).inner y := by
  intro U δ hδ hU x hx
  have hopen : IsOpen {y : U | ρ (y : M) < a / 2} :=
    isOpen_lt (hρ.continuous.comp continuous_subtype_val) continuous_const
  have hmem : x ∈ {y : U | ρ (y : M) < a / 2} := by
    change ρ (x : M) < a / 2
    linarith
  filter_upwards [hopen.mem_nhds hmem] with y hy
  exact canonicalPositiveDomainMetric_inner_eq_of_le_half_MY g ha hρ y (le_of_lt hy)

theorem riemannianDiskArea_canonicalPositiveDomainMetric_eq_MY
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    ∀ u : closedDisk → U, (∀ z, ρ (u z : M) ≤ a / 2) →
      riemannianDiskArea (canonicalPositiveDomainMetric_P2A g hδ U hU) u =
        riemannianDiskArea g (Subtype.val ∘ u) := by
  intro U δ hδ hU u hu
  rw [← riemannianDiskArea_restrictOpen g U u]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [canonicalPositiveDomainMetric_inner_eq_of_le_half_MY g ha hρ (diskExtension u z)
    (hu (diskRetraction z))]

end DifferentialGeometry.RicciFlow.LongTime
