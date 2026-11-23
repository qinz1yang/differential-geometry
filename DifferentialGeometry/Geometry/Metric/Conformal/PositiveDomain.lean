module

public import DifferentialGeometry.Geometry.Metric.Completeness.PositiveDomain
public import DifferentialGeometry.Geometry.Metric.Completeness.PseudoEMetric
public import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomainCharts
public import DifferentialGeometry.Geometry.Metric.Conformal.CutoffProfileMetric
public import DifferentialGeometry.Geometry.Measure.Area.OpenTarget
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle Filter _root_.Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped _root_.Bundle _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

def canonicalPositiveDomainMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {δ : M → ℝ} (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x) :
    SmoothRiemannianMetric 𝓘(ℝ, E) U :=
  DifferentialGeometry.Geometry.Metric.conformalMetricOfContDiff (g.restrictOpen U)
    (fun x : U => -Real.log (δ (x : M)))
    (Metric.contMDiff_neg_log_on_positive_domain hδ U hU)

theorem canonicalPositiveDomainMetric_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x)
    (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (canonicalPositiveDomainMetric g hδ U hU).inner x v w =
      (δ (x : M))⁻¹ ^ 2 * (g.restrictOpen U).inner x v w := by
  change Real.exp (2 * -Real.log (δ (x : M))) * (g.restrictOpen U).inner x v w = _
  simp only [two_mul, Real.exp_add, Real.exp_neg,
    Real.exp_log ((hU x).1 x.property), pow_two]

theorem canonicalPositiveDomainMetric_inner_eventuallyEq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x)
    (O : TopologicalSpace.Opens M) (hO : ∀ x ∈ O, δ x = 1)
    (x : U) (hx : (x : M) ∈ O) :
    ∀ᶠ y : U in 𝓝 x,
      (canonicalPositiveDomainMetric g hδ U hU).inner y = (g.restrictOpen U).inner y := by
  filter_upwards [(O.isOpen.preimage continuous_subtype_val).mem_nhds hx] with y hy
  ext v w
  rw [canonicalPositiveDomainMetric_inner, hO y hy]
  norm_num

theorem canonicalPositiveDomainMetric_inner_eq_of_le_half
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ a / 2 →
      (canonicalPositiveDomainMetric g hδ U hU).inner x =
        (g.restrictOpen U).inner x := by
  intro U δ hδ hU x hx
  have h1 : δ (x : M) = 1 := cutoff_eq_one_of_le_half ha hx
  ext v w
  change Real.exp (2 * -Real.log (δ (x : M))) * (g.restrictOpen U).inner x v w = _
  rw [h1, Real.log_one, neg_zero, mul_zero, Real.exp_zero, one_mul]

theorem canonicalPositiveDomainMetric_inner_eq_of_nonpos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ 0 →
      (canonicalPositiveDomainMetric g hδ U hU).inner x = (g.restrictOpen U).inner x := by
  intro U δ hδ hU x hx
  have h1 : δ (x : M) = 1 := by
    have h : 2 * ρ (x : M) / a - 1 ≤ 0 := by
      have : 2 * ρ (x : M) / a ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    simp only [δ, smoothCutoff, Real.smoothTransition.zero_of_nonpos h, sub_zero]
  ext v w
  change Real.exp (2 * -Real.log (δ (x : M))) * (g.restrictOpen U).inner x v w = _
  rw [h1, Real.log_one, neg_zero, mul_zero, Real.exp_zero, one_mul]

theorem canonicalPositiveDomainMetric_inner_eventuallyEq_of_nonpos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ 0 → ∀ᶠ y : U in 𝓝 x,
      (canonicalPositiveDomainMetric g hδ U hU).inner y =
        (g.restrictOpen U).inner y := by
  intro U δ hδ hU x hx
  have hopen : IsOpen {y : U | ρ (y : M) < a / 2} :=
    isOpen_lt (hρ.continuous.comp continuous_subtype_val) continuous_const
  have hmem : x ∈ {y : U | ρ (y : M) < a / 2} := by
    change ρ (x : M) < a / 2
    linarith
  filter_upwards [hopen.mem_nhds hmem] with y hy
  exact canonicalPositiveDomainMetric_inner_eq_of_le_half g ha hρ y (le_of_lt hy)

theorem riemannianDiskArea_canonicalPositiveDomainMetric_eq_of_range_le_half
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    ∀ u : closedDisk → U, (∀ z, ρ (u z : M) ≤ a / 2) →
      riemannianDiskArea (canonicalPositiveDomainMetric g hδ U hU) u =
        riemannianDiskArea g (Subtype.val ∘ u) := by
  intro U δ hδ hU u hu
  rw [← riemannianDiskArea_restrictOpen g U u]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [canonicalPositiveDomainMetric_inner_eq_of_le_half g ha hρ (diskExtension u z)
    (hu (diskRetraction z))]

variable [SecondCountableTopology M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem canonicalPositiveDomainMetric_complete_homogeneous
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {δ : M → ℝ}
    (hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x : M, x ∈ U ↔ 0 < δ x)
    (hK : IsCompact (closure (U : Set M))) (hdim : Module.finrank ℝ E = 3) :
    let : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
    DifferentialGeometry.Geometry.RiemannianMetricComplete
        (canonicalPositiveDomainMetric g hδ U hU) ∧
      HomogeneouslyRegularMetric (canonicalPositiveDomainMetric g hδ U hU) := by
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let G := canonicalPositiveDomainMetric g hδ U hU
  have hG := canonicalPositiveDomainMetric_inner g hδ U hU
  exact ⟨(DifferentialGeometry.Geometry.riemannianMetricComplete_positive_domain
      g hδ U hU hK G hG).complete,
    DifferentialGeometry.Geometry.Metric.PositiveDomainCharts.homogeneouslyRegularMetric_positive_domain
      g hδ U hU hK G hG hdim⟩

end DifferentialGeometry.Geometry.Metric
