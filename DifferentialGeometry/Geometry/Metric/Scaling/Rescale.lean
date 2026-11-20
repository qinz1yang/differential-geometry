module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace MetricSpace

variable {X : Type*}

@[instance_reducible]
def rescale (m : MetricSpace X) (c : ℝ) (hc : 0 < c) : MetricSpace X := by
  letI : MetricSpace X := m
  apply MetricSpace.ofDistTopology (fun x y => c * dist x y)
  · intro x
    simp
  · intro x y
    rw [dist_comm]
  · intro x y z
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      refine ⟨c * ε, mul_pos hc hε, fun y hy => hball ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact (mul_lt_mul_iff_right₀ hc).mp hy
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      refine ⟨ε / c, div_pos hε hc, fun y hy => hball y ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      nlinarith [(lt_div_iff₀ hc).mp hy]
  · intro x y h
    exact eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hc.ne')

theorem rescale_dist (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (x y : X) :
    @dist X (m.rescale c hc).toDist x y = c * @dist X m.toDist x y := rfl

theorem rescale_topology (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    (m.rescale c hc).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace := rfl

def rescaleHomeomorph (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @Homeomorph X X m.toUniformSpace.toTopologicalSpace
      (m.rescale c hc).toUniformSpace.toTopologicalSpace :=
  @Homeomorph.refl X m.toUniformSpace.toTopologicalSpace

theorem lipschitzWith_rescale_id (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @LipschitzWith X X m.toPseudoEMetricSpace (m.rescale c hc).toPseudoEMetricSpace
      ⟨c, hc.le⟩ id := by
  apply @LipschitzWith.of_dist_le_mul X X m.toPseudoMetricSpace
    (m.rescale c hc).toPseudoMetricSpace
  intro x y
  exact le_rfl

theorem lipschitzWith_id_rescale (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @LipschitzWith X X (m.rescale c hc).toPseudoEMetricSpace m.toPseudoEMetricSpace
      ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ id := by
  apply @LipschitzWith.of_dist_le_mul X X (m.rescale c hc).toPseudoMetricSpace
    m.toPseudoMetricSpace
  intro x y
  change @dist X m.toDist x y ≤ c⁻¹ * (c * @dist X m.toDist x y)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem radialScaled_div_lipschitzWith [m : MetricSpace X] {F : X → ℝ} {K : NNReal}
    (hF : LipschitzWith K F) {R : ℝ} (hR : 0 < R) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    LipschitzWith K (fun x => F x / R) := by
  let := m.rescale R⁻¹ (inv_pos.mpr hR)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := @LipschitzWith.dist_le_mul X ℝ m.toPseudoMetricSpace _ K F hF x y
  change dist (F x / R) (F y / R) ≤ K * (R⁻¹ * @dist X m.toDist x y)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR]
  rw [Real.dist_eq] at h
  calc |F x - F y| / R ≤ (K * @dist X m.toDist x y) / R :=
      div_le_div_of_nonneg_right h hR.le
    _ = K * (R⁻¹ * @dist X m.toDist x y) := by field_simp

theorem rescale_compactSpace (m : MetricSpace X) (c : ℝ) (hc : 0 < c)
    [h : @CompactSpace X m.toUniformSpace.toTopologicalSpace] :
    @CompactSpace X (m.rescale c hc).toUniformSpace.toTopologicalSpace := h

theorem rescale_isBounded_iff (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (s : Set X) :
    @Bornology.IsBounded X (m.rescale c hc).toBornology s ↔
      @Bornology.IsBounded X m.toBornology s := by
  rw [@Metric.isBounded_iff X (m.rescale c hc).toPseudoMetricSpace s,
    @Metric.isBounded_iff X m.toPseudoMetricSpace s]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / c, fun x hx y hy => ?_⟩
    exact (le_div_iff₀ hc).mpr (by simpa [rescale_dist, mul_comm] using hC hx hy)
  · rintro ⟨C, hC⟩
    exact ⟨c * C, fun x hx y hy => mul_le_mul_of_nonneg_left (hC hx hy) hc.le⟩

theorem rescale_diam (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (s : Set X)
    (hs : @Bornology.IsBounded X m.toBornology s) :
    @Metric.diam X (m.rescale c hc).toPseudoMetricSpace s =
      c * @Metric.diam X m.toPseudoMetricSpace s := by
  have hs' := (rescale_isBounded_iff m c hc s).mpr hs
  apply le_antisymm
  · apply @Metric.diam_le_of_forall_dist_le X s (m.rescale c hc).toPseudoMetricSpace
      (c * @Metric.diam X m.toPseudoMetricSpace s)
      (mul_nonneg hc.le (@Metric.diam_nonneg X s m.toPseudoMetricSpace))
    intro x hx y hy
    exact mul_le_mul_of_nonneg_left (@Metric.dist_le_diam_of_mem X s x y
      m.toPseudoMetricSpace hs hx hy) hc.le
  · have h : @Metric.diam X m.toPseudoMetricSpace s ≤
        @Metric.diam X (m.rescale c hc).toPseudoMetricSpace s / c := by
      apply @Metric.diam_le_of_forall_dist_le X s m.toPseudoMetricSpace
        (@Metric.diam X (m.rescale c hc).toPseudoMetricSpace s / c)
        (div_nonneg (@Metric.diam_nonneg X s (m.rescale c hc).toPseudoMetricSpace) hc.le)
      intro x hx y hy
      apply (le_div_iff₀ hc).mpr
      simpa only [mul_comm, rescale_dist] using
        (@Metric.dist_le_diam_of_mem X s x y (m.rescale c hc).toPseudoMetricSpace hs' hx hy)
    nlinarith [(le_div_iff₀ hc).mp h]

theorem properSpace_rescale_iff (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @ProperSpace X (m.rescale c hc).toPseudoMetricSpace ↔ @ProperSpace X m.toPseudoMetricSpace := by
  constructor
  · intro h
    refine @ProperSpace.mk X m.toPseudoMetricSpace (fun x r => ?_)
    have h1 := @ProperSpace.isCompact_closedBall X (m.rescale c hc).toPseudoMetricSpace h x (c * r)
    have hball : @Metric.closedBall X (m.rescale c hc).toPseudoMetricSpace x (c * r) =
        @Metric.closedBall X m.toPseudoMetricSpace x r := by
      ext y
      change c * @dist X m.toDist y x ≤ c * r ↔ @dist X m.toDist y x ≤ r
      exact mul_le_mul_iff_right₀ hc
    rwa [hball] at h1
  · intro h
    refine @ProperSpace.mk X (m.rescale c hc).toPseudoMetricSpace (fun x r => ?_)
    have h1 := @ProperSpace.isCompact_closedBall X m.toPseudoMetricSpace h x (r / c)
    have hball : @Metric.closedBall X (m.rescale c hc).toPseudoMetricSpace x r =
        @Metric.closedBall X m.toPseudoMetricSpace x (r / c) := by
      ext y
      change c * @dist X m.toDist y x ≤ r ↔ @dist X m.toDist y x ≤ r / c
      rw [le_div_iff₀ hc, mul_comm]
    rw [hball]
    exact h1

end MetricSpace

namespace Metric

theorem infDist_rescale {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (x : X)
    (s : Set X) :
    @infDist X (m.rescale c hc).toPseudoMetricSpace x s =
      c * @infDist X m.toPseudoMetricSpace x s := by
  rw [@infDist_eq_iInf X (m.rescale c hc).toPseudoMetricSpace,
    @infDist_eq_iInf X m.toPseudoMetricSpace, Real.mul_iInf_of_nonneg hc.le]
  rfl

end Metric

namespace DifferentialGeometry.MetricGeometry

universe u

variable {M : Type u}

theorem rescale_inv_ball (m : MetricSpace M) {c : ℝ} (hc : 0 < c) (p : M) (R : ℝ) :
    @ball M (m.rescale c⁻¹ (inv_pos.mpr hc)).toPseudoMetricSpace p R =
      @ball M m.toPseudoMetricSpace p (R * c) := by
  ext x
  change c⁻¹ * @dist M m.toDist x p < R ↔ @dist M m.toDist x p < R * c
  rw [inv_mul_lt_iff₀ hc, mul_comm]

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry

theorem adapter_age_abs_div_rescale {μ s n s' n' C : ℝ} (hμ : 0 < μ) (hs : s' = μ * s)
    (hn : n' = μ * n) (h : |s / n - 1| ≤ C) : |s' / n' - 1| ≤ C := by
  rw [hs, hn, mul_div_mul_left _ _ hμ.ne']
  exact h

theorem adapter_age_nominal_small {μ r δ ρ δ' ρ' : ℝ} (hμ : 0 < μ) (h : r < δ ^ 2 * ρ)
    (hd : δ' = δ) (hn : ρ' = ρ / Real.sqrt μ) : r / Real.sqrt μ < δ' ^ 2 * ρ' := by
  rw [hd, hn, mul_div_assoc']
  exact div_lt_div_of_pos_right h (Real.sqrt_pos.mpr hμ)

theorem adapter_age_nominal_time {μ r T : ℝ} (hμ : 0 < μ) (h : r ^ 2 ≤ T) :
    (r / Real.sqrt μ) ^ 2 ≤ T / μ := by
  rw [div_pow, Real.sq_sqrt hμ.le]
  exact div_le_div_of_nonneg_right h hμ.le

theorem adapter_age_scale_eq {μ n r n' : ℝ} (hμ : 0 < μ) (hn' : n' = μ * n)
    (h : n = (r ^ 2)⁻¹) : n' = ((r / Real.sqrt μ) ^ 2)⁻¹ := by
  rw [hn', h, div_pow, Real.sq_sqrt hμ.le, inv_div, div_eq_mul_inv]

end DifferentialGeometry.Geometry
