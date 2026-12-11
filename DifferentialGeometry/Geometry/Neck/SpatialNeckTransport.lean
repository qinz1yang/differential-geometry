module

public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.Convergence.StaticRescalingComparison
public import DifferentialGeometry.Geometry.Neck.SpatialTransport

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]


omit [SigmaCompactSpace P] in
theorem SpatialNeck.exists_scale_invariant_transport_tolerance {alpha Lam : ℝ} (ha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) (hLam : 1 ≤ Lam) {order : ℕ}
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order) :
    ∃ delta0 eta0 : ℝ, 0 < delta0 ∧ 0 < eta0 ∧
      ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P) (p : P) (nk : SpatialNeck g (neckModelTolerance alpha) p),
        (metricScalarAt g p)⁻¹ ≤ Lam →
      ∀ U : TopologicalSpace.Opens P,
        (∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ U) →
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
        [T2Space N] [SigmaCompactSpace N] (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)
        (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞), (U : Set P) ⊆ F.source →
      ∀ delta : ℝ, 0 ≤ delta → delta ≤ delta0 →
        MetricComparisonOn (fun _ => g) (fun _ => g') F U {0} order delta →
        |metricScalarAt g' (F p) - metricScalarAt g p| ≤ eta0 * metricScalarAt g p →
        ∃ nk' : SpatialNeck g' (2 * alpha) (F p), nk'.map = nk.map.trans F := by
  set target := neckSourceTolerance alpha
  have ht : 0 < target := neckSourceTolerance_pos ha
  set n : ℝ := Real.sqrt (Module.finrank ℝ ThreeSpace : ℝ)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hLam0 : 0 < Lam := zero_lt_one.trans_le hLam
  have hpow : 1 ≤ Lam ^ order := one_le_pow₀ hLam
  refine ⟨target / (4 * Lam ^ order), min (1 / 2) (target / (2 * (n + 1))), by positivity,
    lt_min (by norm_num) (by positivity), ?_⟩
  intro g p nk hinv U hout N _ _ _ _ _ g' F hUF delta hdelta0 hdelta C hclose
  set q := metricScalarAt g p
  have hq : 0 < q := nk.Q_pos
  set c := metricScalarAt g' (F p)
  set eta := min (1 / 2) (target / (2 * (n + 1)))
  have hetaq : eta * q ≤ q / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (target / (2 * (n + 1)))) hq.le
    linarith
  have hlow := (abs_le.mp hclose).1
  have hupp := (abs_le.mp hclose).2
  have hc : 0 < c := by linarith
  have hc2 : c ≤ 2 * q := by linarith
  have hratio : |c / q - 1| * n ≤ target / 2 := by
    have he : c / q - 1 = (c - q) / q := by field_simp
    rw [he, abs_div, abs_of_pos hq]
    have h1 : |c - q| / q ≤ target / (2 * (n + 1)) := by
      rw [div_le_iff₀ hq]
      have h2 := hclose.trans (mul_le_mul_of_nonneg_right
        (min_le_right (1 / 2 : ℝ) (target / (2 * (n + 1)))) hq.le)
      linarith
    calc |c - q| / q * n ≤ target / (2 * (n + 1)) * n :=
          mul_le_mul_of_nonneg_right h1 hn
      _ ≤ target / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
  have hcmp := C.staticRescale (t := 0) rfl q c hq hc ht.le (fun a ha' => by
    have hsq : Real.sqrt (q⁻¹ ^ (a + 2)) * c = Real.sqrt (q⁻¹ ^ a) * (q⁻¹ * c) := by
      rw [pow_add, Real.sqrt_mul (pow_nonneg hqinv.le a), Real.sqrt_sq hqinv.le]
      ring
    have hqc : q⁻¹ * c ≤ 2 := by
      rw [inv_mul_le_iff₀ hq]
      linarith
    have hroot : Real.sqrt (q⁻¹ ^ a) ≤ Lam ^ order := by
      have h1 : q⁻¹ ^ a ≤ Lam ^ a := pow_le_pow_left₀ hqinv.le hinv a
      have h2 : Lam ^ a ≤ Lam ^ order := pow_le_pow_right₀ hLam ha'
      calc Real.sqrt (q⁻¹ ^ a) ≤ Real.sqrt (Lam ^ order) := Real.sqrt_le_sqrt (h1.trans h2)
        _ ≤ Lam ^ order := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
    have hw : Real.sqrt (q⁻¹ ^ (a + 2)) * c * delta ≤ target / 2 := by
      rw [hsq]
      calc Real.sqrt (q⁻¹ ^ a) * (q⁻¹ * c) * delta ≤ Lam ^ order * 2 *
            (target / (4 * Lam ^ order)) :=
          mul_le_mul (mul_le_mul hroot hqc (by positivity) (by positivity)) hdelta hdelta0
            (by positivity)
        _ = target / 2 := by field_simp; ring
    linarith)
  exact nk.exists_transport_of_local_comparisons hc F hcmp ha hsmall ht.le le_rfl horder rfl
    hout hUF

end DifferentialGeometry.Geometry.Neck
