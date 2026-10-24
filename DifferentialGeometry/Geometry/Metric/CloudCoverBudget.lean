import DifferentialGeometry.Geometry.Metric.LargeCloudCover
import DifferentialGeometry.Geometry.Metric.LargeCloudStageMean

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Metric

universe u

theorem exists_selection_cutoff_budget (k : ℕ) (b : ℝ) :
    ∃ cw : ℝ, 0 ≤ cw ∧ (1 ≤ b →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (S St : Set H), S ⊆ St → ∀ r : H → ℝ, (∀ x ∈ S, 0 < r x) →
        ∀ plane : H → Submodule ℝ H, (∀ x ∈ S, Module.finrank ℝ (plane x) = k) →
        (∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
        ∀ δ : ℝ, 0 < δ → δ * ((80 * (5 / 3) + 31) * b + 2) < 1 →
        (∀ x ∈ S, hausdorffEDist (St ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (plane x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∀ (I : Set H) (hI : I.Finite), I ⊆ S → I.PairwiseDisjoint (fun i => ball i (r i)) →
          (∀ x ∈ S,
            ((I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x (30 * b * r x)).Nonempty}).ncard :
                ℝ) ≤ (⌈(1 + 2 * (5 / 3) * 165 * b) ^ k⌉₊ : ℝ) ∧
            ∀ i ∈ I, (closedBall i (80 * b * r i) ∩ ball x (30 * b * r x)).Nonempty →
              r x / (5 / 3) ≤ r i ∧ r i ≤ (5 / 3) * r x ∧ dist i x < 165 * b * r x) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i) →
            ∀ x ∈ S, ∀ y ∈ ball x (8 * b * r x),
              (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i (40 * b * r i)
                  (2 * (40 * b * r i)) y' / (∑ a ∈ hI.toFinset,
                    ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y')) y‖) ≤ cw / r x)) := by
  classical
  by_cases hb : 1 ≤ b
  swap
  · exact ⟨0, le_rfl, fun h => (hb h).elim⟩
  obtain ⟨cw, hcw, hW⟩ :=
    DifferentialGeometry.MetricGeometry.exists_selection_weight_deriv_bound.{u} k b (5 / 3) hb
      (by norm_num)
  refine ⟨cw, hcw, fun _ => ?_⟩
  intro H _ _ _ S St hSSt r hr plane hdim hscale δ hδ hint hcloud I hI hIS hdisj
  refine ⟨fun x hx => ?_, fun htube x hx y hy => ?_⟩
  · have hgeo := DifferentialGeometry.MetricGeometry.large_cloud_selected_center_geometry
      S St hSSt r (fun x : S => plane x) k
      (fun x => hdim x x.2) I hIS hI hdisj hr b (5 / 3) δ hb (by norm_num) hδ hint hscale
      (fun x => hcloud x x.2) ⟨x, hx⟩
    have hrx := hr x hx
    refine ⟨hgeo.1.trans ?_, fun i hi hmeet => ?_⟩
    · have hbase : (1 + 2 * (5 / 3) * (80 * (5 / 3) + 31) * b : ℝ) ≤
          1 + 2 * (5 / 3) * 165 * b := by linarith
      have h0 : (0 : ℝ) ≤ 1 + 2 * (5 / 3) * (80 * (5 / 3) + 31) * b := by linarith
      exact (pow_le_pow_left₀ h0 hbase k).trans (Nat.le_ceil _)
    · obtain ⟨h1, h2, h3, -⟩ := hgeo.2 i ⟨hi, hmeet⟩
      refine ⟨h1, h2, h3.trans_le ?_⟩
      have h0 : 0 ≤ b * r x := by positivity
      nlinarith
  · exact hW H S St hSSt r plane hdim hr δ hδ hint hscale hcloud I hI hIS hdisj htube x hx y hy

end DifferentialGeometry.Geometry.Metric
