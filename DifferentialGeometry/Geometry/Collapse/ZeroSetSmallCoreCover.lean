module

public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.MetricSpace.ZeroSetSmallCoreCover

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_zero_set_small_core_cover_riemannianBallOf [T3Space M] [ConnectedSpace M]
    [CompactSpace M] (g : SmoothRiemannianMetric I M) (Z : Set M) (r ρ : M → ℝ)
    (hρ : Continuous ρ) (hρpos : ∀ p, 0 < ρ p) {T U : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hlower : ∀ p, T * ρ p ≤ r p) (hupper : ∀ p, r p ≤ U * ρ p) :
    ∃ J : Set M, J.Finite ∧
      (∀ i ∈ J, (riemannianBallOf g i (r i) ∩ Z).Nonempty ∧
        ∀ q, (riemannianBallOf g q (r q) ∩ Z).Nonempty →
          riemannianBallOf g i (r i) ⊆ riemannianBallOf g q (r q) → r q ≤ 2 * r i) ∧
      J.PairwiseDisjoint (fun i => riemannianBallOf g i (r i)) ∧
      (∀ i ∈ J, ∀ q, (riemannianEDistOf (I := I) g i q).toReal ≤ 10 * r i →
        r q ≤ 20 * r i ∧ T / 20 ≤ r i / ρ q) ∧
      Z ⊆ ⋃ i ∈ J, riemannianBallOf g i (5 * r i) ∧
      ((∀ i ∈ J, ∀ z ∈ Z, ¬ (r i / 10 ≤ (riemannianEDistOf (I := I) g i z).toReal ∧
          (riemannianEDistOf (I := I) g i z).toReal ≤ 10 * r i)) →
        Z ⊆ ⋃ i ∈ J, riemannianBallOf g i (r i / 10)) := by
  let := inducedMetricSpace g
  obtain ⟨pmin, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set M).Nonempty) hρ.continuousOn
  obtain ⟨pmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set M).Nonempty) hρ.continuousOn
  obtain ⟨I, hfin, hmaxI, hdisj, hlocal, hcover⟩ :=
    Metric.exists_finite_maximal_ball_cover_of_bounded_radii
      isCompact_univ.totallyBounded Z r (mul_pos hT (hρpos pmin))
      (fun p => (mul_le_mul_of_nonneg_left (hmin (mem_univ p)) hT.le).trans (hlower p))
      (fun p => (hupper p).trans
        (mul_le_mul_of_nonneg_left (hmax (mem_univ p)) (hT.le.trans hTU)))
  have hlocal' : ∀ i ∈ I, ∀ q, dist i q ≤ 10 * r i →
      r q ≤ 20 * r i ∧ T / 20 ≤ r i / ρ q := by
    intro i hi q hq
    have hr := hlocal i hi q hq
    refine ⟨hr, (le_div_iff₀ (hρpos q)).mpr ?_⟩
    linarith [hlower q]
  have hann : (∀ i ∈ I, ∀ z ∈ Z, ¬ (r i / 10 ≤ dist i z ∧ dist i z ≤ 10 * r i)) →
      Z ⊆ ⋃ i ∈ I, Metric.ball i (r i / 10) :=
    fun hex => Metric.subset_small_balls_of_annular_exclusion Z I r hcover hex
  simpa only [inducedMetricSpace_ball g, inducedMetricSpace_dist g] using
    (show ∃ J : Set M, J.Finite ∧
      (∀ i ∈ J, (Metric.ball i (r i) ∩ Z).Nonempty ∧
        ∀ q, (Metric.ball q (r q) ∩ Z).Nonempty →
          Metric.ball i (r i) ⊆ Metric.ball q (r q) → r q ≤ 2 * r i) ∧
      J.PairwiseDisjoint (fun i => Metric.ball i (r i)) ∧
      (∀ i ∈ J, ∀ q, dist i q ≤ 10 * r i →
        r q ≤ 20 * r i ∧ T / 20 ≤ r i / ρ q) ∧
      Z ⊆ ⋃ i ∈ J, Metric.ball i (5 * r i) ∧
      ((∀ i ∈ J, ∀ z ∈ Z, ¬ (r i / 10 ≤ dist i z ∧ dist i z ≤ 10 * r i)) →
        Z ⊆ ⋃ i ∈ J, Metric.ball i (r i / 10)) from
      ⟨I, hfin, hmaxI, hdisj, hlocal', hcover, hann⟩)
end DifferentialGeometry.Geometry.Collapse
