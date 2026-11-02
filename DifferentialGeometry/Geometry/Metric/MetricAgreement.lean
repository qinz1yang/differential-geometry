import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Topology.FirstExit

set_option autoImplicit false
noncomputable section

open Set Filter Manifold Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem ball_subset_of_eqOn_open
    (g g' : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (heq : ∀ x ∈ U, g.inner x = g'.inner x)
    (q : M) {R : ℝ} (hR : 0 < R) (hball : riemannianBallOf g q R ⊆ U) :
    riemannianBallOf g' q R ⊆ riemannianBallOf g q R := by
  intro y hy
  by_contra hnot
  have hyR : ENNReal.ofReal R ≤ riemannianEDistOf (I := I) g q y := le_of_not_gt hnot
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (I := I) (g := g') hy
  have hqU : q ∈ U := hball (by
    change riemannianEDistOf (I := I) g q q < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR)
  by_cases hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U
  · have hlen_eq : metricPathELength (I := I) g' γ 0 1 =
        metricPathELength (I := I) g γ 0 1 :=
      metricPathELength_congr (I := I) g g'
        (fun t ht => (heq (γ t) (hstay t ⟨ht.1.le, ht.2.le⟩)).symm)
    have hdist := edistOf_le_metricPathELength (I := I) g (by norm_num : (0 : ℝ) ≤ 1) hγ
    rw [hγ0, hγ1, ← hlen_eq] at hdist
    exact (not_lt_of_ge hyR) (hdist.trans_lt hlen)
  · push Not at hstay
    obtain ⟨b, hbIcc, hbU⟩ := hstay
    have hbpos : 0 < b := by
      rcases lt_or_eq_of_le hbIcc.1 with hb | hb
      · exact hb
      · exfalso
        apply hbU
        rw [← hb, hγ0]
        exact hqU
    obtain ⟨τ, hτ, hbefore, hfront⟩ :=
      exists_first_exit_frontier_of_not_mem_interior (K := U) hbpos
        (hγ.continuousOn.mono (Icc_subset_Icc le_rfl hbIcc.2))
        (by simpa only [hγ0, hU.interior_eq] using hqU)
        (by simpa only [hU.interior_eq] using hbU)
    have hτ1 : τ ≤ 1 := hτ.2.trans hbIcc.2
    have hτU : γ τ ∉ U := by
      intro hmem
      exact hfront.2 (by simpa only [hU.interior_eq] using hmem)
    have hdistR : ENNReal.ofReal R ≤ riemannianEDistOf (I := I) g q (γ τ) := by
      apply le_of_not_gt
      intro hlt
      exact hτU (hball hlt)
    have hmemIoo : ∀ t ∈ Ioo (0 : ℝ) τ, γ t ∈ U := by
      intro t ht
      simpa only [hU.interior_eq] using hbefore t ⟨ht.1.le, ht.2⟩
    have hlen_eq : metricPathELength (I := I) g' γ 0 τ =
        metricPathELength (I := I) g γ 0 τ :=
      metricPathELength_congr (I := I) g g'
        (fun t ht => (heq (γ t) (hmemIoo t ht)).symm)
    have hprefix := edistOf_le_metricPathELength (I := I) g hτ.1.le
      (hγ.mono (Icc_subset_Icc le_rfl hτ1))
    rw [hγ0] at hprefix
    have hprefix' : riemannianEDistOf (I := I) g q (γ τ) ≤
        metricPathELength (I := I) g' γ 0 τ := by
      rw [hlen_eq]
      exact hprefix
    have hmono : metricPathELength (I := I) g' γ 0 τ ≤
        metricPathELength (I := I) g' γ 0 1 :=
      metricPathELength_mono (I := I) g' γ le_rfl hτ1
    exact (not_lt_of_ge (hdistR.trans (hprefix'.trans hmono))) hlen

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem ball_subset_of_eqOn_open_of_ball_subset
    (g g' : SmoothRiemannianMetric I M) {U : Set M} (_hU : IsOpen U)
    (heq : ∀ x ∈ U, g.inner x = g'.inner x)
    (q : M) {R : ℝ} (_hR : 0 < R) (hball : riemannianBallOf g q R ⊆ U) :
    riemannianBallOf g q R ⊆ riemannianBallOf g' q R := by
  intro y hy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (I := I) (g := g) hy
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    apply hball
    change riemannianEDistOf (I := I) g q (γ t) < ENNReal.ofReal R
    have hpre := edistOf_le_metricPathELength (I := I) g ht.1
      (hγ.mono (Icc_subset_Icc le_rfl ht.2))
    rw [hγ0] at hpre
    exact (hpre.trans (metricPathELength_mono (I := I) g γ le_rfl ht.2)).trans_lt hlen
  have hlen_eq : metricPathELength (I := I) g γ 0 1 =
      metricPathELength (I := I) g' γ 0 1 :=
    metricPathELength_congr (I := I) g' g
      (fun t ht => heq (γ t) (hmem t ⟨ht.1.le, ht.2.le⟩))
  have hdist := edistOf_le_metricPathELength (I := I) g' (by norm_num : (0 : ℝ) ≤ 1) hγ
  rw [hγ0, hγ1, ← hlen_eq] at hdist
  exact hdist.trans_lt hlen

theorem ball_eq_and_bounds_transfer_of_eqOn_ball
    (g g' : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (heq : ∀ x ∈ U, g.inner x = g'.inner x) (q : M) {R : ℝ} (hR : 0 ≤ R)
    (hball : riemannianBallOf g q R ⊆ U) :
    riemannianBallOf g' q R = riemannianBallOf g q R ∧
      riemannianVolumeMeasure I M g' (riemannianBallOf g' q R) =
        riemannianVolumeMeasure I M g (riemannianBallOf g q R) ∧
      (∀ κ, (∀ y ∈ riemannianBallOf g q R, SectionalBoundedBelowAt g y κ) →
        ∀ y ∈ riemannianBallOf g' q R, SectionalBoundedBelowAt g' y κ) := by
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · have hg : riemannianBallOf g q R = ∅ := by
      subst R
      ext x
      simp [riemannianBallOf]
    have hg' : riemannianBallOf g' q R = ∅ := by
      subst R
      ext x
      simp [riemannianBallOf]
    refine ⟨hg'.trans hg.symm, ?_, ?_⟩
    · simp [hg', hg]
    · intro κ hsec y hy
      rw [hg'] at hy
      exact absurd hy (by simp)
  · have hge : riemannianBallOf g' q R = riemannianBallOf g q R := by
      exact Set.Subset.antisymm
        (ball_subset_of_eqOn_open g g' hU heq q hRpos hball)
        (ball_subset_of_eqOn_open_of_ball_subset g g' hU heq q hRpos hball)
    refine ⟨hge, ?_, ?_⟩
    · have hball_open : IsOpen (riemannianBallOf g q R) :=
        isOpen_lt (continuous_riemannianEDist (I := I) g q) continuous_const
      rw [hge]
      exact (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.riemannianVolumeMeasure_apply_eq_of_inner_eqOn
        g g' hball_open.measurableSet
        (fun z hz v => congrArg (fun T => T v v) (heq z (hball hz)))).symm
    · intro κ hsec y hy
      have hy' : y ∈ riemannianBallOf g q R := by
        rwa [hge] at hy
      exact (sectionalBoundedBelowAt_congr_metric (I := I) (K := κ) g g' hU
        (fun x hx => (heq x hx).symm) (hball hy')).mpr (hsec y hy')

end DifferentialGeometry.Geometry.Metric
