module

public import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
public import DifferentialGeometry.Geometry.Metric.Family.LocalEquivalence
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.Metric.CompactUniformity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M]

theorem eventually_ball_subset_of_terminal_ball
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {T : ℝ}
    (hT : T ∈ J) (hleft : J ∈ 𝓝[<] T)
    (hcont : DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 J
      (fun t x => DifferentialGeometry.Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (p : M) (U : Set M) {rho R : ℝ} (hrho : 0 < rho) (hrhoR : rho < R)
    (hcompact : IsCompact (riemannianClosedBallOf (g T) p R))
    (hU : riemannianBallOf (g T) p R ⊆ U) :
    ∀ᶠ t in 𝓝[<] T, riemannianBallOf (g t) p rho ⊆ U := by
  classical
  have hR : 0 < R := hrho.trans hrhoR
  let q : ℝ := (rho + R) / (2 * R)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    linarith
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hcmp := DifferentialGeometry.Geometry.Curvature.eventually_metric_comparison_on_compact
    g hcont hT hcompact (c := q ^ 2) (C := 2) hq2 (by norm_num)
  have hcmp' : ∀ᶠ t in 𝓝[<] T,
      ∀ x ∈ riemannianClosedBallOf (g T) p R, ∀ v : TangentSpace I x,
        q ^ 2 * (g T).inner x v v ≤ (g t).inner x v v := by
    rw [Filter.eventually_iff] at hcmp ⊢
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hcmp ⊢
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hleft
    obtain ⟨u, hu, hsub⟩ := hcmp
    obtain ⟨w, hw, hwD⟩ := hleft
    refine ⟨u ∩ w, inter_mem hu hw, ?_⟩
    intro t ht
    exact fun x hx v => (hsub ⟨ht.1.1, hwD ⟨ht.1.2, ht.2⟩⟩ x hx v).1
  filter_upwards [hcmp'] with t hcmp_t
  intro x hx
  have hqR : q * R = (rho + R) / 2 := by
    dsimp only [q]
    field_simp
  have hdistq : riemannianEDistOf (g t) p x < ENNReal.ofReal (q * R) := by
    rw [hqR]
    exact hx.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hbound : ∀ y : M, riemannianEDistOf (g T) p y ≤ ENNReal.ofReal R →
      ∀ v : TangentSpace I y, q ^ 2 * (g T).inner y v v ≤ (g t).inner y v v := by
    intro y hy v
    exact hcmp_t y hy v
  have hlow := DifferentialGeometry.Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
    (g := g T) (h := g t) p x hq0 hbound hdistq
  have hfin : riemannianEDistOf (g t) p x ≠ ⊤ := ne_top_of_lt hx
  have hreal : (riemannianEDistOf (g t) p x).toReal < rho :=
    ENNReal.toReal_lt_of_lt_ofReal hx
  have hqbound : (riemannianEDistOf (g t) p x).toReal / q < rho / q := by
    exact div_lt_div_of_pos_right hreal hq0
  have hrhoq : rho / q < (rho + R) / 2 := by
    dsimp only [q]
    field_simp
    nlinarith [sq_nonneg (R - rho)]
  have hfinal : riemannianEDistOf (g T) p x < ENNReal.ofReal ((rho + R) / 2) := by
    refine hlow.trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hqbound.trans hrhoq)
  have hKsub : riemannianClosedBallOf (g T) p ((rho + R) / 2) ⊆ U := by
    intro y hy
    exact hU (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)))
  exact hKsub hfinal.le

end DifferentialGeometry.Geometry.Metric
