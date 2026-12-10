module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.MovingShi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.InitialTimeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticWindow
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs

public section

noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.StaticCap
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

theorem metric_cp_convergence_on_standard_cap_on_vanishing_intervals
    (D r R : ℝ) (hrR : r < R) (hRD : R ≤ D) (N : ℕ)
    (J : ℕ → Analysis.TimeInterval.RealTimeInterval) (age error : ℕ → ℝ)
    (hage : ∀ n, 0 ≤ age n) (hagelim : Tendsto age atTop (𝓝 0))
    (herror : ∀ n, 0 ≤ error n ∧ error n ≤ 1 / 2)
    (herrorlim : Tendsto error atTop (𝓝 0))
    (S : ℕ → SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (J n))
    (hcarrier : ∀ n, Icc 0 (age n) ⊆ (J n).carrier)
    (hregular : ∀ n, Ioo 0 (age n) ⊆ (J n).regular)
    (hgram : ∀ n (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S n).metric q.1) p q.2 i j)
        (Icc 0 (age n) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet))
    (hinitial : ∀ n j, j ≤ N → ∀ x : standardCapWindow D, ‖x.val‖ < R →
      metricDerivNorm j ((S n).metric 0) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) x ≤ error n)
    (C : ℕ → ℝ)
    (hcurv : ∀ n j, j ≤ N → ∀ t ∈ Icc 0 (age n), ∀ x : standardCapWindow D,
      ‖x.val‖ < R → CurvatureOperator.Derivatives.curvDerivNorm j ((S n).metric t) x ≤ C j) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 (age n),
      metricDerivNormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
        ((S n).metric t) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < epsilon := by
  let U : Set (standardCapWindow D) := {x | ‖x.val‖ < R}
  let V : Set (standardCapWindow D) := {x | ‖x.val‖ ≤ r}
  let gRef := DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hVU : V ⊆ U := fun _ hx => hx.trans_lt hrR
  have hV : IsCompact V := by
    have hc : IsCompact {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ ≤ r} := by
      simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) r
    exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by
      intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      change ‖x‖ < D + 1
      change ‖x‖ ≤ r at hx
      linarith)
  obtain ⟨K, hK, hRic⟩ := exists_movingShiBoundOn_constant_of_curvature_derivative_bounds
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D) N C
  apply metric_cp_convergence_on_vanishing_intervals_of_finite_ricci_bounds U hU gRef N
    (Λ := 2) (by norm_num) hK
    (fun _ => 1 / 2) (by intros; norm_num) J age hage hagelim hcarrier hregular S hS hgram
    ?_ ?_ (fun n => hRic (fun _ t => (S n).metric t) U 0 (age n)
      (fun j hj _ t ht x hx => hcurv n j hj t ht x hx)) hV hVU ?_
  · intro n
    refine ⟨by norm_num, ?_⟩
    intro x hx v
    have hb := inner_bounds_of_metricDerivNorm_le gRef ((S n).metric 0) x
      ((hinitial n 0 (Nat.zero_le N) x hx).trans (herror n).2) v
    have hn := metric_inner_self_nonneg gRef x v
    constructor
    · simpa only [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hb.1
    · linarith [hb.2]
  · intro n j hj hjN x hx
    have hb := Convergence.CovariantDerivative.covNorm_le_add j ((S n).metric 0) gRef gRef x
    have hz : Convergence.CovariantDerivative.Bounds.metricCovDerivNorm j gRef gRef x = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact Convergence.CovariantDerivative.covNorm_self_succ gRef k x
    rw [hz, zero_add] at hb
    exact hb.trans ((hinitial n j hjN x hx).trans (herror n).2)
  · intro epsilon hepsilon
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (herrorlim.eventually (Iio_mem_nhds hepsilon))
    refine ⟨n₀, fun n hn => ?_⟩
    exact (Convergence.Time.metricDerivNormSupOn_le_of_forall V N _ _ _ (error n) (herror n).1
      (fun j hj x hx => hinitial n j hj x (hVU hx))).trans_lt (hn₀ n hn)

theorem metric_cp_convergence_on_standard_cap_at_vanishing_age
    (D r R : ℝ) (hrR : r < R) (hRD : R ≤ D) (N : ℕ)
    (J : ℕ → Analysis.TimeInterval.RealTimeInterval) (age error : ℕ → ℝ)
    (hage : ∀ n, 0 ≤ age n) (hagelim : Tendsto age atTop (𝓝 0))
    (herror : ∀ n, 0 ≤ error n ∧ error n ≤ 1 / 2)
    (herrorlim : Tendsto error atTop (𝓝 0))
    (S : ℕ → SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (J n))
    (hcarrier : ∀ n, Icc 0 (age n) ⊆ (J n).carrier)
    (hregular : ∀ n, Ioo 0 (age n) ⊆ (J n).regular)
    (hgram : ∀ n (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S n).metric q.1) p q.2 i j)
        (Icc 0 (age n) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet))
    (hinitial : ∀ n j, j ≤ N → ∀ x : standardCapWindow D, ‖x.val‖ < R →
      metricDerivNorm j ((S n).metric 0) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) x ≤ error n)
    (C : ℕ → ℝ)
    (hcurv : ∀ n j, j ≤ N → ∀ t ∈ Icc 0 (age n), ∀ x : standardCapWindow D,
      ‖x.val‖ < R → CurvatureOperator.Derivatives.curvDerivNorm j ((S n).metric t) x ≤ C j) :
    MetricCPConvergenceOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
      (fun n => (S n).metric (age n))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) := by
  intro epsilon hepsilon
  obtain ⟨n₀, hn₀⟩ := metric_cp_convergence_on_standard_cap_on_vanishing_intervals
    D r R hrR hRD N J age error hage hagelim herror herrorlim S hS hcarrier hregular hgram
    hinitial C hcurv epsilon hepsilon
  exact ⟨n₀, fun n hn => hn₀ n hn (age n) ⟨hage n, le_rfl⟩⟩

universe u

theorem metric_cp_convergence_on_insertion_window_on_vanishing_intervals
    (D r R : ℝ) (hrR : r < R) (hRD : R ≤ D) (N : ℕ)
    (P : ℕ → Type u) [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (P n)]
    [∀ n, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (P n)] [∀ n, T2Space (P n)]
    (g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (P n)) (x : ∀ n, P n)
    (delta : ℕ → ℝ) (order m : ℕ → ℕ)
    (datum : ∀ n, normalizedDatum (g n) (x n) (delta n) (order n))
    (A error : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (w : ∀ n, CanonicalStaticInsertionWitness (datum n) (A n) (hA n) D (m n) (error n))
    (hm : ∀ n, N ≤ m n) (herror : ∀ n, error n ≤ 1 / 2)
    (herrorlim : Tendsto error atTop (𝓝 0))
    (J : ℕ → Analysis.TimeInterval.RealTimeInterval) (age : ℕ → ℝ)
    (hage : ∀ n, 0 ≤ age n) (hagelim : Tendsto age atTop (𝓝 0))
    (S : ℕ → SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (J n))
    (hcarrier : ∀ n, Icc 0 (age n) ⊆ (J n).carrier)
    (hregular : ∀ n, Ioo 0 (age n) ⊆ (J n).regular)
    (hzero : ∀ n, (S n).metric 0 = (w n).windowMetric)
    (hgram : ∀ n (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S n).metric q.1) p q.2 i j)
        (Icc 0 (age n) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet))
    (C : ℕ → ℝ)
    (hcurv : ∀ n j, j ≤ N → ∀ t ∈ Icc 0 (age n), ∀ p : standardCapWindow D,
      ‖p.val‖ < R → CurvatureOperator.Derivatives.curvDerivNorm j ((S n).metric t) p ≤ C j) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 (age n),
      metricDerivNormSupOn {p : standardCapWindow D | ‖p.val‖ ≤ r} N
        ((S n).metric t) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < epsilon := by
  apply metric_cp_convergence_on_standard_cap_on_vanishing_intervals D r R hrR hRD N J age error
    hage hagelim (fun n => ⟨(w n).accuracy_pos.le, herror n⟩) herrorlim
    S hS hcarrier hregular hgram ?_ C hcurv
  intro n j hj p hp
  rw [hzero n]
  have hclose := (w n).properties.window_close
  change metricDerivENormSupOn
    {p : standardCapWindow D | (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 p.val).toReal < D} (m n)
    (w n).windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal (error n) at hclose
  simp only [StandardCap.distance_zero] at hclose
  exact (DifferentialGeometry.Geometry.Metric.metricDerivNorm_lt_of_sup_lt
    _ _ _ _ _ hclose (hj.trans (hm n)) (hp.trans_le hRD)).le

theorem metric_cp_convergence_on_insertion_window_at_vanishing_age
    (D r R : ℝ) (hrR : r < R) (hRD : R ≤ D) (N : ℕ)
    (P : ℕ → Type u) [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (P n)]
    [∀ n, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (P n)] [∀ n, T2Space (P n)]
    (g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (P n)) (x : ∀ n, P n)
    (delta : ℕ → ℝ) (order m : ℕ → ℕ)
    (datum : ∀ n, normalizedDatum (g n) (x n) (delta n) (order n))
    (A error : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (w : ∀ n, CanonicalStaticInsertionWitness (datum n) (A n) (hA n) D (m n) (error n))
    (hm : ∀ n, N ≤ m n) (herror : ∀ n, error n ≤ 1 / 2)
    (herrorlim : Tendsto error atTop (𝓝 0))
    (J : ℕ → Analysis.TimeInterval.RealTimeInterval) (age : ℕ → ℝ)
    (hage : ∀ n, 0 ≤ age n) (hagelim : Tendsto age atTop (𝓝 0))
    (S : ℕ → SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (J n))
    (hcarrier : ∀ n, Icc 0 (age n) ⊆ (J n).carrier)
    (hregular : ∀ n, Ioo 0 (age n) ⊆ (J n).regular)
    (hzero : ∀ n, (S n).metric 0 = (w n).windowMetric)
    (hgram : ∀ n (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S n).metric q.1) p q.2 i j)
        (Icc 0 (age n) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet))
    (C : ℕ → ℝ)
    (hcurv : ∀ n j, j ≤ N → ∀ t ∈ Icc 0 (age n), ∀ p : standardCapWindow D,
      ‖p.val‖ < R → CurvatureOperator.Derivatives.curvDerivNorm j ((S n).metric t) p ≤ C j) :
    MetricCPConvergenceOn {p : standardCapWindow D | ‖p.val‖ ≤ r} N
      (fun n => (S n).metric (age n))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) := by
  intro epsilon hepsilon
  obtain ⟨n₀, hn₀⟩ := metric_cp_convergence_on_insertion_window_on_vanishing_intervals
    D r R hrR hRD N P g x delta order m datum A error hA w hm herror herrorlim J age hage hagelim
    S hS hcarrier hregular hzero hgram C hcurv epsilon hepsilon
  exact ⟨n₀, fun n hn => hn₀ n hn (age n) ⟨hage n, le_rfl⟩⟩

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
