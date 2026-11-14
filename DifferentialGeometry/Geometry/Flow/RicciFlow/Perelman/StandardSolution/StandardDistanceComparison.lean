module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderLimitRicci
public import DifferentialGeometry.Geometry.Metric.Distance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Monotonicity

@[expose] public section

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev StandardDistanceComparison.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.riemannianEDistOf_le_initial
    (S : PartialStandardSolution) {t : ℝ} (ht : t ∈ S.domain) (x y : StandardDistanceComparison.E3) :
    riemannianEDistOf (S.metric t) x y ≤ riemannianEDistOf Geometry.Neck.StandardCap.metric x y := by
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  have hslab : Icc 0 t ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos t htime.1).mpr htime.2
  have hreg : Ioo 0 t ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    intro s hs
    exact (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos s).mpr
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htime.2⟩
  have hanti := riemannianEDistOf_antitone_of_ricci_nonnegative
    S.toSolutionOn S.isSolutionOn htime.1 hslab hreg
    (fun s hs z v =>
      S.ricciTensor_nonnegative s (hslab ⟨hs.1.le, hs.2.le⟩) z v) x y
  have h := hanti ⟨le_rfl, htime.1⟩ ⟨htime.1, le_rfl⟩ htime.1
  simpa only [PartialStandardSolution.toSolutionOn_metric, S.initial] using h

theorem PartialStandardSolution.euclidean_ball_subset_riemannianBallOf
    (S : PartialStandardSolution) {t : ℝ} (ht : t ∈ S.domain) (p x : StandardDistanceComparison.E3) {R : ℝ}
    (hx : ‖x‖ ≤ R) :
    Metric.ball p 1 ⊆ riemannianBallOf (S.metric t) x (R + ‖p‖ + 1) := by
  intro y hy
  have hdist : dist y p < 1 := hy
  have hxy : dist x y < R + ‖p‖ + 1 := by
    have htri := dist_triangle x p y
    have hxp : dist x p ≤ ‖x‖ + ‖p‖ := dist_le_norm_add_norm x p
    rw [dist_comm p y] at htri
    linarith
  have h := (S.riemannianEDistOf_le_initial ht x y).trans (Geometry.Neck.StandardCap.edist_le_euclidean x y)
  exact h.trans_lt (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff (by have hR : 0 ≤ R := (norm_nonneg x).trans hx; positivity : 0 < R + ‖p‖ + 1)).mpr hxy)

end DifferentialGeometry.RicciFlow
