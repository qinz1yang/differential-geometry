module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.HorizontalChart
public import DifferentialGeometry.Analysis.Calculus.SqrtLipschitz
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Collapse.MetricRank.ThinOnlyRank

open DifferentialGeometry.Geometry.Collapse.MetricRank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric DifferentialGeometry.Geometry.Metric.Approximation
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def torusPlaneKleinerLott (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL2 : Λ.L 2 ≤ 2 * (R * δ)) (hLp : 4 * (R * δ⁻¹) ≤ FlatTorus.planePeriod Λ) (pt : E3) :
    @KleinerLottApproximation.KleinerLottApprox (DifferentialGeometry.FlatTorus.Tor Λ) (WithLp 2 (ℝ² × PUnit.{1}))
      ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) _ (DifferentialGeometry.FlatTorus.torPi Λ pt)
      (WithLp.toLp 2 ((0 : ℝ²), PUnit.unit)) δ := by
  refine kleinerLottApproxOfThinChart (D := Λ.L 2 / 2) hR hδ hδ1 (ell Λ pt)
    (ell_base Λ pt) (fun q hq q' hq' => ?_) (by linarith) (fun u hu => ?_)
  · exact ell_dist_bounds Λ pt q q' (r := R * δ⁻¹) (by linarith)
      (by rw [dist_comm]; exact hq) (by rw [dist_comm]; exact hq')
  · have hLp0 : 0 < FlatTorus.planePeriod Λ := lt_min (Λ.pos 0) (Λ.pos 1)
    obtain ⟨q, hq, hd⟩ := exists_ell_eq Λ pt u (by linarith)
    exact ⟨q, by rw [mem_ball, dist_comm]; exact lt_of_le_of_lt hd hu, hq⟩

theorem torRank_eq_two (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ}
    (hβ2 : 0 < β 2) (hβ2' : β 2 ≤ 1 / 50) (hβ3 : β 3 ≤ 3 / 20) (hL2 : Λ.L 2 ≤ R * β 2)
    (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (fun _ => hR) β p = 2 := by
  obtain ⟨pt, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hδ : 0 < β 2 / 2 := half_pos hβ2
  have hδ1 : β 2 / 2 < 1 := by linarith
  have hinv : (β 2 / 2)⁻¹ = 2 / β 2 := by field_simp
  have hf := torusPlaneKleinerLott Λ hR hδ hδ1 (by nlinarith) (by
    rw [hinv]
    calc 4 * (R * (2 / β 2)) = 8 * R / β 2 := by field_simp; ring
      _ ≤ _ := hLp) pt
  exact scaledSplittingRank_eq_two_of_thin_plane_only (D := 0) hf (fun _ _ => by simp)
    (by linarith) (by linarith) (by linarith) hβ3

theorem torStratum_two_eq_univ (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ}
    (hβ2 : 0 < β 2) (hβ2' : β 2 ≤ 1 / 50) (hβ3 : β 3 ≤ 3 / 20) (hL2 : Λ.L 2 ≤ R * β 2)
    (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ) :
    SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (fun _ => hR) β 2 = univ :=
  eq_univ_of_forall fun p => torRank_eq_two Λ hR hβ2 hβ2' hβ3 hL2 hLp p

theorem torStratum_ne_two_empty (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ}
    (hβ2 : 0 < β 2) (hβ2' : β 2 ≤ 1 / 50) (hβ3 : β 3 ≤ 3 / 20) (hL2 : Λ.L 2 ≤ R * β 2)
    (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ) {k : Fin 4} (hk : k ≠ 2) :
    SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (fun _ => hR) β k = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => hk (Fin.ext ?_)
  change SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (fun _ => hR) β p = k.val at hp
  rw [torRank_eq_two Λ hR hβ2 hβ2' hβ3 hL2 hLp p] at hp
  exact hp.symm

theorem torHasSplitting_two (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ}
    (hβ2 : 0 < β 2) (hβ2' : β 2 ≤ 1 / 50) (hβ3 : β 3 ≤ 3 / 20) (hL2 : Λ.L 2 ≤ R * β 2)
    (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    @SplittingRank.HasEuclideanSplitting.{0, 0} (DifferentialGeometry.FlatTorus.Tor Λ) ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) p 2
      (β 2) :=
  (((scaledSplittingRank_eq_iff (ρ := fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (hρ := fun _ => hR)).mp
    (torRank_eq_two Λ hR hβ2 hβ2' hβ3 hL2 hLp p)).2.1 (by norm_num))

theorem torNotEdge (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ}
    (hβ2 : 0 < β 2) (hβ2' : β 2 ≤ 1 / 50) (hβ3 : β 3 ≤ 3 / 20) (hL2 : Λ.L 2 ≤ R * β 2)
    (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ) {Δ b s : ℝ} (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7)
    (hbs : b + s ≤ 1 / 100) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    ¬ @isEdgePoint.{0, 0} (DifferentialGeometry.FlatTorus.Tor Λ) ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) p Δ b s :=
  @not_isEdgePoint_of_hasEuclideanSplitting_two.{0, 0} (DifferentialGeometry.FlatTorus.Tor Λ)
    ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) p (β 2) Δ b s (by linarith)
    (torHasSplitting_two Λ hR hβ2 hβ2' hβ3 hL2 hLp p) hb hs hbs

end DifferentialGeometry.Geometry.Collapse
