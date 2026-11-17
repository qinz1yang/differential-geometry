module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open Filter Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureRadius_le_of_negative_plane (g : SmoothRiemannianMetric I M) {p q : M}
    {s κ : ℝ} (hs : 0 < s) (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal s)
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hκ : (s ^ 2)⁻¹ < κ)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -κ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≤ ENNReal.ofReal s := by
  apply curvatureRadius_le_of_not_sectionalBoundedBelowAt g hs hq
  intro hsec
  have h := hsec v w
  nlinarith

theorem curvatureRadius_lt_three_of_negative_plane (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p)
    (hgram : 0 < g.inner p v v * g.inner p w w - g.inner p v w ^ 2)
    (hneg : metricRm04StandardAt g p v w w v ≤
      -(1 / 8) * (g.inner p v v * g.inner p w w - g.inner p v w ^ 2)) :
    curvatureRadius g p < 3 := by
  have h := curvatureRadius_le_of_negative_plane g (p := p) (s := 29 / 10) (by norm_num)
    (by rw [riemannianEDistOf_self]; exact zero_le) v w hgram (by norm_num) hneg
  refine h.trans_lt ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

theorem curvatureRadius_ne_top_of_negative_plane (g : SmoothRiemannianMetric I M)
    {p q : M} {D : ℝ} (hD : 0 ≤ D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≠ ⊤ := by
  have h3 : curvatureRadius g p ≤ ENNReal.ofReal (D + 3) := by
    have hs : (0 : ℝ) < D + 3 := by linarith
    apply curvatureRadius_le_of_negative_plane g hs
      (hq.trans (ENNReal.ofReal_le_ofReal (by linarith))) v w hgram _ hneg
    have h9 : (9 : ℝ) ≤ (D + 3) ^ 2 := by nlinarith
    calc ((D + 3) ^ 2)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
      _ < 1 / 8 := by norm_num
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3

end DifferentialGeometry.Geometry.Riemannian
