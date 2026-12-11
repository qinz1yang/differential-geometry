module

public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Analysis.ODE.Flow.Growth
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalizedGradientSmoothing
public import DifferentialGeometry.Geometry.Comparison.Distortion
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirectionsSingleton
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.RiemannianHinge
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardPatch
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.BandProduct
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Topology.LevelSet.BandProduct
public import DifferentialGeometry.Topology.LevelSet.FlowBand
public import DifferentialGeometry.Topology.Surface.Recognition.RegularLevelCircle
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.IsLUB

open DifferentialGeometry.Topology.LevelSet

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.FiniteSoul

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

section FarPointDirectionsSource

open DifferentialGeometry.Geometry.Comparison.Toponogov

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞ω} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))

theorem inner_neg_lt_of_one_add_inner_lt_finite (x : M) {v v' w : TangentSpace I x} {c : ℝ}
    (hc : c ≤ 1 / 32) (hv : g.inner x v v = 1) (hv' : g.inner x v' v' = 1)
    (hw : g.inner x w w = 1) (h : 1 + g.inner x v w < c) (h' : 1 + g.inner x v' w < c) :
    g.inner x (-v) v' < -(7 / 8) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hn (z : TangentSpace I x) (hz : g.inner x z z = 1) : ‖z‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact (congrArg Real.sqrt hz).trans Real.sqrt_one
  exact Analysis.inner_neg_lt_of_one_add_inner_lt hc (hn v hv) (hn v' hv') (hn w hw) h h'

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞} (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))

theorem inner_le_cos_metricComparisonAngle_finite (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {x z₀ x' : M} (hz₀ : z₀ ≠ x) (hx' : x' ≠ x) {v w : E}
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvz : g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M) = z₀)
    (hwx : g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M) = x') :
    g.inner x v w ≤ Real.cos (metricComparisonAngle z₀ x x') := by
  have ha : 0 < dist z₀ x := dist_pos.mpr hz₀
  have hb : 0 < dist x' x := dist_pos.mpr hx'
  have hminA : dist x (g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M)) = dist z₀ x := by
    rw [hvz, dist_comm]
  have hminB : dist x (g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M)) = dist x' x := by
    rw [hwx, dist_comm]
  have h := DifferentialGeometry.Geometry.Comparison.FiniteMetric.comparisonAngle_le_arccos_inner_finite
    g hr hnorm x v w ha hb hv hw hminA hminB hsec
  rw [hvz, hwx] at h
  have hcs := Comparison.DistanceSmoothing.abs_finite_inner_le g x v w
  rw [hv, hw, Real.sqrt_one, one_mul] at hcs
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngle_mem_Icc _ _ _).1
    (Real.arccos_le_pi _) h
  rw [Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2] at hcos
  rwa [metricComparisonAngle, dist_comm x z₀, dist_comm x x']

theorem inner_le_comparisonCosine_finite (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {x z₀ x' : M} (hz₀ : z₀ ≠ x) (hx' : x' ≠ x) {v w : E}
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvz : g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M) = z₀)
    (hwx : g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M) = x') :
    g.inner x v w ≤ comparisonCosine (dist x z₀) (dist x x') (dist z₀ x') := by
  have h := inner_le_cos_metricComparisonAngle_finite g hr hnorm hsec hz₀ hx' hv hw hvz hwx
  have ha : 0 < dist x z₀ := dist_pos.mpr hz₀.symm
  have hb : 0 < dist x x' := dist_pos.mpr hx'.symm
  have hlow : |dist x z₀ - dist x x'| ≤ dist z₀ x' := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle x z₀ x', dist_comm z₀ x]
    · linarith [dist_triangle z₀ x' x, dist_comm x' x, dist_comm z₀ x]
  have hup : dist z₀ x' ≤ dist x z₀ + dist x x' := by
    linarith [dist_triangle z₀ x x', dist_comm z₀ x]
  rwa [metricComparisonAngle, cos_comparisonAngle ha hb hlow hup] at h

theorem one_add_inner_lt_of_farPoint_comparison (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ x x' : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hx' : dist z₀ x' = 19 / 2) (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v w : E}
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvz : g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M) = z₀)
    (hwx : g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M) = x') :
    1 + g.inner x v w < 300 * δ := by
  have hz₀ : z₀ ≠ x := fun h => by rw [h, dist_self] at hx₁; norm_num at hx₁
  have hxx' : x' ≠ x := fun h => by rw [h] at hx'; linarith
  have h := inner_le_cos_metricComparisonAngle_finite g hr hnorm hsec hz₀ hxx' hv hw hvz hwx
  have hk := one_add_cos_metricComparisonAngle_lt hδ hδ' hq0 hqnn hdist hx' hx₁ hx₂
  linarith

theorem sqrt_inner_sub_lt_of_farPoint_comparison (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ x x' : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hx' : dist z₀ x' = 19 / 2) (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' w : E}
    (hv : g.inner x v v = 1) (hv' : g.inner x v' v' = 1) (hw : g.inner x w w = 1)
    (hvz : g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M) = z₀)
    (hv'z : g.expMap (⟨x, dist z₀ x • v'⟩ : TangentBundle I M) = z₀)
    (hwx : g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M) = x') :
    Real.sqrt (g.inner x (v - v') (v - v')) < 2 * Real.sqrt (600 * δ) := by
  have h := one_add_inner_lt_of_farPoint_comparison g hr hnorm hsec hδ hδ' hq0 hqnn hdist hx' hx₁ hx₂
    hv hw hvz hwx
  have h' := one_add_inner_lt_of_farPoint_comparison g hr hnorm hsec hδ hδ' hq0 hqnn hdist hx' hx₁ hx₂
    hv' hw hv'z hwx
  have hk := SmoothRiemannianMetric.sqrt_inner_sub_lt_of_one_add_inner_lt_finite g x hv hv' hw h h'
  rwa [← mul_assoc, show (2 : ℝ) * 300 = 600 by norm_num] at hk

theorem inner_neg_lt_of_farPoint_comparison (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ x x' : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hx' : dist z₀ x' = 19 / 2) (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' w : E}
    (hv : g.inner x v v = 1) (hv' : g.inner x v' v' = 1) (hw : g.inner x w w = 1)
    (hvz : g.expMap (⟨x, dist z₀ x • v⟩ : TangentBundle I M) = z₀)
    (hv'z : g.expMap (⟨x, dist z₀ x • v'⟩ : TangentBundle I M) = z₀)
    (hwx : g.expMap (⟨x, dist x' x • w⟩ : TangentBundle I M) = x') :
    g.inner x (-v) v' < -(7 / 8) := by
  have hδ1 : δ < 1 / 1000 := by linarith
  have h := one_add_inner_lt_of_farPoint_comparison g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hx' hx₁ hx₂
    hv hw hvz hwx
  have h' := one_add_inner_lt_of_farPoint_comparison g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hx' hx₁ hx₂
    hv' hw hv'z hwx
  exact inner_neg_lt_of_one_add_inner_lt_finite g x (by linarith) hv hv' hw h h'

end FarPointDirectionsSource

section FarPointBandBindingSource

open DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

omit [SigmaCompactSpace M] in
theorem exists_farPoint_unit_speed_segment
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : δ < 1 / 4) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) :
    ∃ u : E, g.inner z₀ u u = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) (19 / 2), ∀ t ∈ Icc (0 : ℝ) (19 / 2),
        dist (g.expMap (⟨z₀, s • u⟩ : TangentBundle I M))
          (g.expMap (⟨z₀, t • u⟩ : TangentBundle I M)) = |s - t|) ∧
      g.expMap (⟨z₀, (0 : ℝ) • u⟩ : TangentBundle I M) = z₀ := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  obtain ⟨y, hyB, hqy⟩ := hdense 10 ⟨by norm_num, le_rfl⟩
  have hz₀ : z₀ ∈ closedBall z₀ 10 := mem_closedBall_self (by norm_num)
  have h1 := abs_le.mp (hdist z₀ hz₀ y hyB)
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn y hyB)] at h1
  have h2 := abs_le.mp hqy
  have hfar : 19 / 2 ≤ dist z₀ y := by linarith [h1.2, h2.1]
  obtain ⟨u, hu, hiso, -⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm z₀ y
  refine ⟨u, hu, fun s hs t ht => hiso s ⟨hs.1, hs.2.trans hfar⟩ t ⟨ht.1, ht.2.trans hfar⟩, ?_⟩
  have h3 := g.expMap_smul_eq_proj_geodesicFlow hr1 z₀ u 0 (by rw [hD]; exact mem_univ _)
  rw [g.geodesicFlow_zero hr1] at h3
  exact h3

theorem inner_neg_lt_of_farPoint_band
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {x : M}
    (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' : TangentSpace I x}
    (hv : v ∈ g.finiteMinimizingDirectionsTo {z₀} x)
    (hv' : v' ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    g.inner x (-(v : E)) v' < -(7 / 8) := by
  obtain ⟨u, -, hiso, h0⟩ := exists_farPoint_unit_speed_segment g hr hnorm (by linarith) hq0 hqnn hdist hdense
  set x' := g.expMap (⟨z₀, (19 / 2 : ℝ) • u⟩ : TangentBundle I M) with hx'def
  have hx' : dist z₀ x' = 19 / 2 := by
    have := hiso 0 ⟨le_rfl, by norm_num⟩ (19 / 2) ⟨by norm_num, le_rfl⟩
    rw [h0] at this
    rw [this]; norm_num
  obtain ⟨w, hw, -, hwx⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x x'
  rw [dist_comm] at hwx
  obtain ⟨hv1, hvz⟩ := Bundle.ContMDiffRiemannianMetric.expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv
  obtain ⟨hv'1, hv'z⟩ := Bundle.ContMDiffRiemannianMetric.expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv'
  exact inner_neg_lt_of_farPoint_comparison g (one_le_two.trans hr) hnorm hsec hδ hδ' hq0 hqnn hdist hx'
    hx₁ hx₂ hv1 hv'1 hw hvz hv'z hwx

theorem sqrt_inner_sub_lt_of_farPoint_band
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {x : M}
    (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) {v v' : TangentSpace I x}
    (hv : v ∈ g.finiteMinimizingDirectionsTo {z₀} x)
    (hv' : v' ∈ g.finiteMinimizingDirectionsTo {z₀} x) :
    Real.sqrt (g.inner x ((v : E) - v') ((v : E) - v')) < 2 * Real.sqrt (600 * δ) := by
  obtain ⟨u, -, hiso, h0⟩ := exists_farPoint_unit_speed_segment g hr hnorm (by linarith) hq0 hqnn hdist hdense
  set x' := g.expMap (⟨z₀, (19 / 2 : ℝ) • u⟩ : TangentBundle I M) with hx'def
  have hx' : dist z₀ x' = 19 / 2 := by
    have := hiso 0 ⟨le_rfl, by norm_num⟩ (19 / 2) ⟨by norm_num, le_rfl⟩
    rw [h0] at this
    rw [this]; norm_num
  obtain ⟨w, hw, -, hwx⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x x'
  rw [dist_comm] at hwx
  obtain ⟨hv1, hvz⟩ := Bundle.ContMDiffRiemannianMetric.expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv
  obtain ⟨hv'1, hv'z⟩ := Bundle.ContMDiffRiemannianMetric.expMap_eq_of_mem_finiteMinimizingDirectionsTo_singleton g hv'
  exact sqrt_inner_sub_lt_of_farPoint_comparison g (one_le_two.trans hr) hnorm hsec hδ hδ' hq0 hqnn
    hdist hx' hx₁ hx₂ hv1 hv'1 hw hvz hv'z hwx

end FarPointBandBindingSource

section DistanceLevelGeometrySource

open DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞}

theorem exists_outward_field_of_farPoint
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ O : Set M, IsOpen O ∧ (fun x => infDist x ({z₀} : Set M)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4) ⊆ O ∧
        (∀ x ∈ O, ∀ u ∈ g.finiteMinimizingDirectionsTo ({z₀} : Set M) x, g.inner x (V x) u < -(3 / 4)) ∧
      ∃ Φ : ℝ → M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        (∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ O ∩ ({z₀} : Set M)ᶜ) →
          infDist x ({z₀} : Set M) + 3 / 4 * t ≤ infDist (Φ t x) ({z₀} : Set M)) ∧
        ContinuousOn (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) p.1 p.2)
          (((fun x => infDist x ({z₀} : Set M)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4)) ×ˢ Icc (1 / 2 : ℝ) (37 / 4)) ∧
        (∀ x, infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4) → ∀ s ∈ Icc (1 / 2 : ℝ) (37 / 4),
          infDist (Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) x s) x) ({z₀} : Set M) = s ∧
          (∀ u ∈ uIcc 0 (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) x s),
            infDist (Φ u x) ({z₀} : Set M) ∈ uIcc (infDist x ({z₀} : Set M)) s) ∧
          3 / 4 * |Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) x s| ≤ |s - infDist x ({z₀} : Set M)| ∧
          ∀ t, (∀ u ∈ uIcc 0 t, Φ u x ∈ O ∩ ({z₀} : Set M)ᶜ) → infDist (Φ t x) ({z₀} : Set M) = s →
            Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) x s = t) ∧
        ∃ e : ({x : M // infDist x ({z₀} : Set M) = 5} × Icc (1 / 2 : ℝ) (37 / 4)) ≃ₜ {x : M // infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4)},
          (∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) p.1 p.2) p.1) ∧
          (∀ y, ((e.symm y).1 : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x ({z₀} : Set M)) y 5) y) ∧
          (∀ y, ((e.symm y).2 : ℝ) = infDist (y : M) ({z₀} : Set M)) ∧
          (∀ p, infDist (e p : M) ({z₀} : Set M) = p.2) ∧
          ∀ x : {x : M // infDist x ({z₀} : Set M) = 5}, (e (x, ⟨5, by norm_num, by norm_num⟩) : M) = x := by
  have hA : IsClosed ((fun x => infDist x ({z₀} : Set M)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4)) :=
    isClosed_Icc.preimage (continuous_infDist_pt _)
  have hne : ∀ x, (g.finiteMinimizingDirectionsTo ({z₀} : Set M) x).Nonempty := fun x =>
    (g.finiteMinimizingDirectionsTo_nonempty_isCompact hr hnorm isClosed_singleton
      (singleton_nonempty z₀) x).1
  choose v hv using hne
  have hwunit : ∀ x ∈ (fun x => infDist x ({z₀} : Set M)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4),
      g.inner x (-(v x : E)) (-(v x : E)) = 1 := fun x _ => by
    have h1 := g.inner_smul_self_smul x (-1) (v x)
    rw [neg_one_sq, one_mul, (hv x).1] at h1
    rw [← neg_one_smul ℝ (v x : E)]
    exact h1
  have hwout : ∀ x ∈ (fun x => infDist x ({z₀} : Set M)) ⁻¹' Icc (1 / 2 : ℝ) (37 / 4),
      ∀ u ∈ g.finiteMinimizingDirectionsTo ({z₀} : Set M) x,
        g.inner x (-(v x : E)) u < -(7 / 8) := fun x hx u hu => by
    have hx' : dist z₀ x ∈ Icc (1 / 2 : ℝ) (37 / 4) := by
      have h := hx
      simp only [mem_preimage, infDist_singleton] at h
      rwa [dist_comm] at h
    exact inner_neg_lt_of_farPoint_band g hr hnorm hsec hδ hδ' hq0 hqnn hdist hdense hx'.1 hx'.2
      (hv x) hu
  exact exists_outward_band_field g hr hnorm isClosed_singleton (singleton_nonempty z₀) hA
    (by norm_num) ⟨by norm_num, by norm_num⟩ subset_rfl (fun x => (-(v x : E) : E)) hwunit hwout

theorem frontier_closedBall_eq_sphere_of_farPoint
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {a : ℝ}
    (ha : a ∈ Icc (1 / 2 : ℝ) (37 / 4)) :
    frontier (closedBall z₀ a) = sphere z₀ a := by
  obtain ⟨V, -, -, O, hO, hAO, -, Φ, hΦ, hΦ0, -, -, hrate, -⟩ :=
    exists_outward_field_of_farPoint g hr hnorm hsec hδ hδ' hq0 hqnn hdist hdense
  refine Subset.antisymm frontier_closedBall_subset_sphere fun x hx => ?_
  have hxa : infDist x ({z₀} : Set M) = a := by rw [infDist_singleton]; exact hx
  have hxU : x ∈ O ∩ ({z₀} : Set M)ᶜ := by
    refine ⟨hAO (show infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4) by rw [hxa]; exact ha),
      fun hxz => ?_⟩
    rw [mem_singleton_iff] at hxz
    rw [hxz, infDist_singleton, dist_self] at hxa
    linarith [ha.1]
  have h := mem_frontier_le_of_rate hΦ.continuous hΦ0 (hO.inter isClosed_singleton.isOpen_compl)
    (by norm_num : (0 : ℝ) < 3 / 4) hrate hxU hxa
  have hset : {y : M | infDist y ({z₀} : Set M) ≤ a} = closedBall z₀ a := by
    ext y
    change infDist y ({z₀} : Set M) ≤ a ↔ _
    rw [infDist_singleton, mem_closedBall]
  rwa [hset] at h

theorem isPathConnected_sphere_of_farPoint
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 9600) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 9) :
    IsPathConnected (sphere z₀ a) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  have h0E : ∀ (x : M) (u : E), g.expMap (⟨x, (0 : ℝ) • u⟩ : TangentBundle I M) = x := by
    intro x u
    have h3 := g.expMap_smul_eq_proj_geodesicFlow hr1 x u 0 (by rw [hD]; exact mem_univ _)
    rw [g.geodesicFlow_zero hr1] at h3
    exact h3
  obtain ⟨V, -, -, O, -, hAO, -, Φ, hΦ, hΦ0, -, -, -, hcont, hspec, -⟩ :=
    exists_outward_field_of_farPoint g hr hnorm hsec hδ hδ' hq0 hqnn hdist hdense
  have ha' : a ∈ Icc (1 / 2 : ℝ) (37 / 4) := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hset : {x : M | infDist x ({z₀} : Set M) = a} = sphere z₀ a := by
    ext y
    change infDist y ({z₀} : Set M) = a ↔ _
    rw [infDist_singleton, mem_sphere]
  rw [← hset]
  refine isPathConnected_level_of_hittingTime hΦ.continuous hΦ0 ha' hcont
    (fun x hx => (hspec x hx a ha').1) (fun x hx => ?_) ?_ (fun x y hx hy => ?_)
  · have hx' : infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4) := by rw [hx]; exact ha'
    refine (hspec x hx' a ha').2.2.2 0 (fun u hu => ?_) (by rw [hΦ0]; exact hx)
    rw [uIcc_self, mem_singleton_iff] at hu
    rw [hu, hΦ0]
    refine ⟨hAO hx', fun hxz => ?_⟩
    rw [mem_singleton_iff] at hxz
    rw [hxz, infDist_singleton, dist_self] at hx
    linarith only [ha.1, hx]
  · obtain ⟨u, -, hiso, hz⟩ := exists_farPoint_unit_speed_segment g hr hnorm (by linarith only [hδ']) hq0 hqnn hdist
      hdense
    refine ⟨g.expMap (⟨z₀, a • u⟩ : TangentBundle I M), ?_⟩
    have h1 := hiso 0 ⟨le_rfl, by norm_num⟩ a ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (by linarith only [ha.1])] at h1
    change infDist _ ({z₀} : Set M) = a
    rw [infDist_singleton, dist_comm, h1]
  · have hxa : dist z₀ x = a := by
      have h := hx
      change infDist x ({z₀} : Set M) = a at h
      rwa [infDist_singleton, dist_comm] at h
    have hya : dist z₀ y = a := by
      have h := hy
      change infDist y ({z₀} : Set M) = a at h
      rwa [infDist_singleton, dist_comm] at h
    have hxy := DifferentialGeometry.Geometry.dist_le_three_mul_of_level hq0 hqnn hdist (by linarith only [ha.2]) hxa hya
    obtain ⟨u, -, hiso, hend⟩ :=
      Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x y
    set d := dist x y with hd
    have hmk : Continuous (fun w : TangentSpace I x => (⟨x, w⟩ : TangentBundle I M)) :=
      (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I) x).continuous
    have hexp := g.continuous_expMap_of_completeSpace hr hnorm
    have hfc : Continuous (fun t : ℝ => g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) :=
      have hs : Continuous (fun t : ℝ => ((t * d) • u : E)) :=
        (continuous_id.mul continuous_const).smul continuous_const
      hexp.comp (hmk.comp hs)
    refine JoinedIn.ofLine hfc.continuousOn (by simp only [zero_mul]; exact h0E x u)
      (by simp only [one_mul]; exact hend) ?_
    rintro _ ⟨t, ht, rfl⟩
    beta_reduce
    have hd0 : 0 ≤ d := dist_nonneg
    have htd : t * d ∈ Icc 0 d := ⟨mul_nonneg ht.1 hd0, by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hd0⟩
    have h1 := hiso 0 ⟨le_rfl, hd0⟩ (t * d) htd
    rw [h0E, zero_sub, abs_neg, abs_of_nonneg htd.1] at h1
    have h2 : dist x (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) ≤ 3 * δ :=
      h1.le.trans (htd.2.trans hxy)
    change infDist _ ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4)
    rw [infDist_singleton]
    have h3 := dist_triangle z₀ x (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M))
    have h4 : dist z₀ x ≤ dist z₀ (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) +
        dist x (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) := by
      have := dist_triangle z₀ (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) x
      rwa [dist_comm (g.expMap (⟨x, (t * d) • u⟩ : TangentBundle I M)) x] at this
    rw [dist_comm]
    constructor <;> linarith only [ha.1, ha.2, hδ', hxa, h2, h3, h4]

end DistanceLevelGeometrySource

theorem exists_circle_range_eq_sphere_of_farPoint
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 24000000) (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 9) :
    ∃ c : Circle → M, Continuous c ∧ Injective c ∧ range c = sphere z₀ a := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hδ1 : δ ≤ 1 / 9600 := hδ'.trans (by norm_num)
  set η : M → ℝ := fun x => infDist x ({z₀} : Set M) with hη
  have hηd : ∀ x, η x = dist x z₀ := fun x => infDist_singleton
  obtain ⟨V, -, hVR, O, hO, hAO, hOout, Φ, hΦ, hΦ0, hΦadd, hder, hrate, -, hspec, e, he1, -, he3,
    he4, -⟩ := exists_outward_field_of_farPoint g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hdense
  set U : Set M := {x | 1 / 2 < dist x z₀ ∧ dist x z₀ < 37 / 4} with hU
  set C : Set M := {x | 3 / 4 ≤ dist x z₀ ∧ dist x z₀ ≤ 91 / 10} with hC
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hUY : U ⊆ ({z₀} : Set M)ᶜ := fun x hx hxz => by
    rw [mem_singleton_iff] at hxz
    have := hx.1
    rw [hxz, dist_self] at this
    linarith only [this]
  have hCc : IsCompact C := (isCompact_closedBall z₀ (91 / 10)).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)) fun x hx => hx.2
  have hCU : C ⊆ U := fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hsqrt : 2 * Real.sqrt (600 * δ) ≤ min 1 1 / 100 := by
    have h1 : Real.sqrt (600 * δ) ≤ 1 / 200 := by
      rw [show (1 / 200 : ℝ) = Real.sqrt ((1 / 200) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith only [hδ'])
    rw [min_self]
    linarith only [h1]
  obtain ⟨F, OF, hOF, hCOF, hFs, hFr, -, -, hFlip, -, -, hgrad⟩ :=
    DifferentialGeometry.Geometry.Comparison.exists_localized_distance_smoothing_with_gradient_bound g hr hnorm one_pos isClosed_singleton
      (singleton_nonempty z₀) hUo hUY (fun x hx v hv v' hv' => by
        have hx₁ : 1 / 2 ≤ dist z₀ x := by rw [dist_comm]; exact hx.1.le
        have hx₂ : dist z₀ x ≤ 37 / 4 := by rw [dist_comm]; exact hx.2.le
        exact (sqrt_inner_sub_lt_of_farPoint_band g hr hnorm hsec hδ (by linarith only [hδ']) hq0 hqnn hdist
          hdense hx₁ hx₂ hv hv').trans_le hsqrt) hCc hCU (e := 1 / 100) (by norm_num)
  have hFr' : ∀ x, |F x - η x| < 1 / 100 := hFr
  set W : Set M := OF ∩ O with hW
  have hWo : IsOpen W := hOF.inter hO
  have hdFV : ∀ y ∈ W, 1 / 2 ≤ mvfderiv I F y (V y) := by
    intro y hy
    obtain ⟨v, hv⟩ := (g.finiteMinimizingDirectionsTo_nonempty_isCompact hr hnorm isClosed_singleton
      (singleton_nonempty z₀) y).1
    have h1 := hgrad y hy.1 v hv (V y)
    have h2 : g.inner y (V y) v < -(3 / 4) := hOout y hy.2 v hv
    have h3 : g.inner y v (V y) = g.inner y (V y) v := g.symm y v (V y)
    have h4 : Real.sqrt (g.inner y (V y) (V y)) < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (g.inner_self_nonneg' y (V y)) (hVR y)
    have h5 := abs_le.1 h1
    rw [h3] at h5
    nlinarith only [h5.1, h2, h4, Real.sqrt_nonneg (g.inner y (V y) (V y))]
  have hFrate := DifferentialGeometry.Analysis.add_mul_le_comp_flow_of_mvfderiv hWo (hFs.mono inter_subset_left) hΦ0 hder hdFV
  have hC₀W : ∀ x, η x ∈ Icc (1 : ℝ) 9 → x ∈ W ∩ ({z₀} : Set M)ᶜ := by
    intro x hx
    have hxd : dist x z₀ ∈ Icc (1 : ℝ) 9 := by rw [← hηd]; exact hx
    refine ⟨⟨hCOF ⟨by linarith only [hxd.1], by linarith only [hxd.2]⟩, hAO ⟨by linarith only [hx.1],
      by linarith only [hx.2]⟩⟩, fun hxz => ?_⟩
    rw [mem_singleton_iff] at hxz
    rw [hxz, dist_self] at hxd
    linarith only [hxd.1]
  have hIcc : ∀ s : ℝ, s ∈ Icc (1 : ℝ) 9 → s ∈ Icc (1 / 2 : ℝ) (37 / 4) := fun s hs =>
    ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  set P := {x : M // infDist x ({z₀} : Set M) = 5}
  have hPc : CompactSpace P := by
    have hK : IsCompact {x : M | infDist x ({z₀} : Set M) = 5} := by
      refine (isCompact_closedBall z₀ 5).of_isClosed_subset (isClosed_eq (continuous_infDist_pt _)
        continuous_const) fun x hx => ?_
      have hx' : infDist x ({z₀} : Set M) = 5 := hx
      rw [infDist_singleton] at hx'
      exact hx'.le
    exact isCompact_iff_compactSpace.mp hK
  have hP5 : ∀ p : P, infDist (p : M) ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4) := fun p => by
    rw [p.2]; norm_num
  set e₁ : P × Icc (1 : ℝ) 9 → M :=
    fun q => (e (q.1, ⟨q.2.1, hIcc q.2.1 q.2.2⟩) : M) with he₁
  have he₁c : Continuous e₁ := by
    refine continuous_subtype_val.comp (e.continuous.comp (continuous_fst.prodMk ?_))
    exact (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have he₁i : Injective e₁ := by
    intro q q' hqq'
    have h := e.injective (Subtype.ext hqq')
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : ((q.2 : ℝ)) = q'.2 := by
      have h4 := congrArg (fun z : Icc (1 / 2 : ℝ) (37 / 4) => (z : ℝ)) h2
      exact h4
    exact Prod.ext h1 (Subtype.ext h3)
  have hmono : ∀ p, StrictMono (fun s : Icc (1 : ℝ) 9 => F (e₁ (p, s))) := by
    intro p s s' hss'
    have hs := hIcc s.1 s.2
    have hs' := hIcc s'.1 s'.2
    obtain ⟨hlev, hseg, -, -⟩ := hspec p (hP5 p) s hs
    obtain ⟨hlev', hseg', -, -⟩ := hspec p (hP5 p) s' hs'
    set t := Topology.Flow.FlowBand.hittingTime Φ η p s with ht
    set t' := Topology.Flow.FlowBand.hittingTime Φ η p s' with ht'
    have hband : ∀ u ∈ Icc (min t t') (max t t'), Φ u p ∈ W ∩ ({z₀} : Set M)ᶜ := by
      intro u hu
      have hmem : u ∈ uIcc 0 t ∨ u ∈ uIcc 0 t' := by
        rcases le_total 0 u with h0 | h0
        · by_cases h1 : u ≤ t
          · exact Or.inl (mem_uIcc.2 (Or.inl ⟨h0, h1⟩))
          · refine Or.inr (mem_uIcc.2 (Or.inl ⟨h0, ?_⟩))
            have h2 := hu.2
            rcases le_total t t' with h | h
            · rwa [max_eq_right h] at h2
            · rw [max_eq_left h] at h2
              exact absurd h2 h1
        · by_cases h1 : t ≤ u
          · exact Or.inl (mem_uIcc.2 (Or.inr ⟨h1, h0⟩))
          · refine Or.inr (mem_uIcc.2 (Or.inr ⟨?_, h0⟩))
            have h2 := hu.1
            rcases le_total t t' with h | h
            · rw [min_eq_left h] at h2
              exact absurd h2 h1
            · rwa [min_eq_right h] at h2
      apply hC₀W
      rcases hmem with h | h
      · have := hseg u h
        rw [p.2] at this
        rcases mem_uIcc.1 this with h' | h'
        · exact ⟨by linarith only [h'.1], by linarith only [h'.2, s.2.2]⟩
        · exact ⟨by linarith only [h'.1, s.2.1], by linarith only [h'.2]⟩
      · have := hseg' u h
        rw [p.2] at this
        rcases mem_uIcc.1 this with h' | h'
        · exact ⟨by linarith only [h'.1], by linarith only [h'.2, s'.2.2]⟩
        · exact ⟨by linarith only [h'.1, s'.2.1], by linarith only [h'.2]⟩
    have htt : t < t' := by
      by_contra hcon
      rcases (le_of_not_gt hcon).eq_or_lt with heq | hlt
      · have : (s : ℝ) = s' := by rw [← hlev, ← hlev', heq]
        exact absurd this (ne_of_lt hss')
      · have := lt_of_rate_of_lt hΦadd (by norm_num : (0 : ℝ) < 3 / 4) hrate hlt fun u hu =>
          have h := hband u ⟨by rw [min_eq_right hlt.le]; exact hu.1,
            by rw [max_eq_left hlt.le]; exact hu.2⟩
          ⟨h.1.2, h.2⟩
        rw [hlev, hlev'] at this
        exact absurd this (not_lt.2 hss'.le)
    have hF := lt_of_rate_of_lt hΦadd (by norm_num : (0 : ℝ) < 1 / 2) hFrate htt fun u hu =>
      (hband u ⟨by rw [min_eq_left htt.le]; exact hu.1, by rw [max_eq_right htt.le]; exact hu.2⟩).1
    change F (e (p, ⟨s.1, hs⟩) : M) < F (e (p, ⟨s'.1, hs'⟩) : M)
    rw [he1, he1]
    exact hF
  have hFc : Continuous F := hFlip.continuous
  have hkey : ∀ (p : P) (s : Icc (1 : ℝ) 9), η (e₁ (p, s)) = s := fun p s =>
    he4 (p, ⟨s.1, hIcc s.1 s.2⟩)
  have hlow : ∀ p : P, F (e₁ (p, ⟨1, left_mem_Icc.2 (by norm_num)⟩)) < 5 := fun p => by
    have h1 := hkey p ⟨1, left_mem_Icc.2 (by norm_num)⟩
    have h2 := abs_lt.1 (hFr' (e₁ (p, ⟨1, left_mem_Icc.2 (by norm_num)⟩)))
    rw [h1] at h2
    linarith only [h2.2]
  have hhigh : ∀ p : P, 5 < F (e₁ (p, ⟨9, right_mem_Icc.2 (by norm_num)⟩)) := fun p => by
    have h1 := hkey p ⟨9, right_mem_Icc.2 (by norm_num)⟩
    have h2 := abs_lt.1 (hFr' (e₁ (p, ⟨9, right_mem_Icc.2 (by norm_num)⟩)))
    rw [h1] at h2
    linarith only [h2.1]
  obtain ⟨c₀, hc₀c, hc₀i, hc₀r⟩ := exists_embedding_level_of_band_product (by norm_num)
    he₁c he₁i hFc hmono hlow hhigh
  have hlev19 : ∀ x, F x = 5 → η x ∈ Icc (1 : ℝ) 9 := fun x hx => by
    have h2 := abs_lt.1 (hFr' x)
    rw [hx] at h2
    exact ⟨by linarith only [h2.2], by linarith only [h2.1]⟩
  have hrange0 : range c₀ = {x | F x = 5} := by
    rw [hc₀r]
    ext x
    refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
    have hx19 := hlev19 x hx
    set y : {x : M // infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4)} :=
      ⟨x, hIcc _ hx19⟩ with hy
    refine ⟨((e.symm y).1, ⟨η x, hx19⟩), ?_⟩
    have hq : ((e.symm y).1, (⟨η x, hIcc _ hx19⟩ : Icc (1 / 2 : ℝ) (37 / 4))) = e.symm y :=
      Prod.ext rfl (Subtype.ext (he3 y).symm)
    change (e ((e.symm y).1, ⟨η x, hIcc _ hx19⟩) : M) = x
    rw [hq, e.apply_symm_apply]
  have hPconn : ConnectedSpace P := by
    have h := (isPathConnected_sphere_of_farPoint g hr hnorm hsec hδ hδ1 hq0 hqnn hdist hdense
      (a := 5) ⟨by norm_num, by norm_num⟩).isConnected
    have hset : sphere z₀ 5 = {x : M | infDist x ({z₀} : Set M) = 5} := by
      ext y
      change dist y z₀ = 5 ↔ infDist y ({z₀} : Set M) = 5
      rw [infDist_singleton]
    rw [hset] at h
    exact isConnected_iff_connectedSpace.mp h
  have hcpt : IsCompact {x | F x = 5} := by rw [← hrange0]; exact isCompact_range hc₀c
  have hconn : IsConnected {x | F x = 5} := by rw [← hrange0]; exact isConnected_range hc₀c
  obtain ⟨c₁, hc₁c, hc₁i, hc₁r⟩ := Topology.Surface.exists_circle_of_regular_level (W := ⟨W, hWo⟩) hdim
    (hFs.mono inter_subset_left) (fun y hy => (hC₀W y (hlev19 y hy)).1)
    (fun y hy => ⟨V y, (lt_of_lt_of_le (by norm_num) (hdFV y (hC₀W y (hlev19 y hy)).1)).ne'⟩)
    hcpt hconn
  have hemb := (hc₀c.isClosedEmbedding hc₀i).isEmbedding
  set h₀ : P ≃ₜ range c₀ := hemb.toHomeomorph with hh₀
  have hmem₁ : ∀ z, c₁ z ∈ range c₀ := fun z => by rw [hrange0, ← hc₁r]; exact mem_range_self z
  set ψ : Circle → P := fun z => h₀.symm ⟨c₁ z, hmem₁ z⟩ with hψ
  have hψc : Continuous ψ := h₀.symm.continuous.comp (hc₁c.subtype_mk _)
  have hψi : Injective ψ := fun z z' hzz' => hc₁i (congrArg Subtype.val (h₀.symm.injective hzz'))
  have hψs : Surjective ψ := by
    intro p
    have hp : c₀ p ∈ range c₁ := by rw [hc₁r, ← hrange0]; exact mem_range_self p
    obtain ⟨z, hz⟩ := hp
    refine ⟨z, ?_⟩
    change h₀.symm ⟨c₁ z, hmem₁ z⟩ = p
    rw [h₀.symm_apply_eq]
    exact Subtype.ext hz
  have ha' := hIcc a ha
  refine ⟨fun z => (e (ψ z, ⟨a, ha'⟩) : M), continuous_subtype_val.comp
    (e.continuous.comp (hψc.prodMk continuous_const)), fun z z' hzz' => ?_, ?_⟩
  · have h := e.injective (Subtype.ext hzz')
    exact hψi (Prod.ext_iff.1 h).1
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      have h := he4 (ψ z, ⟨a, ha'⟩)
      change infDist _ ({z₀} : Set M) = a at h
      rw [infDist_singleton] at h
      exact h
    · intro hy
      have hya : infDist y ({z₀} : Set M) = a := by rw [infDist_singleton]; exact hy
      set Y : {x : M // infDist x ({z₀} : Set M) ∈ Icc (1 / 2 : ℝ) (37 / 4)} :=
        ⟨y, by rw [hya]; exact ha'⟩ with hY
      obtain ⟨z, hz⟩ := hψs (e.symm Y).1
      refine ⟨z, ?_⟩
      have hq : (ψ z, (⟨a, ha'⟩ : Icc (1 / 2 : ℝ) (37 / 4))) = e.symm Y :=
        Prod.ext hz (Subtype.ext ((he3 Y).trans hya).symm)
      change (e (ψ z, ⟨a, ha'⟩) : M) = y
      rw [hq, e.apply_symm_apply]

end DifferentialGeometry.Geometry.Collapse
