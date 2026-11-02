import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallCompact
import DifferentialGeometry.Geometry.Curvature.OuterTransferRadius
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
import DifferentialGeometry.Geometry.Metric.Volume.UniformBallVolume

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open Set Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section CurvRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_le_sqrt8 (g : SmoothRiemannianMetric I M) (x : M)
    (hup : ¬ SectionalBoundedBelowAt g x (-(1 / 8 : ℝ))) :
    curvatureRadius g x ≤ ENNReal.ofReal (Real.sqrt 8) := by
  unfold curvatureRadius
  refine iSup_le fun r' => iSup_le fun hr' => iSup_le fun hP => ENNReal.ofReal_le_ofReal ?_
  by_contra hcon
  have hlt : Real.sqrt 8 < r' := not_le.mp hcon
  have h8 : (8 : ℝ) < r' ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    nlinarith [Real.sqrt_nonneg 8]
  have hx : x ∈ riemannianBallOf g x r' := by
    change riemannianEDistOf g x x < ENNReal.ofReal r'
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr'
  refine hup ((hP x hx).mono ?_)
  have : ((r' ^ 2)⁻¹ : ℝ) ≤ 1 / 8 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem exists_curvatureRadius_real (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ}
    (hc : 0 < c)
    (hlow : ∀ q ∈ riemannianBallOf g x c, SectionalBoundedBelowAt g q (-(c ^ 2)⁻¹))
    (hup : ¬ SectionalBoundedBelowAt g x (-(1 / 8 : ℝ))) :
    ∃ r : ℝ, 0 < r ∧ curvatureRadius g x = ENNReal.ofReal r ∧ c ≤ r ∧ r ^ 2 ≤ 8 := by
  have h1 : ENNReal.ofReal c ≤ curvatureRadius g x :=
    le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le hlow le_rfl))
  have h2 := curvatureRadius_le_sqrt8 g x hup
  have hne : curvatureRadius g x ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  set r : ℝ := (curvatureRadius g x).toReal with hr
  have hcr : curvatureRadius g x = ENNReal.ofReal r := by
    rw [hr, ENNReal.ofReal_toReal hne]
  have hcpos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have hrpos : 0 < r := by
    have : 0 < curvatureRadius g x := hcpos.trans_le h1
    rw [hr]; exact ENNReal.toReal_pos this.ne' hne
  obtain ⟨hr1, hr8⟩ := curvatureRadius_bounds g x hc hlow hup hrpos hcr
  exact ⟨r, hrpos, hcr, hr1, hr8⟩

end CurvRadius

theorem exists_real_pos_ofReal_le {p : ℝ≥0∞} (hp : 0 < p) : ∃ u : ℝ, 0 < u ∧ ENNReal.ofReal u ≤ p := by
  obtain ⟨u, hu0, hu1, hu2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  exact ⟨u, ENNReal.ofReal_pos.mp hu1, hu2.le⟩

theorem exists_finset_lower {X : Type*} (f : X → ℝ≥0∞) (hf : ∀ x, 0 < f x) (s : Finset X) :
    ∃ v : ℝ, 0 < v ∧ ∀ x ∈ s, ENNReal.ofReal v ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨v, hv, hvs⟩ := ih
    obtain ⟨u, hu, hua⟩ := exists_real_pos_ofReal_le (hf a)
    refine ⟨min v u, lt_min hv hu, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hua
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hvs x hx)

theorem exists_uniform_ball_volume (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ riemannianBallOf H.metric H.basepoint R,
      ENNReal.ofReal v ≤ DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3)
        H.Carrier H.metric (riemannianBallOf H.metric y ρ) := by
  obtain ⟨v, hv, hvol⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_le_ballVolume_of_isCompact H.metric
      (isCompact_closedBall H R) hρ
  refine ⟨v, hv, fun y hy => hvol y ?_⟩
  change riemannianEDistOf H.metric H.basepoint y ≤ ENNReal.ofReal R
  exact le_of_lt hy

end DifferentialGeometry.RicciFlow.LongTime
