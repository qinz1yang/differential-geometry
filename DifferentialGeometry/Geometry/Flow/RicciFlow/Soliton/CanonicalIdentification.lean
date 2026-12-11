module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.BoundedScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.CanonicalCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference
public import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Soliton

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem metric_eq_canonicalMetricFamily_of_gradientRicciSoliton
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a₀ a b sigma R : ℝ} (hbuffer : a₀ < a)
    (hcarrier : Icc a₀ b ⊆ D.carrier)
    (hregular : Ioo a₀ b ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.metric a))
    (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (S.metric a) f sigma)
    {t : ℝ} (ht : t ∈ Icc a b) (hscale : 0 < 1 - sigma * (t - a)) :
    S.metric t =
      canonicalMetricFamily (S.metric a) f sigma hcomplete hsol (t - a) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases ht.1.eq_or_lt with hat | hat
  · subst t
    simp only [sub_self, canonicalMetricFamily_zero]
  have hta : 0 < t - a := sub_pos.mpr hat
  have ha : a ∈ Icc a₀ b := ⟨hbuffer.le, ht.1.trans ht.2⟩
  have hcomplete₀ : RiemannianMetricComplete (S.metric a₀) :=
    complete_of_curvature_bound S hS hcarrier hregular hcurv
      ⟨le_rfl, hbuffer.le.trans ha.2⟩ ha hcomplete
  have hR : 0 ≤ max R 0 := le_max_right _ _
  have hcurv' : ∀ q ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S.metric q) x 4 (S.rm04 q x) ≤ max R 0 :=
    fun q hq x => (hcurv q hq x).trans (le_max_left _ _)
  obtain ⟨K, hK, hcanonical⟩ := canonicalMetricFamily_curvature_bound_on_Icc
    (S.metric a) f sigma hcomplete hsol hR hscale
    (fun x => hcurv' a ha x)
  let C := Analysis.TimeInterval.RealTimeInterval.closed 0 (t - a) hta.le
  let U := canonicalSolutionOn (S.metric a) f sigma hcomplete hsol
  have hC : C.carrier ⊆ canonicalTimeDomain sigma := by
    intro q hq
    change 0 < 1 - sigma * q
    change q ∈ Icc 0 (t - a) at hq
    by_cases hsigma : 0 ≤ sigma
    · have hm := mul_le_mul_of_nonneg_left hq.2 hsigma
      linarith only [hscale, hm]
    · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsigma) hq.1
      linarith only [hm]
  have hU : IsSolutionOn U _ :=
    canonicalSolutionOn_isSolutionOn (S.metric a) f sigma hcomplete hsol C hC
  have hshift : IsSolutionOn (S.timeShift a) (D.timeShift a) := isSolutionOn_timeShift hS a
  have hshift_carrier : Icc (a₀ - a) (t - a) ⊆ (D.timeShift a).carrier := by
    intro q hq
    change q + a ∈ D.carrier
    exact hcarrier ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩
  have hshift_regular : Ioo (a₀ - a) (t - a) ⊆ (D.timeShift a).regular := by
    intro q hq
    change q + a ∈ D.regular
    exact hregular ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩
  have hshift_complete : RiemannianMetricComplete
      ((S.timeShift a).metric (a₀ - a)) := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, sub_add_cancel] using hcomplete₀
  have hshift_curv : ∀ q ∈ Icc (a₀ - a) (t - a), ∀ x : M,
      normSq0S ((S.timeShift a).metric q) x 4
        ((S.timeShift a).rm04 q x) ≤ max R 0 := by
    intro q hq x
    exact hcurv' (q + a)
      ⟨by linarith only [hq.1], by linarith only [hq.2, ht.2]⟩ x
  have hinitial : U.metric 0 = (S.timeShift a).metric 0 := by
    change canonicalMetricFamily (S.metric a) f sigma hcomplete hsol 0 =
      S.metric (0 + a)
    rw [canonicalMetricFamily_zero, zero_add]
  have heq := forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    U (S.timeShift a) hU hshift (by linarith only [hbuffer] : a₀ - a < 0) hta
    (fun _ hq => hq) hshift_carrier (fun _ hq => hq) hshift_regular
    hshift_complete hK hR hcanonical hshift_curv hinitial
    (t - a) ⟨hta.le, le_rfl⟩
  change canonicalMetricFamily (S.metric a) f sigma hcomplete hsol (t - a) =
    S.metric (t - a + a) at heq
  simpa only [sub_add_cancel] using heq.symm

theorem metricScalarAt_eq_zero_of_gradientRicciSoliton_slice
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T r rho R : ℝ} (hr : 0 < r) (hrrho : r < rho)
    (hcarrier : Icc (T - rho) T ⊆ D.carrier)
    (hregular : Ioo (T - rho) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - rho) T, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.metric T))
    (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (S.metric (T - r)) f r⁻¹)
    (x : M) : metricScalarAt (S.metric (T - r)) x = 0 := by
  have hslice : T - r ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hr, hrrho]
  have hT : T ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hr, hrrho]
  have hcompleteSlice : RiemannianMetricComplete (S.metric (T - r)) :=
    complete_of_curvature_bound S hS hcarrier hregular hcurv hslice hT hcomplete
  have hcanonical : ∀ q ∈ Ico 0 r,
      canonicalMetricFamily (S.metric (T - r)) f r⁻¹ hcompleteSlice hsol q =
        S.metric (q + (T - r)) := by
    intro q hq
    have hscale : 0 < 1 - r⁻¹ * q := by
      have hm : r⁻¹ * q < 1 := by
        calc
          r⁻¹ * q < r⁻¹ * r := mul_lt_mul_of_pos_left hq.2 (inv_pos.mpr hr)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      linarith only [hm]
    have htime : q + (T - r) ∈ Icc (T - r) T := by
      constructor <;> linarith only [hq.1, hq.2]
    have heq := metric_eq_canonicalMetricFamily_of_gradientRicciSoliton S hS
      (by linarith only [hrrho] : T - rho < T - r)
      hcarrier hregular hcurv hcompleteSlice f hsol htime
      (by simpa only [add_sub_cancel_right] using hscale)
    simpa only [add_sub_cancel_right] using heq.symm
  apply metricScalarAt_eq_zero_of_canonicalMetricFamily_scalar_bounded
    (S.metric (T - r)) f (inv_pos.mpr hr) hcompleteSlice hsol
    (C := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R) ?_ x
  rw [inv_inv]
  have hpositive : ∀ᶠ q in 𝓝[<] r, 0 < q :=
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpositive, self_mem_nhdsWithin] with q hq0 hqr
  intro y
  change q < r at hqr
  rw [hcanonical q ⟨hq0.le, hqr⟩]
  have htime : q + (T - r) ∈ Icc (T - rho) T := by
    constructor <;> linarith only [hq0, hqr, hrrho]
  exact (scalar_abs_le_rm (S.metric (q + (T - r))) y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcurv _ htime y)) (sq_nonneg _))

end DifferentialGeometry.RicciFlow.Soliton
