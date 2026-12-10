module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarPositivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRmAlgebra
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBallBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceScalarOdeBound

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.DimensionTwo
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_scalar_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) : 0 < S.scalar t x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hscal x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact scalar_curvature_positive_of_nonnegative_initial S (smoothOfSolution S hS) hpos
    (fun s hs => (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ico 0 T))
    (fun s hs => (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ioo 0 T))
    (fun y => (hscal y).le) (hscal x₀) x

theorem surfaceFlow_entropy_le_initial (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    surfaceEntropy (S.metric t) ≤ surfaceEntropy (S.metric 0) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hpositive : ∀ s ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular, ∀ x, 0 < S.scalar s x :=
    fun s hs x => surfaceFlow_scalar_pos S hS hscal ⟨hs.1.le, hs.2⟩ x
  have hcont : ContinuousOn (fun s => surfaceEntropy (S.metric s)) (Icc 0 t) :=
    (surfaceFlow_integrals_continuousOn_compact S hS isCompact_Icc
      (fun s hs => (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ico 0 T))).2.2
  have hreg : ∀ s ∈ interior (Icc 0 t), s ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular := by
    intro s hs
    rw [interior_Icc] at hs
    exact (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 T)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    (fun s hs => (surfaceEntropy_hasDerivAt_first S hS hdim hpositive (hreg s hs))
      |>.differentiableAt.differentiableWithinAt)
    (fun s hs => surfaceEntropy_deriv_nonpos S hS hdim hpositive (hreg s hs))
  exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

omit [CompactSpace M] [ConnectedSpace M] in
theorem surfaceFlow_edist_le (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {a t K : ℝ} (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (hK : ∀ u ∈ Icc a t, ∀ x, 0 ≤ S.scalar u x ∧ S.scalar u x ≤ K) (x y : M) :
    riemannianEDistOf (S.metric a) x y ≤
      ENNReal.ofReal (Real.exp (K / 2 * (t - a))) * riemannianEDistOf (S.metric t) x y := by
  have h := riemannianEDistOf_le_exp_mul_of_abs_deriv_le S.metric (a := a) (b := t) (K := K)
    (fun r hr z v => ?_) ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ x y
  · rwa [abs_of_nonpos (sub_nonpos.mpr hat), neg_sub] at h
  have hr' : r ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular :=
    (⟨ha.trans_le hr.1, hr.2.trans_lt htT⟩ : r ∈ Ioo 0 T)
  have hd := metricDerivAt S hS ⟨r, hr'⟩ z v v
  have hric : S.ricciAt r z (vec2 v v) = S.scalar r z / 2 * (S.metric r).inner z v v := by
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor
      ]
    exact ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _ hdim z v v
  refine ⟨_, hd.hasDerivWithinAt, ?_⟩
  change |(-2 : ℝ) * S.ricciAt r z (vec2 v v)| ≤ K * (S.metric r).inner z v v
  rw [hric]
  have hnn : 0 ≤ (S.metric r).inner z v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((S.metric r).pos z v hv).le
  obtain ⟨h0, hK'⟩ := hK r hr z
  rw [show (-2 : ℝ) * (S.scalar r z / 2 * (S.metric r).inner z v v) =
    -(S.scalar r z * (S.metric r).inner z v v) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg h0 hnn)]
  exact mul_le_mul_of_nonneg_right hK' hnn

theorem surfaceFlow_harnack (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) {o t₁ t₂ : ℝ} (ho : 0 < o) (h1 : o < t₁) (h2 : t₁ < t₂)
    (h2T : t₂ < T) (x y : M) :
    (t₁ - o) / (t₂ - o) *
        Real.exp (-((riemannianEDistOf (S.metric t₁) x y).toReal ^ 2 / (4 * (t₂ - t₁)))) *
      S.scalar t₁ x ≤ S.scalar t₂ y := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hreg : Icc o t₂ ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular :=
    fun s hs => (⟨ho.trans_le hs.1, hs.2.trans_lt h2T⟩ : s ∈ Ioo 0 T)
  exact hamilton_trace_harnack_distance S hS
    (fun t _ => DifferentialGeometry.RiemannianMetricComplete.of_compact _)
    (fun a b hab => by
      obtain ⟨C, -, hC⟩ := exists_curvature_bound_on_closed_interval_of_isSolutionOn S hS hab
      exact ⟨C, fun t ht z => hC t ht z⟩)
    (fun t ht z => mem_curvatureOperatorNonnegativeCone_of_finrank_two hdim _ z
      (surfaceFlow_scalar_pos S hS hscal ⟨ht.1.le, ht.2⟩ z).le)
    h1 h2 hreg x y (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

end DifferentialGeometry.Geometry

end
end

open DifferentialGeometry.RicciFlow.DimensionTwo

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance a3Measurable : MeasurableSpace M := borel M
private local instance a3Borel : BorelSpace M := ⟨rfl⟩

def harnackBallConstant : ℝ := 2 / 5 * Real.exp (-(Real.exp (1 / 2) / 4))

theorem harnackBallConstant_pos : 0 < harnackBallConstant := by
  unfold harnackBallConstant
  positivity

theorem surfaceFlow_area_bound_main (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ t ∈ Ioo 0 T, ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → r ^ 2 ≤ t →
      (∀ u ∈ Icc (t - r ^ 2) t, ∀ y,
        r ^ 4 * normSq0S (S.metric u) y 4 (metricRm04At (S.metric u) y) ≤ 1) →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 2 ≤
        riemannianVolumeMeasure I M (S.metric t)
          {y | riemannianEDistOf (S.metric t) x y < ENNReal.ofReal r})
    {t : ℝ} (ht : 0 < t) (htT : t < T) {xt : M} (hmax : ∀ x, S.scalar t x ≤ S.scalar t xt)
    (hQt : 1 ≤ S.scalar t xt * t) (hQ : 1 / 4 ≤ S.scalar t xt) :
    S.scalar t xt * surfaceArea (S.metric t) ≤
      max (1 / harnackBallConstant)
        (Real.exp (4 * (surfaceEntropy (S.metric 0) + 1) / (harnackBallConstant * κ)) /
          harnackBallConstant) := by
  set Q := S.scalar t xt with hQdef
  set b := harnackBallConstant
  have hb : 0 < b := harnackBallConstant_pos
  have hQpos : 0 < Q := by linarith only [hQ]
  have hRpos : ∀ u ∈ Ico 0 T, ∀ x, 0 < S.scalar u x := fun u hu x =>
    surfaceFlow_scalar_pos S hS hscal hu x
  set a := t - 1 / (4 * Q) with hadef
  set o := t / 2 with hodef
  have hθ : 1 / (4 * Q) ≤ t / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hQt]
  have ha : 3 * t / 4 ≤ a := by rw [hadef]; linarith only [hθ]
  have hapos : 0 < a := by linarith only [ha, ht]
  have hat : a < t := by
    have : 0 < 1 / (4 * Q) := by positivity
    linarith only [hadef, this]
  have hoa : o < a := by rw [hodef]; linarith only [ha, ht]
  have ho : 0 < o := by rw [hodef]; linarith only [ht]
  have hta : t - a = 1 / (4 * Q) := by rw [hadef]; ring
  have hback : ∀ u ∈ Icc a t, ∀ x, 0 ≤ S.scalar u x ∧ S.scalar u x ≤ 2 * Q := by
    intro u hu x
    have hu0 : u ∈ Ico 0 T := ⟨hapos.le.trans hu.1, lt_of_le_of_lt hu.2 htT⟩
    refine ⟨(hRpos u hu0 x).le, ?_⟩
    rcases hu.2.eq_or_lt with hut | hut
    · rw [hut]
      linarith only [hmax x, hQpos]
    have hh := surfaceFlow_harnack hdim S hS hscal ho (hoa.trans_le hu.1) hut htT x x
    rw [riemannianEDistOf_self, ENNReal.toReal_zero] at hh
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one] at hh
    have hcoef : 1 / 2 ≤ (u - o) / (t - o) := by
      rw [le_div_iff₀ (by rw [hodef]; linarith only [ht])]
      rw [hodef]
      linarith only [ha, hu.1]
    have hRu := hRpos u hu0 x
    have hhalf : 1 / 2 * S.scalar u x ≤ Q :=
      (mul_le_mul_of_nonneg_right hcoef hRu.le).trans (hh.trans (hmax x))
    linarith only [hhalf]
  obtain ⟨xa, -, hxa⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (scalarSmoothOfSolution S a).continuous.continuousOn
  set q := S.scalar a xa with hqdef
  have hqmax : ∀ x, S.scalar a x ≤ q := fun x => hxa (Set.mem_univ x)
  have hqle : q ≤ 2 * Q := (hback a ⟨le_rfl, hat.le⟩ xa).2
  have hqpos : 0 < q := hRpos a ⟨hapos.le, hat.trans htT⟩ xa
  have hqt : q * (t - a) < 1 := by
    rw [hta]
    have : q * (1 / (4 * Q)) ≤ 2 * Q * (1 / (4 * Q)) :=
      mul_le_mul_of_nonneg_right hqle (by positivity)
    have h2 : 2 * Q * (1 / (4 * Q)) = 1 / 2 := by field_simp [hQpos.ne']; ring
    linarith only [this, h2]
  have hode := surfaceFlow_scalar_le_of_ode hdim S hS hapos hat htT hqmax hqpos hqt xt
  have hqlow : 4 / 5 * Q ≤ q := by
    rw [← hQdef, hta] at hode
    have hden : 0 < 1 - q * (1 / (4 * Q)) := by
      rw [← hta]
      exact sub_pos.mpr hqt
    rw [le_div_iff₀ hden] at hode
    have : Q * (1 - q * (1 / (4 * Q))) = Q - q / 4 := by field_simp [hQpos.ne']
    rw [this] at hode
    linarith only [hode]
  set r := 1 / (2 * Real.sqrt Q) with hrdef
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQpos.le
  have hsqpos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 / (4 * Q) := by
    rw [hrdef, div_pow, mul_pow, hsq]
    ring
  have hr1 : r ≤ 1 := by
    rw [hrdef, div_le_one (by positivity)]
    have : (1 : ℝ) / 2 ≤ Real.sqrt Q := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hQ
    linarith only [this]
  have hrt : r ^ 2 ≤ t := by rw [hr2]; linarith only [hθ, ht]
  have hwin : t - r ^ 2 = a := by rw [hr2, hadef]
  have hcurv : ∀ u ∈ Icc (t - r ^ 2) t, ∀ y,
      r ^ 4 * normSq0S (S.metric u) y 4 (metricRm04At (S.metric u) y) ≤ 1 := by
    intro u hu y
    rw [hwin] at hu
    rw [Curvature.metricRm_normSq_eq_scalar_sq_of_finrank_two _ hdim]
    obtain ⟨h0, h2⟩ := hback u hu y
    have hR2 : metricScalarAt (S.metric u) y ^ 2 ≤ (2 * Q) ^ 2 :=
      pow_le_pow_left₀ h0 h2 2
    have hr4 : r ^ 4 = 1 / (16 * Q ^ 2) := by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
      field_simp [hQpos.ne']
      ring
    rw [hr4]
    calc 1 / (16 * Q ^ 2) * metricScalarAt (S.metric u) y ^ 2
        ≤ 1 / (16 * Q ^ 2) * (2 * Q) ^ 2 := mul_le_mul_of_nonneg_left hR2 (by positivity)
      _ = 1 / 4 := by field_simp [hQpos.ne']; ring
      _ ≤ 1 := by norm_num
  have hball := hvol t ⟨ht, htT⟩ xa r hr hr1 hrt hcurv
  have hlowball : ∀ y, riemannianEDistOf (S.metric t) xa y < ENNReal.ofReal r →
      b * Q ≤ S.scalar t y := by
    intro y hy
    have hfin : riemannianEDistOf (S.metric t) xa y ≠ ⊤ := ne_top_of_lt hy
    have hdt : (riemannianEDistOf (S.metric t) xa y).toReal < r :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hy
    have hle := surfaceFlow_edist_le hdim S hS hapos hat.le htT hback xa y
    have hexp : 2 * Q / 2 * (t - a) = 1 / 4 := by
      rw [hta]
      field_simp [hQpos.ne']
    rw [hexp] at hle
    have hda : (riemannianEDistOf (S.metric a) xa y).toReal ≤
        Real.exp (1 / 4) * (riemannianEDistOf (S.metric t) xa y).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    have hda' : (riemannianEDistOf (S.metric a) xa y).toReal ^ 2 ≤
        Real.exp (1 / 2) * (t - a) := by
      have h0 := ENNReal.toReal_nonneg (a := riemannianEDistOf (S.metric a) xa y)
      have h1 : (riemannianEDistOf (S.metric a) xa y).toReal ≤ Real.exp (1 / 4) * r :=
        hda.trans (mul_le_mul_of_nonneg_left hdt.le (Real.exp_pos _).le)
      calc (riemannianEDistOf (S.metric a) xa y).toReal ^ 2
          ≤ (Real.exp (1 / 4) * r) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = Real.exp (1 / 4) ^ 2 * r ^ 2 := by ring
        _ = Real.exp (1 / 2) * (t - a) := by
          rw [← Real.exp_nat_mul, hr2, hta]
          norm_num
    have hh := surfaceFlow_harnack hdim S hS hscal ho hoa hat htT xa y
    have hcoef : 1 / 2 ≤ (a - o) / (t - o) := by
      rw [le_div_iff₀ (by rw [hodef]; linarith only [ht]), hodef]
      linarith only [ha]
    have hexparg : -(Real.exp (1 / 2) / 4) ≤
        -((riemannianEDistOf (S.metric a) xa y).toReal ^ 2 / (4 * (t - a))) := by
      have hpos : 0 < 4 * (t - a) := by linarith only [hat]
      rw [neg_le_neg_iff, div_le_div_iff₀ hpos (by norm_num)]
      nlinarith only [hda']
    have hE := Real.exp_le_exp.mpr hexparg
    have hEpos := Real.exp_pos (-(Real.exp (1 / 2) / 4))
    calc b * Q = 1 / 2 * Real.exp (-(Real.exp (1 / 2) / 4)) * (4 / 5 * Q) := by
          simp only [b, harnackBallConstant]
          ring
      _ ≤ (a - o) / (t - o) *
            Real.exp (-((riemannianEDistOf (S.metric a) xa y).toReal ^ 2 /
              (4 * (t - a)))) * q := by
          apply mul_le_mul _ hqlow (by positivity) (by positivity)
          exact mul_le_mul hcoef hE hEpos.le (by linarith only [hcoef])
      _ ≤ S.scalar t y := hh
  let μ := riemannianVolumeMeasure I M (S.metric t)
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) _
  set B' : Set M := {y | b * Q ≤ S.scalar t y} with hB'def
  have hB' : MeasurableSet B' :=
    (isClosed_le continuous_const (scalarSmoothOfSolution S t).continuous).measurableSet
  have hsub : {y | riemannianEDistOf (S.metric t) xa y < ENNReal.ofReal r} ⊆ B' :=
    fun y hy => hlowball y hy
  have hvolB' : κ * r ^ 2 ≤ (μ B').toReal := by
    have h := hball.trans (measure_mono hsub)
    have h2 := ENNReal.toReal_mono (measure_ne_top μ B') h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le] at h2
  set A := surfaceArea (S.metric t) with hAdef
  have hApos : 0 < A := surfaceArea_pos (I := I) (M := M) _
  have hN := surfaceFlow_entropy_le_initial hdim S hS hscal (t := t) ⟨ht.le, htT⟩
  by_cases hcase : 1 ≤ b * Q * A
  · have hE := surfaceEntropy_ge_of_ball (S.metric t)
      (fun y => hRpos t ⟨ht.le, htT⟩ y) hB' (mul_pos hb hQpos) (fun y hy => hy)
      (by rw [mul_assoc] at hcase ⊢; exact hcase)
    have hlog : 0 ≤ Real.log (b * Q * A) := Real.log_nonneg hcase
    have hkr : κ * r ^ 2 = κ / (4 * Q) := by rw [hr2]; ring
    have hmain : b * κ / 4 * Real.log (b * Q * A) ≤ surfaceEntropy (S.metric 0) + 1 := by
      have h1 : b * Q * Real.log (b * Q * A) * (κ / (4 * Q)) ≤
          b * Q * Real.log (b * Q * A) * (μ B').toReal :=
        mul_le_mul_of_nonneg_left (hkr ▸ hvolB') (by positivity)
      have h2 : b * Q * Real.log (b * Q * A) * (κ / (4 * Q)) =
          b * κ / 4 * Real.log (b * Q * A) := by field_simp [hQpos.ne']
      have h3 : b * Q * Real.log (b * Q * A) * (μ B').toReal - 1 ≤
          surfaceEntropy (S.metric t) := by
        simpa only [mul_assoc] using hE
      linarith only [h1, h2, h3, hN]
    have hlogle : Real.log (b * Q * A) ≤
        4 * (surfaceEntropy (S.metric 0) + 1) / (b * κ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hmain]
    have hbQA : b * Q * A ≤ Real.exp (4 * (surfaceEntropy (S.metric 0) + 1) / (b * κ)) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlogle
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hb]
    linarith only [hbQA]
  · refine le_max_of_le_left ?_
    rw [le_div_iff₀ hb]
    push Not at hcase
    linarith only [hcase]

end DifferentialGeometry.Geometry
