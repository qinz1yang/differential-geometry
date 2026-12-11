module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Geodesic.Chart.Regularity
public import DifferentialGeometry.Analysis.Calculus.BoundedDerivative
public import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.UniformUniqueness
public import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
public import DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

section
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow




open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem velocity_converges_of_bounded_accel
    {P P' : ℝ → E} {b C : ℝ}
    (hderiv : ∀ s : ℝ, s < b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s < b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact DifferentialGeometry.Analysis.tendsto_of_norm_deriv_le hderiv hbound


omit [NeZero (Module.finrank ℝ E)] in
theorem velocity_converges_of_bounded_accel_Ioo
    {P P' : ℝ → E} {a b C : ℝ} (hab : a < b)
    (hderiv : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let Q : ℝ → E := fun s => if s ≤ m then P m + (s - m) • P' m else P s
  let Q' : ℝ → E := fun s => if s ≤ m then P' m else P' s
  have hm_bound : ‖P' m‖ ≤ C := hbound m ⟨ham, hmb⟩
  have hQderiv : ∀ s : ℝ, s < b → HasDerivAt Q (Q' s) s := by
    intro s hs
    by_cases hsm : s < m
    · have hlin : HasDerivAt (fun t : ℝ => P m + (t - m) • P' m) (P' m) s := by
        simpa using
          ((hasDerivAt_id s).sub_const m).smul_const (P' m) |>.const_add (P m)
      have hEq : Q =ᶠ[𝓝 s] (fun t : ℝ => P m + (t - m) • P' m) := by
        filter_upwards [Iio_mem_nhds hsm] with t ht
        simp [Q, le_of_lt (show t < m from ht)]
      simpa [Q', le_of_lt hsm] using hlin.congr_of_eventuallyEq hEq
    · have hms : m ≤ s := le_of_not_gt hsm
      by_cases hseq : s = m
      · subst hseq
        rw [hasDerivAt_iff_tendsto_slope_left_right]
        constructor
        · have hconst : slope Q m =ᶠ[𝓝[<] m] fun _ => P' m := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have htm : t < m := ht
            rw [slope, vsub_eq_sub]
            rw [show Q t = P m + (t - m) • P' m from by simp [Q, le_of_lt htm]]
            rw [show Q m = P m from by simp [Q]]
            simp only [add_sub_cancel_left]
            exact inv_smul_smul₀ (sub_ne_zero.mpr (ne_of_lt htm)) (P' m)
          simpa [Q'] using (tendsto_const_nhds (x := P' m)).congr' hconst.symm
        · have hright : slope Q m =ᶠ[𝓝[>] m] slope P m := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hmt : m < t := ht
            simp [slope, Q, not_le.mpr hmt]
          simpa [Q'] using (hderiv m ⟨ham, hmb⟩).tendsto_slope.mono_left
            (nhdsWithin_mono _ (fun t ht => ne_of_gt (show m < t from ht))) |>.congr' hright.symm
      · have hms' : m < s := lt_of_le_of_ne hms (Ne.symm hseq)
        have hEq : Q =ᶠ[𝓝 s] P := by
          filter_upwards [Ioi_mem_nhds hms'] with t ht
          simp [Q, not_le.mpr (show m < t from ht)]
        simpa [Q', not_le.mpr hms'] using
          (hderiv s ⟨lt_trans ham hms', hs⟩).congr_of_eventuallyEq hEq
  have hQbound : ∀ s : ℝ, s < b → ‖Q' s‖ ≤ C := by
    intro s hs
    by_cases hsm : s ≤ m
    · simp [Q', hsm, hm_bound]
    · simp [Q', hsm, hbound s ⟨lt_trans ham (lt_of_not_ge hsm), hs⟩]
  obtain ⟨w, hw⟩ := DifferentialGeometry.Analysis.tendsto_of_norm_deriv_le hQderiv hQbound
  refine ⟨w, hw.congr' ?_⟩
  have hmem : Set.Ioi m ∈ 𝓝[<] b := nhdsWithin_le_nhds (Ioi_mem_nhds hmb)
  filter_upwards [hmem] with s hs
  simp only [Q, ite_eq_right (not_le.mpr (show m < s from hs))]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartChristoffelContraction_continuousOn_prod
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2)
      (Set.univ ×ˢ interior (extChartAt I α).target) := by
  classical
  unfold chartChristoffelContraction
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine ContinuousOn.smul ?_ continuousOn_const
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  have hΓ : ContinuousOn (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y)
      (interior (extChartAt I α).target) :=
    (chartChristoffel_contDiffOn_interior (I := I) g α i j k).continuousOn
  have hΓp : ContinuousOn
      (fun p : E × E => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k p.2)
      (Set.univ ×ˢ interior (extChartAt I α).target) :=
    hΓ.comp continuousOn_snd (fun p hp => hp.2)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) i v) :=
      (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous
    exact this.comp continuous_fst
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) j v) :=
      (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous
    exact this.comp continuous_fst
  exact (hΓp.mul hci.continuousOn).mul hcj.continuousOn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_converges_at_finite_endpoint
    (g : SmoothRiemannianMetric I M) (α : M)
    {u u' : ℝ → E} {b K₁ : ℝ} {S : Set E}
    (hS_compact : IsCompact S)
    (hS_sub : S ⊆ interior (extChartAt I α).target)
    (hu'_deriv : ∀ s : ℝ, s < b →
      HasDerivAt u'
        (- chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)) s)
    (hu'_bound : ∀ s : ℝ, s < b → ‖u' s‖ ≤ K₁)
    (hu_mem : ∀ s : ℝ, s < b → u s ∈ S) :
    ∃ w : E, Tendsto u' (𝓝[<] b) (𝓝 w) := by
  classical
  set K : Set (E × E) := Metric.closedBall (0 : E) K₁ ×ˢ S with hK_def
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E) K₁).prod hS_compact
  have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g α
  have hΓcont_K : ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2) K := by
    refine hΓcont.mono ?_
    intro p hp
    exact ⟨Set.mem_univ _, hS_sub hp.2⟩
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hΓcont_K
  set P' : ℝ → E :=
    fun s => - chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s) with hP'_def
  have hderiv_pf : ∀ s : ℝ, s < b → HasDerivAt u' (P' s) s := fun s hs => hu'_deriv s hs
  have hbound_pf : ∀ s : ℝ, s < b → ‖P' s‖ ≤ C := by
    intro s hs
    have hmem : ((u' s, u s) : E × E) ∈ K := by
      refine ⟨?_, hu_mem s hs⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu'_bound s hs
    have hCs :
        ‖chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)‖ ≤ C :=
      hC ((u' s, u s) : E × E) hmem
    rw [hP'_def, norm_neg]
    exact hCs
  exact velocity_converges_of_bounded_accel (P := u') (P' := P') (b := b) (C := C)
    hderiv_pf hbound_pf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_converges_at_finite_endpoint_Ioo
    (g : SmoothRiemannianMetric I M) (α : M)
    {u u' : ℝ → E} {a b K₁ : ℝ} {S : Set E} (hab : a < b)
    (hS_compact : IsCompact S)
    (hS_sub : S ⊆ interior (extChartAt I α).target)
    (hu'_deriv : ∀ s : ℝ, s ∈ Set.Ioo a b →
      HasDerivAt u'
        (- chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)) s)
    (hu'_bound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖u' s‖ ≤ K₁)
    (hu_mem : ∀ s : ℝ, s ∈ Set.Ioo a b → u s ∈ S) :
    ∃ w : E, Tendsto u' (𝓝[<] b) (𝓝 w) := by
  classical
  set K : Set (E × E) := Metric.closedBall (0 : E) K₁ ×ˢ S with hK_def
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E) K₁).prod hS_compact
  have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g α
  have hΓcont_K : ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2) K := by
    refine hΓcont.mono ?_
    intro p hp
    exact ⟨Set.mem_univ _, hS_sub hp.2⟩
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hΓcont_K
  set P' : ℝ → E :=
    fun s => - chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s) with hP'_def
  have hderiv_pf : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt u' (P' s) s :=
    fun s hs => hu'_deriv s hs
  have hbound_pf : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖P' s‖ ≤ C := by
    intro s hs
    have hmem : ((u' s, u s) : E × E) ∈ K := by
      refine ⟨?_, hu_mem s hs⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu'_bound s hs
    have hCs :
        ‖chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)‖ ≤ C :=
      hC ((u' s, u s) : E × E) hmem
    rw [hP'_def, norm_neg]
    exact hCs
  exact velocity_converges_of_bounded_accel_Ioo (P := u') (P' := P') (a := a)
    (b := b) (C := C) hab hderiv_pf hbound_pf

private def chartGramQuad (g : SmoothRiemannianMetric I M) (y : M)
    (z : E) (V : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g y i j z *
      chartCoord (E := E) i V * chartCoord (E := E) j V

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_eq_inner
    (g : SmoothRiemannianMetric I M) (y : M) {z : E} (V : E) :
    chartGramQuad (I := I) g y z V =
      g.inner ((extChartAt I y).symm z)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V) := by
  classical
  set x : M := (extChartAt I y).symm z with hx_def
  rw [chartGramQuad,
    ParallelTransport.inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g y (x := x) V V]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hx_def]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_pos
    (g : SmoothRiemannianMetric I M) (y : M) {z : E}
    (hz : z ∈ (extChartAt I y).target) {V : E} (hV : V ≠ 0) :
    0 < chartGramQuad (I := I) g y z V := by
  classical
  rw [chartGramQuad_eq_inner (I := I) (z := z) g y V]
  set x : M := (extChartAt I y).symm z with hx_def
  have hx_source : x ∈ (chartAt H y).source := by
    rw [hx_def, ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I y).map_target hz
  have hbase : x ∈ (trivializationAt E (TangentSpace I) y).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hx_source
  have hsymm_ne : (trivializationAt E (TangentSpace I) y).symmL ℝ x V ≠ 0 := by
    intro hzero
    apply hV
    have hround :
        ((trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ x)
            ((trivializationAt E (TangentSpace I) y).symmL ℝ x V) = V :=
      (trivializationAt E (TangentSpace I) y).continuousLinearMapAt_symmL
        (R := ℝ) hbase V
    rw [hzero, map_zero] at hround
    exact hround.symm
  exact g.pos x _ hsymm_ne

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_smul
    (g : SmoothRiemannianMetric I M) (y : M) (z : E) (a : ℝ) (V : E) :
    chartGramQuad (I := I) g y z (a • V) = a ^ 2 * chartGramQuad (I := I) g y z V := by
  classical
  unfold chartGramQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [chartCoord_smul, chartCoord_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_continuousOn
    (g : SmoothRiemannianMetric I M) (y : M) :
    ContinuousOn (fun p : E × E => chartGramQuad (I := I) g y p.1 p.2)
      ((extChartAt I y).target ×ˢ (Set.univ : Set E)) := by
  classical
  unfold chartGramQuad
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  have hG : ContinuousOn (fun p : E × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g y i j p.1)
      ((extChartAt I y).target ×ˢ (Set.univ : Set E)) :=
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g y i j).continuousOn).comp continuousOn_fst
      (fun p hp => hp.1)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.2) :=
    (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous.comp continuous_snd
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.2) :=
    (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous.comp continuous_snd
  exact (hG.mul hci.continuousOn).mul hcj.continuousOn

omit [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma exists_chartGramQuad_lower_bound
    (g : SmoothRiemannianMetric I M) (y : M) {S : Set E}
    (hS_compact : IsCompact S) (hS_sub : S ⊆ (extChartAt I y).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, ∀ V : E, m * ‖V‖ ^ 2 ≤ chartGramQuad (I := I) g y z V := by
  classical
  have _ : 0 < Module.finrank ℝ E := NeZero.pos _
  let A : E → E →L[ℝ] E →L[ℝ] ℝ := fun z =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g y i j z •
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.smulRight
          (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap)
  have hAeval : ∀ z : E, ∀ V : E,
      A z V V = chartGramQuad (I := I) g y z V := by
    intro z V
    simp [A, chartGramQuad, chartCoord, Module.Basis.coord_apply, mul_assoc]
  have hAcont : ContinuousOn A S := by
    dsimp [A]
    refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
    exact ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g y i j).continuousOn.mono hS_sub).smul
      continuousOn_const
  have hApos : ∀ z ∈ S, ∀ V : E, V ≠ 0 → 0 < A z V V := by
    intro z hz V hV
    rw [hAeval]
    exact chartGramQuad_pos (I := I) g y (hS_sub hz) hV
  obtain ⟨m, hm_pos, hm_bound⟩ :=
    DifferentialGeometry.exists_pos_mul_norm_sq_le_bilinear_of_isCompact
      hS_compact A hAcont hApos
  exact ⟨m, hm_pos, fun z hz V => by simpa only [hAeval] using hm_bound z hz V⟩


omit
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_bound_near_limit
    (g : SmoothRiemannianMetric I M) (y : M) {γ : ℝ → M} {a b c : ℝ}
    (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo a b))
    (hy_lim : Tendsto γ (𝓝[<] b) (𝓝 y))
    (hSpeedSq : ∀ s ∈ Set.Ioo a b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2) :
    ∃ (ε K : ℝ) (S : Set E), 0 < ε ∧ IsCompact S ∧
      S ⊆ interior (extChartAt I y).target ∧
      (∀ s ∈ Set.Ioo (b - ε) b,
        ‖deriv (chartCurve (I := I) y γ) s‖ ≤ K ∧
          chartCurve (I := I) y γ s ∈ S) := by
  classical
  have hy_source : y ∈ (chartAt H y).source := mem_chart_source H y
  have hy_ext_source : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hy_source
  have hy_target : extChartAt I y y ∈ (extChartAt I y).target :=
    (extChartAt I y).map_source hy_ext_source
  have hy_interior : extChartAt I y y ∈ interior (extChartAt I y).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) y hy_target
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_interior _ hy_interior
  set S : Set E := Metric.closedBall (extChartAt I y y) (ρ / 2) with hS_def
  have hS_compact : IsCompact S := isCompact_closedBall _ _
  have hS_sub : S ⊆ interior (extChartAt I y).target := by
    intro z hz
    refine hρ_sub ?_
    rw [Metric.mem_ball]
    rw [hS_def, Metric.mem_closedBall] at hz
    linarith [hz]
  have hS_ne : S.Nonempty := ⟨extChartAt I y y, by
    rw [hS_def, Metric.mem_closedBall, dist_self]; linarith⟩
  obtain ⟨m, hm_pos, hm_bound⟩ :=
    exists_chartGramQuad_lower_bound (I := I) g y hS_compact
      (hS_sub.trans interior_subset)
  set K : ℝ := c / Real.sqrt m with hK_def
  have hu_lim : Tendsto (chartCurve (I := I) y γ) (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
    have hcont_at : ContinuousAt (extChartAt I y) y :=
      (continuousAt_extChartAt (I := I) y)
    have : Tendsto (fun s => extChartAt I y (γ s)) (𝓝[<] b) (𝓝 (extChartAt I y y)) :=
      hcont_at.tendsto.comp hy_lim
    convert! this using 1
  have hu_mem_ev : ∀ᶠ s in 𝓝[<] b, chartCurve (I := I) y γ s ∈ S := by
    have hball_nhds : Metric.closedBall (extChartAt I y y) (ρ / 2) ∈
        𝓝 (extChartAt I y y) :=
      Metric.closedBall_mem_nhds _ (by linarith)
    exact hu_lim hball_nhds
  have hsrc_ev : ∀ᶠ s in 𝓝[<] b, γ s ∈ (chartAt H y).source := by
    have hsrc_nhds : (chartAt H y).source ∈ 𝓝 y :=
      (chartAt H y).open_source.mem_nhds hy_source
    exact hy_lim hsrc_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (Filter.inter_mem hu_mem_ev hsrc_ev)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  set δ : ℝ := min δ₀ ((b - a) / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ_le2 : δ ≤ (b - a) / 2 := min_le_right _ _
  have hba_gt : a < b - δ := by linarith
  refine ⟨δ, K, S, hδ_pos, hS_compact, hS_sub, ?_⟩
  intro s hs
  have hs_ball : s ∈ Metric.ball b δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    refine ⟨by linarith [hs.1, hδ_le], by linarith [hs.2]⟩
  have hs_Ioo : s ∈ Set.Ioo a b := ⟨lt_trans hba_gt hs.1, hs.2⟩
  have hs_Iio : s ∈ Set.Iio b := hs.2
  have hs_both : chartCurve (I := I) y γ s ∈ S ∧ γ s ∈ (chartAt H y).source :=
    hU_sub ⟨hδ₀_sub hs_ball, hs_Iio⟩
  obtain ⟨hu_memS, hγ_source⟩ := hs_both
  refine ⟨?_, hu_memS⟩
  set V : E := deriv (chartCurve (I := I) y γ) s with hV_def
  have hVeq : (fderiv ℝ ((extChartAt I y) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ) = V := by
    rw [hV_def, deriv]; rfl
  have hγ_s : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
    (hγ_mdiff s hs_Ioo).mdifferentiableAt (isOpen_Ioo.mem_nhds hs_Ioo)
  have hraw := raw_mfderiv_eq_symmL_fderiv_at (I := I) (γ := γ) (α := y)
    (s := s) hγ_s hγ_source
  rw [hVeq] at hraw
  have hinv : (extChartAt I y).symm (chartCurve (I := I) y γ s) = γ s := by
    rw [ParallelTransport.chartCurve_def]
    exact (extChartAt I y).left_inv (by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγ_source)
  have hspeed_eq :
      chartGramQuad (I := I) g y (chartCurve (I := I) y γ s) V =
        (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) := by
    rw [chartGramQuad_eq_inner (I := I) (z := chartCurve (I := I) y γ s) g y V, hinv]
    rw [← hraw]
    rfl
  have hQ_le : chartGramQuad (I := I) g y (chartCurve (I := I) y γ s) V ≤ c ^ 2 := by
    rw [hspeed_eq]; exact hSpeedSq s hs_Ioo
  have hlow : m * ‖V‖ ^ 2 ≤ c ^ 2 :=
    le_trans (hm_bound (chartCurve (I := I) y γ s) hu_memS V) hQ_le
  have hVsq_le : ‖V‖ ^ 2 ≤ c ^ 2 / m := by
    rw [le_div_iff₀ hm_pos]; linarith [hlow]
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [hK_def]
  rw [le_div_iff₀ hsqrt_m_pos]
  have hlhs_nn : 0 ≤ ‖V‖ * Real.sqrt m := mul_nonneg (norm_nonneg _) hsqrt_m_pos.le
  have hsq : (‖V‖ * Real.sqrt m) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
    calc ‖V‖ ^ 2 * m ≤ (c ^ 2 / m) * m :=
          mul_le_mul_of_nonneg_right hVsq_le hm_pos.le
      _ = c ^ 2 := by field_simp
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hlhs_nn, Real.sqrt_sq hc_nonneg] at this




end DifferentialGeometry.Geometry.Comparison.HopfRinow
end


section
open DifferentialGeometry.Geometry.Connection


open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow




open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem exists_isGeodesicOn_Ioo_at
    (g : SmoothRiemannianMetric I M) (y : M) (w : TangentSpace I y) :
    ∃ (η : ℝ → M) (δ : ℝ), 0 < δ ∧ η 0 = y ∧
      IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨η, f, hf0, hηproj, hη0, hf_int, _hgeo⟩ := Geodesic.Local.exists_geodesic_with_initial_velocity_at
    (I := I) g y w
  subst hηproj
  have hηt : ∀ t, Geodesic.Local.projectCurve (I := I) f t = (f t).proj := fun _ => rfl
  have hf0proj : (f 0).proj = y := by rw [hf0]
  have hηcont : ContinuousAt (Geodesic.Local.projectCurve (I := I) f) 0 := by
    have hc : Continuous (fun p : TangentBundle I M => p.proj) :=
      FiberBundle.continuous_proj E (TangentSpace I)
    exact hc.continuousAt.comp hf_int.continuousAt
  obtain ⟨ε, hε, hf_on⟩ := isMIntegralCurveAt_iff'.mp hf_int
  have hsrc_nhds : {t : ℝ | (f t).proj ∈ (chartAt H y).source} ∈ 𝓝 (0 : ℝ) := by
    have hopen : IsOpen ((chartAt H y).source) := (chartAt H y).open_source
    have hmem : (f 0).proj ∈ (chartAt H y).source := by
      rw [hf0proj]; exact mem_chart_source H y
    exact hηcont.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hball_nhds hsrc_nhds)
  refine ⟨Geodesic.Local.projectCurve (I := I) f, δ, hδ, hη0, ?_⟩
  intro t ht
  have htball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩
  have ht_both := hδ_sub htball
  have ht_ballε : t ∈ Metric.ball (0 : ℝ) ε := ht_both.1
  have ht_source : (f t).proj ∈ (chartAt H y).source := ht_both.2
  have hf_at_t : IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g y) t :=
    hf_on.isMIntegralCurveAt (Metric.isOpen_ball.mem_nhds ht_ballε)
  have hgeo_at : IsGeodesicAt (I := I) g (Geodesic.Local.projectCurve (I := I) f) t :=
    ⟨y, f, hηt, ht_source, hf_at_t⟩
  exact hgeo_at.hasGeodesicEquationAt g

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem exists_isGeodesicOn_Ioo_at_velocity
    (g : SmoothRiemannianMetric I M) (y : M) (w : TangentSpace I y) :
    ∃ (η : ℝ → M) (δ : ℝ), 0 < δ ∧ η 0 = y ∧ ContinuousAt η 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) : E) = (w : E) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t) ∧
      (∀ t ∈ Set.Ioo (-δ) δ, η t ∈ (chartAt H y).source) ∧
      IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨η, f, hf0, hηproj, hη0, hf_int, _hgeo⟩ := Geodesic.Local.exists_geodesic_with_initial_velocity_at
    (I := I) g y w
  subst hηproj
  have hηt : ∀ t, Geodesic.Local.projectCurve (I := I) f t = (f t).proj := fun _ => rfl
  have hf0proj : (f 0).proj = y := by rw [hf0]
  have hηcont : ContinuousAt (Geodesic.Local.projectCurve (I := I) f) 0 := by
    have hc : Continuous (fun p : TangentBundle I M => p.proj) :=
      FiberBundle.continuous_proj E (TangentSpace I)
    exact hc.continuousAt.comp hf_int.continuousAt
  obtain ⟨ε, hε, hf_on⟩ := isMIntegralCurveAt_iff'.mp hf_int
  have hsrc_nhds : {t : ℝ | (f t).proj ∈ (chartAt H y).source} ∈ 𝓝 (0 : ℝ) := by
    have hopen : IsOpen ((chartAt H y).source) := (chartAt H y).open_source
    have hmem : (f 0).proj ∈ (chartAt H y).source := by
      rw [hf0proj]; exact mem_chart_source H y
    exact hηcont.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hball_nhds hsrc_nhds)
  have hf0_source : (f 0).proj ∈ (chartAt H y).source := by
    rw [hf0proj]; exact mem_chart_source H y
  have hmf : mfderiv 𝓘(ℝ, ℝ) I (fun t => (f t).proj) 0 (1 : ℝ) = (f 0).snd :=
    IsMIntegralCurveAt.mfderiv_proj_one (I := I) (g := g) (α := y) (t₀ := 0)
      hf_int hf0_source
  have hf0snd : ((f 0).snd : E) = (w : E) := by rw [hf0]
  have hf_at_t : ∀ t ∈ Set.Ioo (-δ) δ,
      IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g y) t ∧
        (f t).proj ∈ (chartAt H y).source := by
    intro t ht
    have htball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩
    have ht_both := hδ_sub htball
    exact ⟨hf_on.isMIntegralCurveAt (Metric.isOpen_ball.mem_nhds ht_both.1), ht_both.2⟩
  refine ⟨Geodesic.Local.projectCurve (I := I) f, δ, hδ, hη0, hηcont, ?_, ?_, ?_, ?_⟩
  · rw [show (Geodesic.Local.projectCurve (I := I) f) = (fun t => (f t).proj) from rfl, hmf, hf0snd]
  · intro t ht
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent f t :=
      (hf_at_t t ht).1.hasMFDerivAt.mdifferentiableAt
    have hpd : MDifferentiableAt I.tangent I
        (Bundle.TotalSpace.proj : TangentBundle I M → M) (f t) :=
      (Bundle.contMDiffAt_proj (E := (TangentSpace I : M → Type _)) (n := 1)).mdifferentiableAt
        (by norm_num)
    exact (hpd.comp t hfd)
  · intro t ht
    exact (hf_at_t t ht).2
  · intro t ht
    have hgeo_at : IsGeodesicAt (I := I) g (Geodesic.Local.projectCurve (I := I) f) t :=
      ⟨y, f, hηt, (hf_at_t t ht).2, (hf_at_t t ht).1⟩
    exact hgeo_at.hasGeodesicEquationAt g




end DifferentialGeometry.Geometry.Comparison.HopfRinow
end


section


open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow




open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_extends_past_finite_endpoint
    (g : SmoothRiemannianMetric I M) {γ η : ℝ → M} {T δ : ℝ} (hδ : 0 < δ)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Iio T))
    (hη : IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Set.Iio T)] (fun t => η (t - T))) :
    ∃ γ' : ℝ → M,
      IsGeodesicOn (I := I) g γ' (Set.Iio (T + δ)) ∧
      (∀ t < T, γ' t = γ t) := by
  refine ⟨fun t => if t < T then γ t else η (t - T),
    Geodesic.Flow.isGeodesicOn_glue_at_limit (I := I) g hδ hγ hη hmatch, ?_⟩
  intro t ht
  simp only [ite_eq_left ht]

def hasGeodesicExtension
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (b : ℝ) : Prop :=
  ∃ (η : ℝ → M) (δ : ℝ), 0 < δ ∧
    IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ) ∧
    (∀ t ∈ Set.Ioo (-δ) δ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t) ∧
    γ =ᶠ[nhdsWithin b (Set.Iio b)] (fun t => η (t - b))

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPhaseVF_orbit_uniqueness_Icc_left
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set (E × E)} (hK_compact : IsCompact K)
    (hK_subset : K ⊆ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    {a b : ℝ}
    {c₁ c₂ : ℝ → E × E}
    (hc₁_cont : ContinuousOn c₁ (Set.Icc a b))
    (hc₂_cont : ContinuousOn c₂ (Set.Icc a b))
    (hc₁_deriv : ∀ s ∈ Set.Ioc a b,
      HasDerivWithinAt c₁ (Geodesic.Flow.chartPhaseVF (I := I) g α (c₁ s)) (Set.Iic s) s)
    (hc₂_deriv : ∀ s ∈ Set.Ioc a b,
      HasDerivWithinAt c₂ (Geodesic.Flow.chartPhaseVF (I := I) g α (c₂ s)) (Set.Iic s) s)
    (hc₁_in_K : ∀ s ∈ Set.Ioc a b, c₁ s ∈ K)
    (hc₂_in_K : ∀ s ∈ Set.Ioc a b, c₂ s ∈ K)
    (h_eq_at_b : c₁ b = c₂ b) :
    Set.EqOn c₁ c₂ (Set.Icc a b) := by
  obtain ⟨L, hLip⟩ :=
    chartPhaseVF_lipschitzOnWith_of_compact (I := I) g α hK_compact hK_subset
  exact ODE_solution_unique_of_mem_Icc_left
    (v := fun _ z => Geodesic.Flow.chartPhaseVF (I := I) g α z) (s := fun _ => K) (K := L)
    (fun t _ => hLip) hc₁_cont hc₁_deriv hc₁_in_K hc₂_cont hc₂_deriv hc₂_in_K h_eq_at_b

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem endpointCont_of_lim
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ}
    (y : M)
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (_hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b))
    (hy_metric : Tendsto γ (nhdsWithin b (Set.Iio b))
      (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace y)) :
    hasGeodesicExtension (I := I) g γ b := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hγ_mdiff_on : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo aL b) :=
    hγ_smooth.mdifferentiableOn (by norm_num)
  have hy_mfld : Tendsto γ (𝓝[<] b) (𝓝 y) :=
    tendsto_nhds_of_tendsto_metric_nhds (I := I) (l := 𝓝[<] b) (f := γ) (p := y)
      hy_metric
  set u : ℝ → E := chartCurve (I := I) y γ with hu_def
  have hy_source : y ∈ (chartAt H y).source := mem_chart_source H y
  have hy_ext_source : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hy_source
  have hy_target : extChartAt I y y ∈ (extChartAt I y).target :=
    (extChartAt I y).map_source hy_ext_source
  have hy_interior : extChartAt I y y ∈ interior (extChartAt I y).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) y hy_target
  have hu_lim : Tendsto u (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
    have hcont_at : ContinuousAt (extChartAt I y) y := continuousAt_extChartAt (I := I) y
    have := hcont_at.tendsto.comp hy_mfld
    have hchart : (extChartAt I y) ∘ γ = chartCurve (I := I) y γ := by
      rfl
    rw [hchart] at this
    rw [hu_def]
    exact this
  have hsrc_ev : ∀ᶠ s in 𝓝[<] b, γ s ∈ (chartAt H y).source :=
    hy_mfld ((chartAt H y).open_source.mem_nhds hy_source)
  obtain ⟨ε, K₁, S, hε, hS_compact, hS_sub, hbound⟩ :=
    chartVelocity_bound_near_limit (I := I) g y (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_mdiff_on hy_mfld hSpeedSq
  obtain ⟨a₀, ha₀_lt, ha₀_source⟩ :
      ∃ a₀ < b, ∀ s ∈ Set.Ioo a₀ b, γ s ∈ (chartAt H y).source := by
    obtain ⟨U, hU_nhds, hU_sub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hsrc_ev
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨b - ρ, by linarith, fun s hs => ?_⟩
    have hs_ball : s ∈ Metric.ball b ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hU_sub ⟨hρ_sub hs_ball, hs.2⟩
  set a : ℝ := max (max (b - ε) a₀) aL with ha_def
  have ha_lt_b : a < b := max_lt (max_lt (by linarith) ha₀_lt) haLb
  have ha_ge_ε : b - ε ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha_ge_a₀ : a₀ ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha_ge_aL : aL ≤ a := le_max_right _ _
  have hsub_aL : Set.Ioo a b ⊆ Set.Ioo aL b :=
    fun s hs => ⟨lt_of_le_of_lt ha_ge_aL hs.1, hs.2⟩
  have hsrc_on : ∀ s ∈ Set.Ioo a b, γ s ∈ (chartAt H y).source :=
    fun s hs => ha₀_source s ⟨lt_of_le_of_lt ha_ge_a₀ hs.1, hs.2⟩
  have hbound_on : ∀ s ∈ Set.Ioo a b,
      ‖deriv u s‖ ≤ K₁ ∧ u s ∈ S := by
    intro s hs
    have : s ∈ Set.Ioo (b - ε) b := ⟨lt_of_le_of_lt ha_ge_ε hs.1, hs.2⟩
    simpa [hu_def] using hbound s this
  have hγ_contAt : ∀ s ∈ Set.Ioo a b, ContinuousAt γ s := by
    intro s hs
    have hs_Ioo : s ∈ Set.Ioo aL b := hsub_aL hs
    exact ((hγ_smooth.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hs_Ioo))
  have hγ_mdiffAt : ∀ s ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
    intro s hs
    have hs_Ioo : s ∈ Set.Ioo aL b := hsub_aL hs
    exact (hγ_mdiff_on s hs_Ioo).mdifferentiableAt (isOpen_Ioo.mem_nhds hs_Ioo)
  have hODE_γ : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (deriv u)
        (- chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s)) s := by
    intro s hs
    have hgeq : HasGeodesicEquationAt (I := I) g γ s := _hγ s (hsub_aL hs)
    simpa [hu_def] using
      Geodesic.Local.hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity_uniq (I := I) g y
        (γ := γ) (t := s) (hγ_contAt s hs) (hsrc_on s hs) hgeq
  have hDeriv_γ : ∀ s ∈ Set.Ioo a b, HasDerivAt u (deriv u s) s := by
    intro s hs
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (γ s) :=
      mdifferentiableAt_extChartAt (I := I) (x := y) (hsrc_on s hs)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I y) ∘ γ) s :=
      hφ_mdiff.comp s (hγ_mdiffAt s hs)
    have hdiff : DifferentiableAt ℝ ((extChartAt I y) ∘ γ) s :=
      hcomp.differentiableAt
    have hchart : (extChartAt I y) ∘ γ = u := by
      rw [hu_def]
      rfl
    rw [← hchart]
    exact hdiff.hasDerivAt
  obtain ⟨wγ, hwγ⟩ :=
    chartVelocity_converges_at_finite_endpoint_Ioo (I := I) g y
      (u := u) (u' := deriv u) (a := a) (b := b) (K₁ := K₁) (S := S)
      ha_lt_b hS_compact hS_sub
      (fun s hs => by simpa [hu_def] using hODE_γ s hs)
      (fun s hs => (hbound_on s hs).1)
      (fun s hs => (hbound_on s hs).2)
  set w : TangentSpace I y :=
    (trivializationAt E (TangentSpace I) y).symmL ℝ y wγ with hw_def
  obtain ⟨η, δ, hδ, hη0, hηcont, hη_mfd, hη_mdiffOn, hη_sourceOn, hη_geo⟩ :=
    exists_isGeodesicOn_Ioo_at_velocity (I := I) g y w
  refine ⟨η, δ, hδ, hη_geo, hη_mdiffOn, ?_⟩
  have hδ_mem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hη_chartVelocity0 : deriv (chartCurve (I := I) y η) 0 = wγ := by
    have hη0_source : η 0 ∈ (chartAt H y).source := by rw [hη0]; exact hy_source
    have hη_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 := hη_mdiffOn 0 hδ_mem0
    have hCC := chartCoord_mfderiv_eq_fderiv_at (I := I) (γ := η) (α := y)
      (s := 0) hη_mdiff0 hη0_source
    have hbase : (η 0) ∈ (trivializationAt E (TangentSpace I) y).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hη0_source
    have hround :
        ((trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ (η 0))
            ((mfderiv 𝓘(ℝ, ℝ) I η 0 : ℝ →L[ℝ] _) (1 : ℝ)) = wγ := by
      rw [hη_mfd, hw_def, hη0]
      exact (trivializationAt E (TangentSpace I) y).continuousLinearMapAt_symmL
        (R := ℝ) (by rw [TangentBundle.trivializationAt_baseSet]; exact hy_source) wγ
    have hderiv_eq : deriv (chartCurve (I := I) y η) 0 =
        (fderiv ℝ ((extChartAt I y) ∘ η) 0 : ℝ →L[ℝ] E) (1 : ℝ) := by
      rw [deriv]; rfl
    rw [hderiv_eq, ← hCC, hround]
  set uη : ℝ → E := chartCurve (I := I) y η with huη_def
  have hη_contOn : ∀ t ∈ Set.Ioo (-δ) δ, ContinuousAt η t :=
    fun t ht => (hη_mdiffOn t ht).continuousAt
  have hDeriv_η : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt uη (deriv uη t) t := by
    intro t ht
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (η t) :=
      mdifferentiableAt_extChartAt (I := I) (x := y) (hη_sourceOn t ht)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I y) ∘ η) t :=
      hφ_mdiff.comp t (hη_mdiffOn t ht)
    have hdiff : DifferentiableAt ℝ ((extChartAt I y) ∘ η) t :=
      hcomp.differentiableAt
    have hchart : (extChartAt I y) ∘ η = uη := by
      rw [huη_def]
      rfl
    rw [← hchart]
    exact hdiff.hasDerivAt
  have hODE_η : ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (deriv uη)
        (- chartChristoffelContraction (I := I) g y (deriv uη t) (deriv uη t) (uη t)) t := by
    intro t ht
    simpa [huη_def] using
      Geodesic.Local.hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity_uniq (I := I) g y
        (γ := η) (t := t) (hη_contOn t ht) (hη_sourceOn t ht) (hη_geo t ht)
  have huη0 : uη 0 = extChartAt I y y := by rw [huη_def, ParallelTransport.chartCurve_def, hη0]
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hφy_in_S : extChartAt I y y ∈ S := by
    refine hS_closed.mem_of_tendsto hu_lim ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt_b] with s hs using (hbound_on s hs).2
  have hwγ_norm : ‖wγ‖ ≤ K₁ := by
    refine le_of_tendsto (Tendsto.norm hwγ) ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt_b] with s hs using (hbound_on s hs).1
  set cγ : ℝ → E × E := fun s => if s < b then (u s, deriv u s)
    else (extChartAt I y y, wγ) with hcγ_def
  set cη : ℝ → E × E := fun s => (uη (s - b), deriv uη (s - b)) with hcη_def
  have hcγ_lt : ∀ s, s < b → cγ s = (u s, deriv u s) := fun s hs => by
    simp only [hcγ_def, ite_eq_left hs]
  have hcγ_b : cγ b = (extChartAt I y y, wγ) := by
    simp only [hcγ_def, ite_eq_right (lt_irrefl b)]
  have hcγ_deriv_open : ∀ s ∈ Set.Ioo a b,
      HasDerivAt cγ (Geodesic.Flow.chartPhaseVF (I := I) g y (cγ s)) s := by
    intro s hs
    have heq : cγ =ᶠ[𝓝 s] (fun r => (u r, deriv u r)) := by
      filter_upwards [isOpen_Iio.mem_nhds hs.2] with r hr using hcγ_lt r hr
    have hpair : HasDerivAt (fun r => (u r, deriv u r))
        (deriv u s,
          - chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s)) s :=
      (hDeriv_γ s hs).prodMk (hODE_γ s hs)
    rw [hcγ_lt s hs.2, Geodesic.Flow.chartPhaseVF_mk]
    exact hpair.congr_of_eventuallyEq heq
  set Uγ : ℝ → E := fun s => (cγ s).1 with hUγ_def
  set Vγ : ℝ → E := fun s => (cγ s).2 with hVγ_def
  have hUγ_eq : ∀ s, s < b → Uγ s = u s := fun s hs => by
    simp only [hUγ_def, hcγ_lt s hs]
  have hVγ_eq : ∀ s, s < b → Vγ s = deriv u s := fun s hs => by
    simp only [hVγ_def, hcγ_lt s hs]
  have hUγ_b : Uγ b = extChartAt I y y := by simp only [hUγ_def, hcγ_b]
  have hVγ_b : Vγ b = wγ := by simp only [hVγ_def, hcγ_b]
  have hAccel_lim : Tendsto
      (fun s => - chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s))
      (𝓝[<] b)
      (𝓝 (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))) := by
    have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g y
    have hcontAt : ContinuousAt
        (fun p : E × E => chartChristoffelContraction (I := I) g y p.1 p.1 p.2)
        (wγ, extChartAt I y y) :=
      (hΓcont.continuousAt (((isOpen_univ.prod isOpen_interior)).mem_nhds
        ⟨Set.mem_univ _, hy_interior⟩))
    have hpair_lim : Tendsto (fun s => ((deriv u s, u s) : E × E)) (𝓝[<] b)
        (𝓝 (wγ, extChartAt I y y)) := hwγ.prodMk_nhds hu_lim
    exact (hcontAt.tendsto.comp hpair_lim).neg
  have hIoo_nhdsLT : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT ha_lt_b
  have hUγ_diffOn : DifferentiableOn ℝ Uγ (Set.Ioo a b) := by
    intro s hs
    refine ((hDeriv_γ s hs).differentiableAt.differentiableWithinAt).congr
      (fun r hr => (hUγ_eq r hr.2)) (hUγ_eq s hs.2)
  have hVγ_diffOn : DifferentiableOn ℝ Vγ (Set.Ioo a b) := by
    intro s hs
    refine ((hODE_γ s hs).differentiableAt.differentiableWithinAt).congr
      (fun r hr => (hVγ_eq r hr.2)) (hVγ_eq s hs.2)
  have hUγ_contAt : ContinuousWithinAt Uγ (Set.Ioo a b) b := by
    have ht : Tendsto Uγ (𝓝[<] b) (𝓝 (extChartAt I y y)) :=
      hu_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hUγ_eq s hs).symm)
    have : Tendsto Uγ (𝓝[Set.Ioo a b] b) (𝓝 (Uγ b)) := by
      rw [hUγ_b]; exact ht.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    exact this
  have hVγ_contAt : ContinuousWithinAt Vγ (Set.Ioo a b) b := by
    have ht : Tendsto Vγ (𝓝[<] b) (𝓝 wγ) :=
      hwγ.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hVγ_eq s hs).symm)
    have : Tendsto Vγ (𝓝[Set.Ioo a b] b) (𝓝 (Vγ b)) := by
      rw [hVγ_b]; exact ht.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    exact this
  have hderiv_Uγ_lim : Tendsto (fun s => deriv Uγ s) (𝓝[<] b) (𝓝 wγ) := by
    refine hwγ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have heq : Uγ =ᶠ[𝓝 s] u := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with r hr using hUγ_eq r hr
    exact (heq.deriv_eq).symm
  have hderiv_Vγ_lim : Tendsto (fun s => deriv Vγ s) (𝓝[<] b)
      (𝓝 (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))) := by
    refine hAccel_lim.congr' ?_
    filter_upwards [hIoo_nhdsLT] with s hsa
    have heqV : Vγ =ᶠ[𝓝 s] deriv u := by
      filter_upwards [isOpen_Iio.mem_nhds hsa.2] with r hr using hVγ_eq r hr
    rw [heqV.deriv_eq, (hODE_γ s hsa).deriv]
  have hUγ_bderiv : HasDerivWithinAt Uγ wγ (Set.Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hUγ_diffOn hUγ_contAt hIoo_nhdsLT hderiv_Uγ_lim
  have hVγ_bderiv : HasDerivWithinAt Vγ
      (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))
      (Set.Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hVγ_diffOn hVγ_contAt hIoo_nhdsLT hderiv_Vγ_lim
  have hcγ_bderiv : HasDerivWithinAt cγ (Geodesic.Flow.chartPhaseVF (I := I) g y (cγ b))
      (Set.Iic b) b := by
    have hprod : HasDerivWithinAt cγ
        (wγ, - chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))
        (Set.Iic b) b := hUγ_bderiv.prodMk hVγ_bderiv
    rw [hcγ_b, Geodesic.Flow.chartPhaseVF_mk]
    exact hprod
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_interior _ hy_interior
  set Kset : Set (E × E) :=
    Metric.closedBall (extChartAt I y y) (R / 2) ×ˢ Metric.closedBall (0 : E) (K₁ + 1)
    with hKset_def
  have hKset_compact : IsCompact Kset :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKset_sub : Kset ⊆ (interior (extChartAt I y).target) ×ˢ (Set.univ : Set E) := by
    intro p hp
    refine ⟨hR_sub ?_, Set.mem_univ _⟩
    rw [Metric.mem_ball]
    have := hp.1; rw [Metric.mem_closedBall] at this
    linarith
  have hpair_in_Kset : ((extChartAt I y y, wγ) : E × E) ∈ Kset := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_self]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hKset_nhds : Kset ∈ 𝓝 ((extChartAt I y y, wγ) : E × E) := by
    rw [hKset_def, nhds_prod_eq]
    refine Filter.prod_mem_prod (Metric.closedBall_mem_nhds _ (by linarith))
      (Metric.closedBall_mem_nhds_of_mem ?_)
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcγ_lim : Tendsto cγ (𝓝[<] b) (𝓝 ((extChartAt I y y, wγ) : E × E)) := by
    refine (hu_lim.prodMk_nhds hwγ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hcγ_lt s hs).symm
  have huη_contAt0 : ContinuousAt uη 0 := (hDeriv_η 0 hδ_mem0).continuousAt
  have hduη_contAt0 : ContinuousAt (deriv uη) 0 := (hODE_η 0 hδ_mem0).continuousAt
  have hshift0 : Tendsto (fun s : ℝ => s - b) (𝓝[<] b) (𝓝 (0 : ℝ)) := by
    have : Tendsto (fun s : ℝ => s - b) (𝓝 b) (𝓝 (0 : ℝ)) := by
      have hc := (continuous_sub_right b).tendsto b
      simpa using hc
    exact this.mono_left nhdsWithin_le_nhds
  have hcη_lim : Tendsto cη (𝓝[<] b) (𝓝 ((extChartAt I y y, wγ) : E × E)) := by
    have hu0 : Tendsto (fun s => uη (s - b)) (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
      have := huη_contAt0.tendsto.comp hshift0
      rwa [huη0] at this
    have hdu0 : Tendsto (fun s => deriv uη (s - b)) (𝓝[<] b) (𝓝 wγ) := by
      have := hduη_contAt0.tendsto.comp hshift0
      rwa [hη_chartVelocity0] at this
    exact hu0.prodMk_nhds hdu0
  have hev_all : ∀ᶠ s in 𝓝[<] b,
      cγ s ∈ Kset ∧ cη s ∈ Kset ∧ (s - b) ∈ Set.Ioo (-δ) δ := by
    have h1 : ∀ᶠ s in 𝓝[<] b, cγ s ∈ Kset := hcγ_lim hKset_nhds
    have h2 : ∀ᶠ s in 𝓝[<] b, cη s ∈ Kset := hcη_lim hKset_nhds
    have h3 : ∀ᶠ s in 𝓝[<] b, (s - b) ∈ Set.Ioo (-δ) δ :=
      hshift0 (isOpen_Ioo.mem_nhds hδ_mem0)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 using ⟨hs1, hs2, hs3⟩
  obtain ⟨a', ha'_lt, ha'_all⟩ :
      ∃ a' < b, ∀ s ∈ Set.Ioo a' b,
        cγ s ∈ Kset ∧ cη s ∈ Kset ∧ (s - b) ∈ Set.Ioo (-δ) δ := by
    obtain ⟨U, hU_nhds, hU_sub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_all
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨b - ρ, by linarith, fun s hs => ?_⟩
    have hs_ball : s ∈ Metric.ball b ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hU_sub ⟨hρ_sub hs_ball, hs.2⟩
  set a₁ : ℝ := max a a' with ha₁_def
  have ha₁_lt : a₁ < b := max_lt ha_lt_b ha'_lt
  set a'' : ℝ := (a₁ + b) / 2 with ha''_def
  have ha''_gt_a₁ : a₁ < a'' := by rw [ha''_def]; linarith
  have ha''_lt : a'' < b := by rw [ha''_def]; linarith
  have ha''_gt_a : a < a'' := lt_of_le_of_lt (le_max_left _ _) ha''_gt_a₁
  have ha''_gt_a' : a' < a'' := lt_of_le_of_lt (le_max_right _ _) ha''_gt_a₁
  have hsub_a'' : Set.Ioo a'' b ⊆ Set.Ioo a b :=
    fun s hs => ⟨lt_of_lt_of_le ha''_gt_a hs.1.le, hs.2⟩
  have hsub_a''' : Set.Ioo a'' b ⊆ Set.Ioo a' b :=
    fun s hs => ⟨lt_of_lt_of_le ha''_gt_a' hs.1.le, hs.2⟩
  have hIcc_lt_sub : ∀ s ∈ Set.Icc a'' b, s < b → s ∈ Set.Ioo a b :=
    fun s hs hlt => ⟨lt_of_lt_of_le ha''_gt_a hs.1, hlt⟩
  have hIcc_lt_sub' : ∀ s ∈ Set.Icc a'' b, s < b → s ∈ Set.Ioo a' b :=
    fun s hs hlt => ⟨lt_of_lt_of_le ha''_gt_a' hs.1, hlt⟩
  have hcη_deriv_at : ∀ s : ℝ, (s - b) ∈ Set.Ioo (-δ) δ →
      HasDerivAt cη (Geodesic.Flow.chartPhaseVF (I := I) g y (cη s)) s := by
    intro s hsh
    have h1 : HasDerivAt (fun r => uη (r - b)) (deriv uη (s - b)) s :=
      (hDeriv_η (s - b) hsh).comp_sub_const s b
    have h2 : HasDerivAt (fun r => deriv uη (r - b))
        (- chartChristoffelContraction (I := I) g y (deriv uη (s - b)) (deriv uη (s - b))
          (uη (s - b))) s :=
      (hODE_η (s - b) hsh).comp_sub_const s b
    have := h1.prodMk h2
    rw [hcη_def, Geodesic.Flow.chartPhaseVF_mk]
    exact this
  have hcη_deriv_open : ∀ s ∈ Set.Ioo a'' b,
      HasDerivAt cη (Geodesic.Flow.chartPhaseVF (I := I) g y (cη s)) s :=
    fun s hs => hcη_deriv_at s (ha'_all s (hsub_a''' hs)).2.2
  have hcη_b : cη b = (extChartAt I y y, wγ) := by
    simp only [hcη_def, sub_self, huη0, hη_chartVelocity0]
  have h_eq_at_b : cγ b = cη b := by rw [hcγ_b, hcη_b]
  have hcγ_deriv_Ioc : ∀ s ∈ Set.Ioc a'' b,
      HasDerivWithinAt cγ (Geodesic.Flow.chartPhaseVF (I := I) g y (cγ s)) (Set.Iic s) s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hcγ_deriv_open s (hsub_a'' ⟨hs.1, hlt⟩)).hasDerivWithinAt
    · rw [heq]; exact hcγ_bderiv
  have hcη_deriv_Ioc : ∀ s ∈ Set.Ioc a'' b,
      HasDerivWithinAt cη (Geodesic.Flow.chartPhaseVF (I := I) g y (cη s)) (Set.Iic s) s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hcη_deriv_open s ⟨hs.1, hlt⟩).hasDerivWithinAt
    · rw [heq]
      exact (hcη_deriv_at b (by rw [sub_self]; exact hδ_mem0)).hasDerivWithinAt
  have hContAt_b : ∀ (cf : ℝ → E × E) (L : E × E), cf b = L →
      Tendsto cf (𝓝[<] b) (𝓝 L) → ContinuousWithinAt cf (Set.Icc a'' b) b := by
    intro cf L hval hlim
    have hIic : Tendsto cf (𝓝[Set.Iic b] b) (𝓝 L) := by
      rw [show Set.Iic b = Set.Iio b ∪ {b} from (Set.Iio_union_right).symm,
        nhdsWithin_union, Filter.tendsto_sup]
      refine ⟨hlim, ?_⟩
      rw [nhdsWithin_singleton, Filter.tendsto_pure_left]
      intro s hs; rw [hval]; exact mem_of_mem_nhds hs
    have hmono : Tendsto cf (𝓝[Set.Icc a'' b] b) (𝓝 L) :=
      hIic.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    change Tendsto cf (𝓝[Set.Icc a'' b] b) (𝓝 (cf b))
    rw [hval]; exact hmono
  have hcγ_contOn : ContinuousOn cγ (Set.Icc a'' b) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact ((hcγ_deriv_open s (hIcc_lt_sub s hs hlt)).continuousAt).continuousWithinAt
    · rw [show s = b from heq]
      exact hContAt_b cγ (extChartAt I y y, wγ) hcγ_b hcγ_lim
  have hcη_contOn : ContinuousOn cη (Set.Icc a'' b) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact ((hcη_deriv_at s
      (ha'_all s (hIcc_lt_sub' s hs hlt)).2.2).continuousAt).continuousWithinAt
    · rw [show s = b from heq]
      exact hContAt_b cη (extChartAt I y y, wγ) hcη_b hcη_lim
  have hcγ_in_K : ∀ s ∈ Set.Ioc a'' b, cγ s ∈ Kset := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (ha'_all s (hsub_a''' ⟨hs.1, hlt⟩)).1
    · subst heq; rw [hcγ_b]; exact hpair_in_Kset
  have hcη_in_K : ∀ s ∈ Set.Ioc a'' b, cη s ∈ Kset := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (ha'_all s (hsub_a''' ⟨hs.1, hlt⟩)).2.1
    · subst heq; rw [hcη_b]; exact hpair_in_Kset
  have hEqOn : Set.EqOn cγ cη (Set.Icc a'' b) :=
    chartPhaseVF_orbit_uniqueness_Icc_left (I := I) g y hKset_compact hKset_sub
      hcγ_contOn hcη_contOn hcγ_deriv_Ioc hcη_deriv_Ioc hcγ_in_K hcη_in_K h_eq_at_b
  refine Filter.eventually_of_mem (U := Set.Ioo a'' b) (Ioo_mem_nhdsLT ha''_lt) ?_
  intro s hs
  have hs_Icc : s ∈ Set.Icc a'' b := ⟨hs.1.le, hs.2.le⟩
  have hpair_eq : cγ s = cη s := hEqOn hs_Icc
  have hfst : u s = uη (s - b) := by
    have : (cγ s).1 = (cη s).1 := by rw [hpair_eq]
    rwa [hcγ_lt s hs.2, hcη_def] at this
  have hγ_source_s : γ s ∈ (chartAt H y).source := hsrc_on s (hsub_a'' hs)
  have hη_source_s : η (s - b) ∈ (chartAt H y).source :=
    hη_sourceOn (s - b) (ha'_all s (hsub_a''' hs)).2.2
  have hγ_ext_source : γ s ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγ_source_s
  have hη_ext_source : η (s - b) ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hη_source_s
  have hround_γ : (extChartAt I y).symm (extChartAt I y (γ s)) = γ s :=
    (extChartAt I y).left_inv hγ_ext_source
  have hround_η : (extChartAt I y).symm (extChartAt I y (η (s - b))) = η (s - b) :=
    (extChartAt I y).left_inv hη_ext_source
  have hu_s : u s = extChartAt I y (γ s) := by rw [hu_def, ParallelTransport.chartCurve_def]
  have huη_s : uη (s - b) = extChartAt I y (η (s - b)) := by rw [huη_def, ParallelTransport.chartCurve_def]
  calc γ s = (extChartAt I y).symm (extChartAt I y (γ s)) := hround_γ.symm
    _ = (extChartAt I y).symm (u s) := by rw [hu_s]
    _ = (extChartAt I y).symm (uη (s - b)) := by rw [hfst]
    _ = (extChartAt I y).symm (extChartAt I y (η (s - b))) := by rw [huη_s]
    _ = η (s - b) := hround_η

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem hasEndpointContinuation_of_complete
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ}
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b)) :
    hasGeodesicExtension (I := I) g γ b := by
  obtain ⟨y, hy_metric⟩ :=
    exists_curve_limit_of_bounded_speed (I := I) (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_smooth hSpeedBound
  exact endpointCont_of_lim (I := I) g y haLb hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hy_metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem endpointCont_compact
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ} {K : Set M}
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b))
    (hK : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hγK : ∀ᶠ t in nhdsWithin b (Set.Iio b), γ t ∈ K) :
    hasGeodesicExtension (I := I) g γ b := by
  obtain ⟨y, _hyK, hy_metric⟩ :=
    curve_lim_of_compact (I := I) (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_smooth hSpeedBound hK hγK
  exact endpointCont_of_lim (I := I) g y haLb hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hy_metric




end DifferentialGeometry.Geometry.Comparison.HopfRinow
end


namespace DifferentialGeometry.Geometry.Comparison.HopfRinow




open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

section GeodesicCompleteness

open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Operator

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Iio_extend
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {b : ℝ}
    (hγ : IsGeodesicOn (I := I) g γ (Set.Iio b))
    (hcont : hasGeodesicExtension (I := I) g γ b) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Iio b') ∧
      (∀ t < b, γ' t = γ t) := by
  obtain ⟨η, δ, hδ, hη, _hη_mdiff, hmatch⟩ := hcont
  obtain ⟨γ', hgeo', hagree⟩ :=
    isGeodesicOn_extends_past_finite_endpoint (I := I) g hδ hγ hη hmatch
  exact ⟨γ', b + δ, by linarith, hgeo', hagree⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
 [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem hasGeodesicEquationAt_congr_of_eventuallyEq
    {g : SmoothRiemannianMetric I M} {γ γ' : ℝ → M} {t : ℝ}
    (heq : γ =ᶠ[nhds t] γ') (h : HasGeodesicEquationAt (I := I) g γ' t) :
    HasGeodesicEquationAt (I := I) g γ t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at (I := I) (g := g)
    (heq.eq_of_nhds) heq h

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Ici_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Iio b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Iio b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      hasGeodesicExtension (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ici (0 : ℝ)) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Good : (ℝ × (ℝ → M)) → Prop := fun br =>
    b₀ ≤ br.1 ∧ IsGeodesicOn (I := I) g br.2 (Set.Iio br.1) ∧
      (∀ t < b₀, br.2 t = γ₀ t)
  let Rec := {br : ℝ × (ℝ → M) // Good br}
  let R : Rec → Rec → Prop := fun a a' =>
    a.1.1 ≤ a'.1.1 ∧ (∀ t < a.1.1, a'.1.2 t = a.1.2 t)
  have hGood_r₀ : Good (b₀, γ₀) := ⟨le_refl _, hγ₀, fun t _ => rfl⟩
  let r₀ : Rec := ⟨(b₀, γ₀), hGood_r₀⟩
  have hchain0 : IsChain R {r₀} := by
    intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab
  obtain ⟨Mc, hMc_max, hMc_sub⟩ := hchain0.exists_maxChain
  have hr₀_mem : r₀ ∈ Mc := hMc_sub (Set.mem_singleton _)
  have hMc_chain : IsChain R Mc := hMc_max.1
  have hconsist : ∀ a ∈ Mc, ∀ a' ∈ Mc, ∀ t, t < a.1.1 → t < a'.1.1 →
      a.1.2 t = a'.1.2 t := by
    intro a ha a' ha' t hta hta'
    rcases eq_or_ne a a' with rfl | hne
    · rfl
    · rcases hMc_chain ha ha' hne with hR | hR
      · exact (hR.2 t hta).symm
      · exact hR.2 t hta'
  let Γ : ℝ → M := fun t =>
    if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t) else γ₀ t
  have hΓ_val : ∀ a ∈ Mc, ∀ t, t < a.1.1 → Γ t = a.1.2 t := by
    intro a ha t hta
    have hex : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 := ⟨a, ha, hta⟩
    change (if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t)
      else γ₀ t) = a.1.2 t
    rw [dite_eq_left hex]
    obtain ⟨hb_mem, hb_lt⟩ := hex.choose_spec
    exact hconsist _ hb_mem a ha t hb_lt hta
  have hΓ_agree : ∀ t, t < b₀ → Γ t = γ₀ t := by
    intro t ht
    have := hΓ_val r₀ hr₀_mem t ht
    simpa [r₀] using this
  have hΓ_geo_at : ∀ a ∈ Mc, ∀ t, t < a.1.1 →
      HasGeodesicEquationAt (I := I) g Γ t := by
    intro a ha t hta
    have hIio_nhds : Set.Iio a.1.1 ∈ 𝓝 t := isOpen_Iio.mem_nhds hta
    have heq : Γ =ᶠ[𝓝 t] a.1.2 := by
      filter_upwards [hIio_nhds] with s hs
      exact hΓ_val a ha s hs
    exact hasGeodesicEquationAt_congr_of_eventuallyEq (g := g) heq (a.2.2.1 t hta)
  let S : Set ℝ := (fun a : Rec => a.1.1) '' Mc
  have hS_ne : S.Nonempty := ⟨b₀, ⟨r₀, hr₀_mem, rfl⟩⟩
  by_cases hbdd : BddAbove S
  · exfalso
    let s := sSup S
    have hb₀_le_s : b₀ ≤ s := le_csSup hbdd ⟨r₀, hr₀_mem, rfl⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hb₀ hb₀_le_s
    have hΓ_geo_Iios : IsGeodesicOn (I := I) g Γ (Set.Iio s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t (lt_of_lt_of_eq htb hab.symm)
    have hagree_s : ∀ t < b₀, t < s → Γ t = γ₀ t := fun t ht _ => hΓ_agree t ht
    have hcont_s : hasGeodesicExtension (I := I) g Γ s :=
      hcont Γ s hs_pos hΓ_geo_Iios hagree_s
    obtain ⟨Γ', s', hss', hΓ'_geo, hΓ'_agree⟩ :=
      isGeodesicOn_Iio_extend (I := I) g hΓ_geo_Iios hcont_s
    have hGood' : Good (s', Γ') := by
      refine ⟨le_trans hb₀_le_s hss'.le, hΓ'_geo, ?_⟩
      intro t ht
      have ht_s : t < s := lt_of_lt_of_le ht hb₀_le_s
      change Γ' t = γ₀ t
      rw [hΓ'_agree t ht_s]; exact hΓ_agree t ht
    let r' : Rec := ⟨(s', Γ'), hGood'⟩
    have hr'_notMem : r' ∉ Mc := by
      intro hmem
      have hmemS : s' ∈ S := ⟨r', hmem, rfl⟩
      exact absurd (le_csSup hbdd hmemS) (not_le.mpr hss')
    have hchain' : IsChain R (insert r' Mc) := by
      refine hMc_chain.insert ?_
      intro a ha _
      right
      have ha_mem_S : a.1.1 ∈ S := ⟨a, ha, rfl⟩
      have ha_le_s : a.1.1 ≤ s := le_csSup hbdd ha_mem_S
      refine ⟨?_, ?_⟩
      · change a.1.1 ≤ s'
        exact le_trans ha_le_s hss'.le
      · intro t hta
        have ht_s : t < s := lt_of_lt_of_le hta ha_le_s
        change Γ' t = a.1.2 t
        rw [hΓ'_agree t ht_s]; exact hΓ_val a ha t hta
    have heq_chain : Mc = insert r' Mc :=
      hMc_max.2 hchain' (Set.subset_insert _ _)
    exact hr'_notMem (heq_chain ▸ Set.mem_insert _ _)
  · refine ⟨Γ, ?_, hΓ_agree⟩
    intro t _
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨b, hbS, htb⟩ := hbdd t
    obtain ⟨a, ha, hab⟩ := hbS
    exact hΓ_geo_at a ha t (lt_of_lt_of_eq htb hab.symm)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem isGeodesicOn_contMDiffOn_one
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ}
    (hs : IsOpen s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s :=
  (Geodesic.Chart.isGeodesicOn_contMDiffOn_infty (I := I) g hs hγ hcont).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem isGeodesicOn_contMDiffAt_one
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
  (isGeodesicOn_contMDiffOn_one (I := I) g hs hγ hcont).contMDiffAt (hs.mem_nhds ht)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartCurve_contDiffAt_one_of_isGeodesicOn
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContDiffAt ℝ 1 (chartCurve (I := I) (γ t) γ) t := by
  have hcmd : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    isGeodesicOn_contMDiffAt_one (I := I) g hs ht hγ hcont
  have hchart : ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I (γ t)) (γ t) :=
    contMDiffAt_extChartAt (I := I) (x := γ t)
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 ((extChartAt I (γ t)) ∘ γ) t :=
    hchart.comp t hcmd
  have hfun : chartCurve (I := I) (γ t) γ = (extChartAt I (γ t)) ∘ γ := rfl
  rw [hfun]
  exact contMDiffAt_iff_contDiffAt.mp hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem isGeodesicOn_Ici_of_complete
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Iio b₀))
    (hreg : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Iio b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      ∃ c : ℝ, 0 ≤ c ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Iio b) ∧
        (∀ τ ∈ Set.Iio b,
          ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c) ∧
        (∀ s ∈ Set.Iio b,
          (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ici (0 : ℝ)) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  refine isGeodesicOn_Ici_of_endpointContinuation (I := I) g hb₀ hγ₀ ?_
  intro γ b hb hγ hagree
  obtain ⟨c, hc_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ := hreg γ b hb hγ hagree
  have hsub : Set.Ioo (b - 1) b ⊆ Set.Iio b := fun s hs => hs.2
  exact hasEndpointContinuation_of_complete (I := I) g (by linarith : b - 1 < b)
    hc_nonneg (hγ_smooth.mono hsub) (fun τ hτ => hSpeedBound τ (hsub hτ))
    (fun s hs => hSpeedSq s (hsub hs)) (hγ.mono hsub)

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Ioo_extend
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a₀ b : ℝ} (ha₀b : a₀ < b)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b))
    (hγ_cont : ContinuousOn γ (Set.Ioo a₀ b))
    (hcont : hasGeodesicExtension (I := I) g γ b) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Ioo a₀ b') ∧
      ContinuousOn γ' (Set.Ioo a₀ b') ∧
      (∀ t < b, γ' t = γ t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨η, δ, hδ, hη, hη_mdiff, hmatch⟩ := hcont
  set G : ℝ → M := fun t => if t < b then γ t else η (t - b) with hG_def
  have hη_cont : ContinuousOn η (Set.Ioo (-δ) δ) :=
    fun t ht => (hη_mdiff t ht).continuousAt.continuousWithinAt
  have hηb_cont : ContinuousOn (fun t => η (t - b)) (Set.Ioo (b - δ) (b + δ)) := by
    have hshift : ContinuousOn (fun t : ℝ => t - b) (Set.Ioo (b - δ) (b + δ)) :=
      (continuous_sub_right b).continuousOn
    have hmaps : Set.MapsTo (fun t : ℝ => t - b) (Set.Ioo (b - δ) (b + δ))
        (Set.Ioo (-δ) δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hη_cont.comp hshift hmaps
  have hG_cont : ContinuousOn G (Set.Ioo a₀ (b + δ)) := by
    intro t ht
    rcases lt_trichotomy t b with hlt | heq | hgt
    · have htγ : t ∈ Set.Ioo a₀ b := ⟨ht.1, hlt⟩
      have hGγ : G =ᶠ[𝓝[Set.Ioo a₀ (b + δ)] t] γ := by
        have hnhds : Set.Iio b ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
        filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
        simp only [hG_def, ite_eq_left (mem_Iio.mp hs)]
      have hγ_at : ContinuousWithinAt γ (Set.Ioo a₀ (b + δ)) t := by
        refine (hγ_cont t htγ).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htγ)
      refine hγ_at.congr_of_eventuallyEq hGγ ?_
      simp only [hG_def, ite_eq_left hlt]
    · subst heq
      have hG_eq_ηb : G =ᶠ[𝓝[Set.Ioo a₀ (t + δ)] t] (fun s => η (s - t)) := by
        rw [eventuallyEq_nhdsWithin_iff]
        have hleft : ∀ᶠ s in 𝓝[<] t, G s = η (s - t) := by
          have hmatch' : γ =ᶠ[𝓝[<] t] (fun s => η (s - t)) := hmatch
          have hGγ : G =ᶠ[𝓝[<] t] γ := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [hG_def, ite_eq_left (mem_Iio.mp hs)]
          exact hGγ.trans hmatch'
        have hright : ∀ᶠ s in 𝓝[≥] t, G s = η (s - t) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp only [hG_def, ite_eq_right (not_lt.mpr (mem_Ici.mp hs))]
        have hfull : G =ᶠ[𝓝 t] (fun s => η (s - t)) := by
          rw [← nhdsLT_sup_nhdsGE t, Filter.EventuallyEq, eventually_sup]
          exact ⟨hleft, hright⟩
        filter_upwards [hfull] with s hs _ using hs
      have hηb_at : ContinuousWithinAt (fun s => η (s - t)) (Set.Ioo a₀ (t + δ)) t := by
        have htmem : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
        refine (hηb_cont t htmem).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htmem)
      refine hηb_at.congr_of_eventuallyEq hG_eq_ηb ?_
      simp only [hG_def, ite_eq_right (lt_irrefl t), sub_self]
    · have htηb : t ∈ Set.Ioo (b - δ) (b + δ) := ⟨by linarith, ht.2⟩
      have hGηb : G =ᶠ[𝓝[Set.Ioo a₀ (b + δ)] t] (fun s => η (s - b)) := by
        have hnhds : Set.Ioi b ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
        filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
        simp only [hG_def, ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hGηb ?_
      · refine (hηb_cont t htηb).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htηb)
      · simp only [hG_def, ite_eq_right (not_lt.mpr (le_of_lt hgt))]
  refine ⟨G, b + δ, by linarith,
    Geodesic.Flow.isGeodesicOn_glue_at_limit_Ioo (I := I) g hδ ha₀b hγ hη hmatch,
    hG_cont, ?_⟩
  intro t ht
  simp only [hG_def, ite_eq_left ht]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem geo_Ioo_extend_compact
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b c : ℝ} {K : Set M}
    (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo a b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo a b))
    (hK : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hγK : ∀ᶠ t in nhdsWithin b (Set.Iio b), γ t ∈ K) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Ioo a b') ∧
      ContinuousOn γ' (Set.Ioo a b') ∧
      (∀ t < b, γ' t = γ t) := by
  refine isGeodesicOn_Ioo_extend (I := I) g hab hγ hγ_smooth.continuousOn ?_
  exact endpointCont_compact (I := I) g hab hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hK hγK

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
theorem isGeodesicOn_Ioi_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      hasGeodesicExtension (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ioi a₀) ∧
      ContinuousOn γ (Set.Ioi a₀) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ha₀b₀ : a₀ < b₀ := lt_trans ha₀ hb₀
  let Good : (ℝ × (ℝ → M)) → Prop := fun br =>
    b₀ ≤ br.1 ∧ IsGeodesicOn (I := I) g br.2 (Set.Ioo a₀ br.1) ∧
      ContinuousOn br.2 (Set.Ioo a₀ br.1) ∧
      (∀ t < b₀, br.2 t = γ₀ t)
  let Rec := {br : ℝ × (ℝ → M) // Good br}
  let R : Rec → Rec → Prop := fun a a' =>
    a.1.1 ≤ a'.1.1 ∧ (∀ t < a.1.1, a'.1.2 t = a.1.2 t)
  have hGood_r₀ : Good (b₀, γ₀) := ⟨le_refl _, hγ₀, hγ₀_cont, fun t _ => rfl⟩
  let r₀ : Rec := ⟨(b₀, γ₀), hGood_r₀⟩
  have hchain0 : IsChain R {r₀} := by
    intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab
  obtain ⟨Mc, hMc_max, hMc_sub⟩ := hchain0.exists_maxChain
  have hr₀_mem : r₀ ∈ Mc := hMc_sub (Set.mem_singleton _)
  have hMc_chain : IsChain R Mc := hMc_max.1
  have hconsist : ∀ a ∈ Mc, ∀ a' ∈ Mc, ∀ t, t < a.1.1 → t < a'.1.1 →
      a.1.2 t = a'.1.2 t := by
    intro a ha a' ha' t hta hta'
    rcases eq_or_ne a a' with rfl | hne
    · rfl
    · rcases hMc_chain ha ha' hne with hR | hR
      · exact (hR.2 t hta).symm
      · exact hR.2 t hta'
  let Γ : ℝ → M := fun t =>
    if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t) else γ₀ t
  have hΓ_val : ∀ a ∈ Mc, ∀ t, t < a.1.1 → Γ t = a.1.2 t := by
    intro a ha t hta
    have hex : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 := ⟨a, ha, hta⟩
    change (if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t)
      else γ₀ t) = a.1.2 t
    rw [dite_eq_left hex]
    obtain ⟨hb_mem, hb_lt⟩ := hex.choose_spec
    exact hconsist _ hb_mem a ha t hb_lt hta
  have hΓ_agree : ∀ t, t < b₀ → Γ t = γ₀ t := by
    intro t ht
    have := hΓ_val r₀ hr₀_mem t ht
    simpa [r₀] using this
  have hΓ_geo_at : ∀ a ∈ Mc, ∀ t, a₀ < t → t < a.1.1 →
      HasGeodesicEquationAt (I := I) g Γ t := by
    intro a ha t hta_lo hta
    have hIoo_nhds : Set.Ioo a₀ a.1.1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta_lo, hta⟩
    have heq : Γ =ᶠ[𝓝 t] a.1.2 := by
      filter_upwards [hIoo_nhds] with s hs
      exact hΓ_val a ha s hs.2
    exact hasGeodesicEquationAt_congr_of_eventuallyEq (g := g) heq
      (a.2.2.1 t ⟨hta_lo, hta⟩)
  have hΓ_cont_at : ∀ a ∈ Mc, ∀ t, a₀ < t → t < a.1.1 →
      ContinuousWithinAt Γ (Set.Ioi a₀) t := by
    intro a ha t hta_lo hta
    have htmem : t ∈ Set.Ioo a₀ a.1.1 := ⟨hta_lo, hta⟩
    have heq : Γ =ᶠ[𝓝[Set.Ioi a₀] t] a.1.2 := by
      have hnhds : Set.Iio a.1.1 ∈ 𝓝 t := isOpen_Iio.mem_nhds hta
      filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
      exact hΓ_val a ha s (mem_Iio.mp hs)
    have hmem_at : ContinuousWithinAt a.1.2 (Set.Ioi a₀) t := by
      refine ((a.2.2.2.1 t htmem)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htmem)
    exact hmem_at.congr_of_eventuallyEq heq (hΓ_val a ha t hta)
  let S : Set ℝ := (fun a : Rec => a.1.1) '' Mc
  have hS_ne : S.Nonempty := ⟨b₀, ⟨r₀, hr₀_mem, rfl⟩⟩
  by_cases hbdd : BddAbove S
  · exfalso
    let s := sSup S
    have hb₀_le_s : b₀ ≤ s := le_csSup hbdd ⟨r₀, hr₀_mem, rfl⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hb₀ hb₀_le_s
    have ha₀_lt_s : a₀ < s := lt_of_lt_of_le ha₀b₀ hb₀_le_s
    have hΓ_geo_Ioos : IsGeodesicOn (I := I) g Γ (Set.Ioo a₀ s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t ht.1 (lt_of_lt_of_eq htb hab.symm)
    have hΓ_cont_Ioos : ContinuousOn Γ (Set.Ioo a₀ s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      obtain ⟨a, ha, hab⟩ := hbS
      have hcw := hΓ_cont_at a ha t ht.1 (lt_of_lt_of_eq htb hab.symm)
      exact hcw.mono (fun u hu => hu.1)
    have hagree_s : ∀ t < b₀, t < s → Γ t = γ₀ t := fun t ht _ => hΓ_agree t ht
    have hcont_s : hasGeodesicExtension (I := I) g Γ s :=
      hcont Γ s hs_pos hΓ_geo_Ioos hΓ_cont_Ioos hagree_s
    obtain ⟨Γ', s', hss', hΓ'_geo, hΓ'_cont, hΓ'_agree⟩ :=
      isGeodesicOn_Ioo_extend (I := I) g ha₀_lt_s hΓ_geo_Ioos hΓ_cont_Ioos hcont_s
    have hGood' : Good (s', Γ') := by
      refine ⟨le_trans hb₀_le_s hss'.le, hΓ'_geo, hΓ'_cont, ?_⟩
      intro t ht
      have ht_s : t < s := lt_of_lt_of_le ht hb₀_le_s
      change Γ' t = γ₀ t
      rw [hΓ'_agree t ht_s]; exact hΓ_agree t ht
    let r' : Rec := ⟨(s', Γ'), hGood'⟩
    have hr'_notMem : r' ∉ Mc := by
      intro hmem
      have hmemS : s' ∈ S := ⟨r', hmem, rfl⟩
      exact absurd (le_csSup hbdd hmemS) (not_le.mpr hss')
    have hchain' : IsChain R (insert r' Mc) := by
      refine hMc_chain.insert ?_
      intro a ha _
      right
      have ha_mem_S : a.1.1 ∈ S := ⟨a, ha, rfl⟩
      have ha_le_s : a.1.1 ≤ s := le_csSup hbdd ha_mem_S
      refine ⟨?_, ?_⟩
      · change a.1.1 ≤ s'
        exact le_trans ha_le_s hss'.le
      · intro t hta
        have ht_s : t < s := lt_of_lt_of_le hta ha_le_s
        change Γ' t = a.1.2 t
        rw [hΓ'_agree t ht_s]; exact hΓ_val a ha t hta
    have heq_chain : Mc = insert r' Mc :=
      hMc_max.2 hchain' (Set.subset_insert _ _)
    exact hr'_notMem (heq_chain ▸ Set.mem_insert _ _)
  · refine ⟨Γ, ?_, ?_, hΓ_agree⟩
    · intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨b, hbS, htb⟩ := hbdd t
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t ht (lt_of_lt_of_eq htb hab.symm)
    · intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨b, hbS, htb⟩ := hbdd t
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_cont_at a ha t ht (lt_of_lt_of_eq htb hab.symm)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
theorem isGeodesicOn_Ioo_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ B : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b → b < B →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      hasGeodesicExtension (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ B) ∧
      ContinuousOn γ (Set.Ioo a₀ B) ∧
      (∀ t, t < b₀ → t < B → γ t = γ₀ t) := by
  classical
  by_contra htarget
  have hcont' : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      hasGeodesicExtension (I := I) g γ b := by
    intro γ b hb hγ hγ_cont hagree
    by_cases hbB : b < B
    · exact hcont γ b hb hbB hγ hγ_cont hagree
    · have hBb : B ≤ b := le_of_not_gt hbB
      exact (htarget ⟨γ, hγ.mono (fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hBb⟩),
        hγ_cont.mono (fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hBb⟩),
        fun t htb₀ htB => hagree t htb₀ (lt_of_lt_of_le htB hBb)⟩).elim
  obtain ⟨γ, hγ, hγ_cont, hagree⟩ :=
    isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀ hb₀ hγ₀ hγ₀_cont hcont'
  exact htarget ⟨γ, hγ.mono (fun _ ht => ht.1), hγ_cont.mono (fun _ ht => ht.1),
    fun t htb₀ _ => hagree t htb₀⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem isGeodesicOn_Ici_of_complete_Ioo
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hreg : ∀ (γ : ℝ → M) (b : ℝ), 0 < b → IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t, a₀ < t → t < b₀ → t < b → γ t = γ₀ t) →
      ∃ c : ℝ, 0 ≤ c ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a₀ b) ∧
        (∀ τ ∈ Set.Ioo a₀ b, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤ ENNReal.ofReal c) ∧
        (∀ s ∈ Set.Ioo a₀ b, (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)) :
    ∃ γ : ℝ → M, IsGeodesicOn (I := I) g γ (Set.Ioi a₀) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  have hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      hasGeodesicExtension (I := I) g γ b := by
    intro γ b hb hγ hγ_cont hagree
    obtain ⟨c, hc_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ :=
      hreg γ b hb hγ hγ_cont (fun t _ ht_b₀ ht_b => hagree t ht_b₀ ht_b)
    exact hasEndpointContinuation_of_complete (I := I) g (lt_trans ha₀ hb)
      hc_nonneg hγ_smooth hSpeedBound hSpeedSq hγ
  obtain ⟨γ, hgeo, _hcontΓ, hagreeΓ⟩ :=
    isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀ hb₀ hγ₀ hγ₀_cont hcont
  exact ⟨γ, hgeo, hagreeΓ⟩

end GeodesicCompleteness




end DifferentialGeometry.Geometry.Comparison.HopfRinow
