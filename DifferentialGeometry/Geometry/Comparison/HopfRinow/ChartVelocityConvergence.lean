module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
public import DifferentialGeometry.Analysis.Calculus.BoundedDerivative
public import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace HopfRinow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem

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
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact DifferentialGeometry.Analysis.tendsto_of_norm_deriv_le hderiv hbound


omit [NeZero (Module.finrank ℝ E)] in
theorem velocity_converges_of_bounded_accel_Ioo
    {P P' : ℝ → E} {a b C : ℝ} (hab : a < b)
    (hderiv : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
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
  have hΓ : ContinuousOn (fun y : E => chartChristoffel (I := I) g α i j k y)
      (interior (extChartAt I α).target) :=
    (chartChristoffel_contDiffOn_interior (I := I) g α i j k).continuousOn
  have hΓp : ContinuousOn
      (fun p : E × E => chartChristoffel (I := I) g α i j k p.2)
      (Set.univ ×ˢ interior (extChartAt I α).target) :=
    hΓ.comp continuousOn_snd (fun p hp => hp.2)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) i v) :=
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous
    exact this.comp continuous_fst
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) j v) :=
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous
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
    chartGramOnE (I := I) g y i j z *
      chartCoord (E := E) i V * chartCoord (E := E) j V

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_eq_inner
    (g : SmoothRiemannianMetric I M) (y : M) {z : E}
    (_hz : z ∈ (extChartAt I y).target) (V : E) :
    chartGramQuad (I := I) g y z V =
      g.inner ((extChartAt I y).symm z)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V) := by
  classical
  set x : M := (extChartAt I y).symm z with hx_def
  rw [chartGramQuad,
    inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g y (x := x) V V]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [chartGramOnE_def, hx_def]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_pos
    (g : SmoothRiemannianMetric I M) (y : M) {z : E}
    (hz : z ∈ (extChartAt I y).target) {V : E} (hV : V ≠ 0) :
    0 < chartGramQuad (I := I) g y z V := by
  classical
  rw [chartGramQuad_eq_inner (I := I) g y hz V]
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
  have hG : ContinuousOn (fun p : E × E => chartGramOnE (I := I) g y i j p.1)
      ((extChartAt I y).target ×ˢ (Set.univ : Set E)) :=
    ((chartGramOnE_contDiffOn (I := I) g y i j).continuousOn).comp continuousOn_fst
      (fun p hp => hp.1)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.2) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous.comp continuous_snd
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.2) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous.comp continuous_snd
  exact (hG.mul hci.continuousOn).mul hcj.continuousOn

omit [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma exists_chartGramQuad_lower_bound
    (g : SmoothRiemannianMetric I M) (y : M) {S : Set E}
    (hS_compact : IsCompact S) (hS_sub : S ⊆ (extChartAt I y).target)
    (hS_ne : S.Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, ∀ V : E, m * ‖V‖ ^ 2 ≤ chartGramQuad (I := I) g y z V := by
  classical
  have _ : 0 < Module.finrank ℝ E := NeZero.pos _
  have _ : S.Nonempty := hS_ne
  let A : E → E →L[ℝ] E →L[ℝ] ℝ := fun z =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g y i j z •
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.smulRight
          (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap)
  have hAeval : ∀ z : E, ∀ V : E,
      A z V V = chartGramQuad (I := I) g y z V := by
    intro z V
    simp [A, chartGramQuad, chartCoord, Module.Basis.coord_apply, mul_assoc]
  have hAcont : ContinuousOn A S := by
    dsimp [A]
    refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
    exact ((chartGramOnE_contDiffOn (I := I) g y i j).continuousOn.mono hS_sub).smul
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
      (hS_sub.trans interior_subset) hS_ne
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
  have hu_target : chartCurve (I := I) y γ s ∈ (extChartAt I y).target :=
    interior_subset (hS_sub hu_memS)
  have hinv : (extChartAt I y).symm (chartCurve (I := I) y γ s) = γ s := by
    rw [chartCurve_def]
    exact (extChartAt I y).left_inv (by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγ_source)
  have hspeed_eq :
      chartGramQuad (I := I) g y (chartCurve (I := I) y γ s) V =
        (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) := by
    rw [chartGramQuad_eq_inner (I := I) g y hu_target V, hinv]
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

end HopfRinow
end Riemannian
end Geometry
end DifferentialGeometry
