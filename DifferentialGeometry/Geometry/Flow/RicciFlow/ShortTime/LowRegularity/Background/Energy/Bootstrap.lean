module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.Remainder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Energy.AllOrderMassBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Regularity.DirectJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Solution.AllOrderMassBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertRealizationBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic (lowerState zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (deTurckSmoothRemainder gFibreOpBound_ccTensor02Symm
    maxreg_solution_jointly_smooth_representative_of_tame_nemytskii
    smoothCcToTensorHs tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ccTensor02Symm) in
noncomputable def deTurckRemainderSectionBackground (g g_bg : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g S) δ) :
    SmoothCcTensor g 0 2 :=
  deTurckSmoothRemainder (I := I) g g_bg
    (ccTensor02Symm (I := I) (M := M) g S) hδ_lt
    (gFibreOpBound_ccTensor02Symm (I := I) (M := M) g S hδ)

structure BackgroundSmoothRicciDeTurckSolution (g g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters) (T : ℝ) where
  carrier : MaximalRegularitySolutionSpace (I := I) (M := M)
    (g := g) (r := 0) (s := 2) (2 : ℝ) T
  modePath : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ
  radius : ℝ
  trace_zero : timeH1.trace0 _ T carrier = 0
  mode_smooth : ∀ i, ContDiff ℝ ∞ (modePath i)
  mode_mass : ∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
    ∃ B : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable B ∧
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
            (iteratedDeriv j (modePath i) t) ^ 2 ≤ B i
  mode_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i,
    Analysis.Spectral.Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        (Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (show (0 : ℝ) ≤ (2 : ℝ) by norm_num) (timeH1.toFun carrier t)) i =
      perModeConvolution (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) (modePath i) t
  state_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖timeH1.toFun carrier t‖ ≤
    LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize
  radius_pos : 0 < radius
  realize_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ S : SmoothCcTensor g 0 2,
    SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) S =
        Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (show (0 : ℝ) ≤ (2 : ℝ) by norm_num) (timeH1.toFun carrier t) →
      ‖smoothCcToTensorHs (I := I) (M := M) g ((2 : ℝ) + 2) S‖ ≤ radius
  force_coeff : ∀ (F : ℝ → SmoothCcTensor g 0 2) {δ : ℝ}
      (hδ_lt : δ < 1)
      (hδ : ∀ t : ℝ, DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g (F t)) δ)
      (_h_pin : ∀ t ∈ Set.Icc (0 : ℝ) T,
        SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (F t) =
          Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (show (0 : ℝ) ≤ (2 : ℝ) by norm_num) (timeH1.toFun carrier t))
      (_hball : ∀ t ∈ Set.Ico (0 : ℝ) T,
        ‖smoothCcToTensorHs (I := I) (M := M) g ((2 : ℝ) + 2) (F t)‖ ≤ radius),
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i,
      modePath i t = Analysis.Spectral.Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2)
          (deTurckRemainderSectionBackground (I := I) (M := M) g g_bg (F t) hδ_lt (hδ t))) i

attribute [-simp] BackgroundSmoothRicciDeTurckSolution.mk.sizeOf_spec

theorem exists_background_smooth_ricciDeTurck_solution_of_all_order_mode_bounds
    (g g_bg : SmoothRiemannianMetric I M) (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    (hK : LowRegularity.Uniform.Bounds.HasLowRegularityBoundsAt (I := I) (M := M) g g_bg K)
    {T : ℝ} (hT : 0 < T)
    (uLo : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
    (hsol : LowRegularity.Uniform.Bounds.IsBackgroundLowRegularitySolution (I := I) (M := M)
      g g_bg K hK hT uLo gforce)
    (hmass : ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) gforce i) u) t) ^ 2) ∧
        ∑' i, Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) gforce i) u) t) ^ 2 ≤ Cσ) :
    Nonempty (BackgroundSmoothRicciDeTurckSolution (I := I) (M := M) g g_bg K T) := by
  let R := LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize
  have hR : 0 < R :=
    LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos
  let hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) K.threshold :=
    LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g K.realize_pos.le hK.metric_realization
  have hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g g_bg hR K.threshold_lt hreal
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (((1 : ℕ) : ℝ) + 2))
            gforce) t) := by
    simpa only [R, hreal, LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState] using hsol.force_eq
  obtain ⟨carrier, _fHi, modePath, radius, htrace, _hmap, _hpin,
      hsmooth, hjet, hmode, hradius, hrealize, hforceCoeff, hstate⟩ :=
    Regularity.direct_jet_of_mass (I := I) (M := M) g g_bg hR K.threshold_lt hreal
      hK.smoothCore_continuous hT gforce (by simpa only [R] using hsol.field_mem)
      hforce hmass
  refine ⟨{
    carrier := carrier
    modePath := modePath
    radius := radius
    trace_zero := htrace
    mode_smooth := hsmooth
    mode_mass := hjet
    mode_eq := hmode
    state_bound := ?_
    radius_pos := hradius
    realize_bound := hrealize
    force_coeff := ?_ }⟩
  · intro t ht
    simpa only [R] using hstate t ht
  · intro F δ hδ_lt hδ hpin _hball
    simpa only [deTurckRemainderSectionBackground] using hforceCoeff F hδ_lt hδ hpin

theorem exists_jointly_smooth_ricciDeTurck_metric_solution_of_spectral_solution (g g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    (hK : LowRegularity.Uniform.Bounds.HasLowRegularityBoundsAt (I := I) (M := M) g g_bg K) {T : ℝ}
    (hT : 0 < T)
    (P : BackgroundSmoothRicciDeTurckSolution (I := I) (M := M) g g_bg K T) :
    ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I)
        (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg) g T g_DT ∧
      Analysis.Parabolic.DeTurckRicci.Regularity.JointChartGramSmooth (I := I) T g_DT := by
  have hrepr : ∀ (S : SmoothCcTensor g 0 2) {δ : ℝ} (hδ_lt : δ < 1)
      (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g S) δ)
      (x : M) (v w : TangentSpace I x),
    ccTensorBilinSymm (I := I) g
        (deTurckRemainderSectionBackground (I := I) (M := M) g g_bg S hδ_lt hδ +
          _root_.DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth
            (I := I) g 0 2 S) x v w =
      Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
        (tensorSectionRealizeMetric (I := I) g S hδ_lt hδ) x v w := by
    intro S δ hδ_lt hδ x v w
    simpa only [deTurckRemainderSectionBackground] using
      Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.deTurck_rem_repr (I := I) (M := M) g g_bg S hδ_lt hδ x v w
  have hthreshold : K.threshold ≤ 1 :=
    hK.threshold_le_third.trans (by norm_num)
  obtain ⟨C, hC_pos, hCraw, hcap⟩ :=
    Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.exists_gFibreOpBound_const_of_ball_realization (I := I) (M := M) g K.realize_pos hthreshold hK.metric_realization
  have horder : (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
  rw [horder] at hCraw
  have hC : ∀ S : SmoothCcTensor g 0 2,
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g S)
        (C * ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) S‖) := by
    exact hCraw
  have hstate : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖timeH1.toFun P.carrier t‖ ≤ 1 / (2 * C) := by
    intro t ht
    exact (P.state_bound t ht).trans
      ((LowRegularity.Uniform.Bounds.lowRegularityStateRadius_le_quarter_realization_radius (Ctop := K.top) (B1 := K.slope)
        (ρ := K.outer) (P := K.realize)).trans hcap)
  obtain ⟨F, δ, hδ_lt, hδ, hF0, _hpin, hflow, hJ⟩ :=
    maxreg_solution_jointly_smooth_representative_of_tame_nemytskii
      (I := I) (M := M) g 2
      (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg)
      (deTurckRemainderSectionBackground (I := I) (M := M) g g_bg) hrepr hT
      P.carrier P.trace_zero P.modePath P.mode_smooth P.mode_mass P.mode_eq
      C hC_pos hC hstate P.realize_bound P.force_coeff
  refine ⟨fun t : ℝ => tensorSectionRealizeMetric (I := I) g
      (F t) hδ_lt (hδ t), ⟨hT, ?_, ?_⟩, hJ⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [tensorSectionRealizeMetric_inner, hF0,
      Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_zero_apply, add_zero]
  · intro t ht x v w
    have heq : (fun s : ℝ =>
        (tensorSectionRealizeMetric (I := I) g (F s) hδ_lt (hδ s)).inner x v w) =
        fun s : ℝ => g.inner x v w +
          ccTensorBilinSymm (I := I) g (F s) x v w := by
      funext s
      rw [tensorSectionRealizeMetric_inner]
    rw [heq]
    exact (hflow t ht x v w).const_add (g.inner x v w)

theorem exists_cross_scale_field_of_background_lowRegularity_solution
    (g g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    (hK : LowRegularity.Uniform.Bounds.HasLowRegularityBoundsAt (I := I) (M := M) g g_bg K)
    {T : ℝ} (hT : 0 < T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
    (hsol : LowRegularity.Uniform.Bounds.IsBackgroundLowRegularitySolution (I := I) (M := M) g g_bg K hK hT u gforce) :
    ∃ v : CrossScaleField (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) T,
      v.lowRegularity = u ∧
        v.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          ((1 : ℕ) : ℝ) hT 0 gforce ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 by linarith)
              (v.repr t) = u.toFun t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v.repr t‖ ≤
          LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize := by
  let v := Analysis.Parabolic.duhamelCross (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)
    hT 0 gforce
  have hvlo : v.lowRegularity = u := by
    change maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
      hT 0 gforce = u
    exact hsol.map_eq.symm
  have hfield : ∀ᵐ t ∂(timeMeasure T),
      ‖Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ)
            hT 0 gforce t)‖ ≤
        LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize := by
    filter_upwards [hsol.field_mem] with t ht
    change maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ)
        hT 0 gforce t ∈ lowerState (I := I) (M := M) g 1
          (LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize)
    exact ht
  refine ⟨v, hvlo, rfl, ?_, ?_⟩
  · intro t ht
    rw [Analysis.Parabolic.crossRepr_toFun (I := I) (M := M) v hT ht, hvlo]
  · exact Analysis.Parabolic.crossRepr_ball (I := I) (M := M) v hT
      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos
        K.realize_pos).le hfield

theorem exists_background_smooth_ricciDeTurck_solution_of_adapted_solution
    (g g_bg : SmoothRiemannianMetric I M) (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    {T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (uLo : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : Background.Solution.IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g g_bg K hT
      uLo gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    Nonempty (BackgroundSmoothRicciDeTurckSolution (I := I) (M := M) g g_bg K T) := by
  have hsolve := And.left hlo
  exact exists_background_smooth_ricciDeTurck_solution_of_all_order_mode_bounds (I := I) (M := M) g g_bg K hsolve.bounds
    hT uLo gforce hsolve.solve
      (per_mode_limit_weighted_energy_bound_all_orders_background (I := I) (M := M)
        g g_bg K hT hT1 uLo gforce hlo)

theorem exists_uniform_jointly_smooth_ricciDeTurck_metric_solution (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ T : ℝ, 0 < T ∧
      ∀ (g : SmoothRiemannianMetric I M),
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
          IsQuasilinearMetricParabolicSolution (I := I)
            (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) gBase) g T g_DT ∧
      Analysis.Parabolic.DeTurckRicci.Regularity.JointChartGramSmooth (I := I) T g_DT := by
  obtain ⟨K, _hKuniform, T, hT, hT1, hsolve⟩ :=
    LowRegularity.Uniform.Solution.exists_uniform_background_lowRegularity_solution_with_all_order_weighted_energy_bounds (I := I) (M := M) hDim gBase hΛ
  refine ⟨T, hT, ?_⟩
  intro g hEq hjet
  obtain ⟨u, gforce, hsolveAt, hmass⟩ := hsolve g hEq hjet
  obtain ⟨P⟩ := exists_background_smooth_ricciDeTurck_solution_of_all_order_mode_bounds (I := I) (M := M) g gBase K
    hsolveAt.bounds hT u gforce hsolveAt.solve hmass
  exact exists_jointly_smooth_ricciDeTurck_metric_solution_of_spectral_solution (I := I) (M := M) g gBase K
    hsolveAt.bounds hT P

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy

end
