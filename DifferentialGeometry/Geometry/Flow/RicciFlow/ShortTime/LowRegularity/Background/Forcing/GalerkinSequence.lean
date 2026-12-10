module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.TameSolutionProjection
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.Solution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Solution.Pointwise
public import DifferentialGeometry.Analysis.FunctionalAnalysis.FixedPoint.ProjectedFixedPoint
import all Mathlib.MeasureTheory.Function.L2Space

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Forcing

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_galerkin_projected_forcing_sequence_background (g₀ g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters) {Rcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (solution : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : Background.Solution.IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT solution fLo Rcap) :
    ∃ (fseq : ℕ → timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg
                K.threshold_lt K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos hlo.metric_realization)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
                    K.outer_pos K.realize_pos).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize / 4 := by
  classical
  set R : ℝ := LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize with hRdef
  have hRpos : 0 < R := LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos
    K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos
  have hQnn : 0 ≤ LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize :=
    (LowRegularity.Uniform.Bounds.lowRegularityOuterRadius_pos K.top_nonneg K.outer_pos K.realize_pos).le
  set Nfun := LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg
    K.threshold_lt K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos hlo.metric_realization
    with hNfundef
  set A : ℝ≥0 := Real.toNNReal (K.top * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize / R) with hAdef
  set B : ℝ≥0 := Real.toNNReal K.base with hBdef
  set C : ℝ≥0 := Real.toNNReal K.slope with hCdef
  have hAarg : 0 ≤ K.top * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize / R :=
    div_nonneg (mul_nonneg K.top_nonneg hQnn) hRpos.le
  have hAcoe : (A : ℝ) = K.top * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize / R :=
    Real.coe_toNNReal _ hAarg
  have hBcoe : (B : ℝ) = K.base := Real.coe_toNNReal _ K.base_nonneg
  have hCcoe : (C : ℝ) = K.slope := Real.coe_toNNReal _ K.slope_nonneg
  have hAR : (A : ℝ) * R = K.top * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize := by
    rw [hAcoe]
    exact div_mul_cancel₀ _ hRpos.ne'
  have hsmallA : (A : ℝ) * R ≤ 1 / 16 := by
    rw [hAR]; exact LowRegularity.Uniform.Bounds.lowRegularityOuterRadius_small K.top_nonneg
  have hsmallC : (C : ℝ) * R ≤ 1 / 16 := by
    rw [hCcoe, hRdef]; exact LowRegularity.Uniform.Bounds.lowRegularityStateRadius_small K.slope_nonneg
  have hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ 1 R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) -
              (u' : _)‖ +
          (B : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u : _) - (u' : _))‖ := by
    intro u u'
    rw [hAR, hBcoe, hCcoe]
    exact hlo.remainder_lipschitz u u'
  have hDnn : 0 ≤ K.zeroBd := le_trans (norm_nonneg _) hlo.remainder_zero_bound
  have hTB : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2) := by
    rw [hBcoe]
    exact le_trans hlo.time_le_horizon (le_trans (min_le_right _ _) (min_le_left _ _))
  have hex : ∀ N : ℕ,
      ∃ gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N gforce =
            gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce t ∈ lowerState (I := I) (M := M) g₀ 1 R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N Nfun
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  gforce) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  gforce) + gforce ∧
          ‖gforce‖ ≤ R / 4 := by
    intro N
    obtain ⟨T₀, hT₀eq, _hT₀pos, hsol⟩ :=
      exists_tame_projected_partial_solution
        (I := I) (M := M) g₀ 1 hRpos N Nfun hlo.remainder_continuous A B C K.zeroBd
        hDnn hlo.remainder_zero_bound hsmallA hsmallC hsingle
    have hTT₀ : T ≤ T₀ := by
      rw [hT₀eq, hBcoe]
      exact hlo.time_le_horizon
    obtain ⟨u, gforce, hu, hstate, hgE, htr, hpde, hgball⟩ :=
      hsol hT hTT₀
    subst hu
    refine ⟨gforce, ?_, hstate, hgE, htr, hpde, hgball⟩
    · exact projForce_fixed (I := I) (M := M) g₀ 1 N gforce
        (fun t => aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce) t)
        hgE
  choose fseq hpack using hex
  let field : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T →
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) T :=
    fun f => maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) f
  let F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T →
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T :=
    fun f => if hf : ∀ᵐ t ∂(timeMeasure T),
        field f t ∈ lowerState (I := I) (M := M) g₀ 1 R
      then nemytskiiTame (I := I) (M := M) g₀ 1 hRpos.le
        hlo.remainder_continuous hsingle (field f) hf
      else 0
  have hstateLo : ∀ᵐ t ∂(timeMeasure T),
      field fLo t ∈ lowerState (I := I) (M := M) g₀ 1 R :=
    field_mem_lower (I := I) (M := M) g₀ 1 (T := T) (ρ := R / 4)
      hT hT1 (by linarith) fLo hlo.forcing_norm_le_quarter_radius
  have hFvalLo : F fLo = nemytskiiTame (I := I) (M := M) g₀ 1 hRpos.le
      hlo.remainder_continuous hsingle (field fLo) hstateLo := by
    dsimp only [F]
    rw [dite_eq_left hstateLo]
  have hFfixLo : F fLo = fLo := by
    rw [hFvalLo]
    refine MeasureTheory.Lp.ext ?_
    exact (nemytskiiTame_coeFn (I := I) (M := M) g₀ 1 hRpos.le
      hlo.remainder_continuous hsingle (field fLo) hstateLo).trans
      hlo.forcing_ae_eq_remainder.symm
  have hstateN : ∀ N : ℕ, ∀ᵐ t ∂(timeMeasure T),
      field (fseq N) t ∈ lowerState (I := I) (M := M) g₀ 1 R := fun N =>
    field_mem_lower (I := I) (M := M) g₀ 1 (T := T) (ρ := R / 4)
      hT hT1 (by linarith) (fseq N) (hpack N).2.2.2.2.2
  have hFvalN : ∀ N : ℕ, F (fseq N) = nemytskiiTame (I := I) (M := M) g₀ 1
      hRpos.le hlo.remainder_continuous hsingle (field (fseq N)) (hstateN N) := by
    intro N
    dsimp only [F]
    rw [dite_eq_left (hstateN N)]
  have hfixN : ∀ N : ℕ,
      timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (F (fseq N)) = fseq N := by
    intro N
    rw [hFvalN N]
    rw [← projN_nemytskiiTame (I := I) (M := M) g₀ 1 hRpos.le N
      hlo.remainder_continuous hsingle (field (fseq N)) (hstateN N)]
    refine MeasureTheory.Lp.ext ?_
    have hcoe := nemytskiiTame_coeFn (I := I) (M := M) g₀ 1 hRpos.le
      (projN_cont (I := I) (M := M) g₀ 1 N hlo.remainder_continuous)
      (projN_tame (I := I) (M := M) g₀ 1 N hsingle)
      (field (fseq N)) (hstateN N)
    exact hcoe.trans ((hpack N).2.2.1).symm
  have hΛhalf : (A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
      2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤ 1 / 2 := by
    have h1T : (1 : ℝ) + T ≤ 2 := by linarith
    have hsqrt1T : Real.sqrt (1 + T) ≤ 2 := by
      have hsq : Real.sqrt (1 + T) ≤ 1 + T := by
        calc
          Real.sqrt (1 + T) ≤ Real.sqrt ((1 + T) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + T)])
          _ = 1 + T := Real.sqrt_sq (by linarith)
      linarith
    have harm1 : (A : ℝ) * R * (1 + T) ≤ 1 / 8 := by
      have hARnn : 0 ≤ (A : ℝ) * R := mul_nonneg A.coe_nonneg hRpos.le
      calc
        (A : ℝ) * R * (1 + T) ≤ (A : ℝ) * R * 2 :=
          mul_le_mul_of_nonneg_left h1T hARnn
        _ ≤ (1 / 16 : ℝ) * 2 := mul_le_mul_of_nonneg_right hsmallA (by positivity)
        _ = 1 / 8 := by norm_num
    have hsqrtT : Real.sqrt T ≤ 1 / (8 * ((B : ℝ) + 1)) := by
      rw [show (1 : ℝ) / (8 * ((B : ℝ) + 1)) =
        Real.sqrt ((1 / (8 * ((B : ℝ) + 1))) ^ 2) from
          (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt (le_trans hTB ?_)
      rw [div_pow, one_pow, mul_pow]
      norm_num
    have harm2 : (B : ℝ) * (2 * Real.sqrt T) ≤ 1 / 4 := by
      calc
        (B : ℝ) * (2 * Real.sqrt T) = 2 * (B : ℝ) * Real.sqrt T := by ring
        _ ≤ 2 * (B : ℝ) * (1 / (8 * ((B : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsqrtT (by positivity)
        _ = (B : ℝ) / ((B : ℝ) + 1) * (1 / 4) := by
          field_simp
          ring
        _ ≤ 1 / 4 := by
          have hfrac : (B : ℝ) / ((B : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [B.coe_nonneg]
          nlinarith [hfrac,
            div_nonneg B.coe_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1)]
    have harm3 :
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤ 1 / 8 := by
      calc
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤
            2 * (C : ℝ) * (R / 4) * 2 * 2 := by
          gcongr
        _ = 2 * ((C : ℝ) * R) := by ring
        _ ≤ 2 * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hsmallC (by positivity)
        _ = 1 / 8 := by norm_num
    linarith
  have hLip : ∀ N : ℕ, ‖F (fseq N) - F fLo‖ ≤
      ((1 / 2 : ℝ≥0) : ℝ) * ‖fseq N - fLo‖ := by
    intro N
    dsimp only [F]
    rw [dite_eq_left (hstateN N), dite_eq_left hstateLo]
    have hdist := tameMap_dist_le (I := I) (M := M) g₀ 1 hRpos.le
      (A := A) (B := B) (C := C) hlo.remainder_continuous hsingle
      (T := T) (ρ := R / 4) hT hT1 (fseq N) fLo
      (hpack N).2.2.2.2.2 hlo.forcing_norm_le_quarter_radius (hstateN N) hstateLo
    calc ‖nemytskiiTame (I := I) (M := M) g₀ 1 hRpos.le hlo.remainder_continuous
          hsingle (field (fseq N)) (hstateN N) -
        nemytskiiTame (I := I) (M := M) g₀ 1 hRpos.le hlo.remainder_continuous
          hsingle (field fLo) hstateLo‖
        ≤ ((A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
            2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T)) *
          ‖fseq N - fLo‖ := hdist
      _ ≤ (1 / 2 : ℝ) * ‖fseq N - fLo‖ :=
          mul_le_mul_of_nonneg_right hΛhalf (norm_nonneg _)
  have hconv : Tendsto fseq atTop (𝓝 fLo) := by
    refine Analysis.FunctionalAnalysis.FixedPoint.tendsto_of_projected_fixed_points
      (P := fun N => timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N)
      (F := F) (u := fLo) (uN := fseq)
      (fun x => timeL2EigenProj_tendsto (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T x)
      (fun N => norm_timeL2EigenProj_le_one (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N)
      hFfixLo hfixN (L := (1 / 2 : ℝ≥0)) (by norm_num) hLip
  exact ⟨fseq, hconv, hpack⟩

theorem exists_galerkin_projected_forcing_sequence_with_mode_convergence_background (g₀ g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters) {Rcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (solution : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : Background.Solution.IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT solution fLo Rcap) :
    ∃ (fseq : ℕ → timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) (fseq N) i) u) t) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg
                K.threshold_lt K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos hlo.metric_realization)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
                    K.outer_pos K.realize_pos).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize / 4 := by
  obtain ⟨fseq, hconv, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence_background (I := I) (M := M) g₀ g_bg K hT hT1 solution fLo hlo
  refine ⟨fseq, hconv, fun i t ht => ?_, hpack⟩
  have hmode : Tendsto (fun N => timeModeCoeff (I := I) (M := M) (fseq N) i)
      atTop (𝓝 (timeModeCoeff (I := I) (M := M) fLo i)) := by
    have hcl := ((tensorHsCoeffL (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (a := ((1 : ℕ) : ℝ)) i).compLpL 2 (timeMeasure T)).continuous.tendsto fLo
    exact Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl) (hcl.comp hconv)
  exact tendsto_perModeConvolution_of_tendsto_timeL2
    (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hmode ht

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Forcing

end
