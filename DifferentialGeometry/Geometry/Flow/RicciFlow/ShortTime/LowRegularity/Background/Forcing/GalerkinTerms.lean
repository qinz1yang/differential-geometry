module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.ForcingTerms
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ZeroPerturbation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformPathBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Forcing

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem galerkinN_evalBackground (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        ⟨Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC (I := I) (M := M) g₀ 1 R S c,
          Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC_mem (I := I) (M := M) g₀ 1 hR.le S c⟩ =
      deTurckSmoothN (I := I) (M := M) g₀ g_bg 1
        (ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
        (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR.le hreal S c) := by
  have hsub :
      (⟨Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC (I := I) (M := M) g₀ 1 R S c,
        Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC_mem (I := I) (M := M) g₀ 1 hR.le S c⟩ :
          lowerState (I := I) (M := M) g₀ 1 R) =
        ⟨smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c),
          Galerkin.galerkinCoreRep_ball (I := I) (M := M) g₀ hR.le S c⟩ :=
    Subtype.ext (Galerkin.galerkinCoreRep_eq (I := I) (M := M) g₀ R S c).symm
  rw [hsub]
  exact deTurckRemainderOnLowerState_on_smooth (I := I) (M := M) g₀ g_bg hR hδ hreal hcore
    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)
    (Galerkin.galerkinCoreRep_ball (I := I) (M := M) g₀ hR.le S c)

theorem galerkinTermIdBackground (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
          ⟨Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC (I := I) (M := M) g₀ 1 R S c,
            Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC_mem (I := I) (M := M) g₀ 1 hR.le S c⟩ -
        deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
          ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ =
      smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
        ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
              (ccTensor02Symm (I := I) (M := M) g₀
                (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
              (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR.le hreal S c)
              (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR.le hreal)).secondOrderAction
            (I := I) (M := M)
            (ccTensor02Symm (I := I) (M := M) g₀
              (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) +
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
              (ccTensor02Symm (I := I) (M := M) g₀
                (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
              (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR.le hreal S c)
              (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR.le hreal)).firstOrderAction
            (I := I) (M := M)
            (ccTensor02Symm (I := I) (M := M) g₀
              (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c))) := by
  obtain ⟨_, _, hsplit⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowData_split (I := I) (M := M) g₀ g_bg
  set W := ccTensor02Symm (I := I) (M := M) g₀
    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c) with hW
  set U : lowerState (I := I) (M := M) g₀ 1 R :=
    ⟨Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC (I := I) (M := M) g₀ 1 R S c,
      Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC_mem (I := I) (M := M) g₀ 1 hR.le S c⟩ with hU
  set Z : lowerState (I := I) (M := M) g₀ 1 R :=
    ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ with hZ
  let P := Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR.le hreal S c
  let P₀ := gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR.le hreal
  let N := deTurckSmoothN (I := I) (M := M) g₀ g_bg 1 W hδ P
  let N₀ := deTurckSmoothN (I := I) (M := M) g₀ g_bg 1
    (0 : SmoothCcTensor g₀ 0 2) hδ P₀
  let Rm := deTurckSmoothRemainder (I := I) g₀ g_bg W hδ P
  let Rm₀ := deTurckSmoothRemainder (I := I) g₀ g_bg
    (0 : SmoothCcTensor g₀ 0 2) hδ P₀
  set A :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg W hδ P P₀).secondOrderAction
        (I := I) (M := M) W +
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg W hδ P P₀).firstOrderAction
        (I := I) (M := M) W with hA
  have h₁ :
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal U -
          deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal Z =
        N - N₀ := by
    dsimp only [N, N₀, P, P₀, W]
    rw [hU, hZ]
    rw [galerkinN_evalBackground (I := I) (M := M) g₀ g_bg hR hδ hreal hcore S c,
      LowRegularity.Uniform.Remainder.deTurckRemainderOnLowerState_zero_eq_deTurckRHS (I := I) (M := M) g₀ g_bg hR hδ hreal hcore,
      ← deTurckSmoothN_zero (I := I) (M := M) g₀ g_bg 1 hδ
        (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR.le hreal)]
  have h₂ : N - N₀ =
      smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) (Rm - Rm₀) := by
    dsimp only [N, N₀, Rm, Rm₀, P, P₀]
    exact deTurckSmoothN_sub_eq_smoothCcToTensorHs_remainderSub (I := I) (M := M)
      g₀ g_bg 1 _ _ hδ _ hδ _
  have hsymm : ∀ (x : M) (u v : TangentSpace I x),
      TensorHilbertSobolev.ccTensorBilin (I := I) g₀ W x u v = TensorHilbertSobolev.ccTensorBilin (I := I) g₀ W x v u := by
    rw [hW]
    exact smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)
  have h₃ : Rm - Rm₀ = A := by
    rw [hA]
    dsimp only [Rm, Rm₀]
    exact (hsplit W hsymm hδ3 hδ0 P P₀).1
  exact h₁.trans (h₂.trans
    (congrArg (smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)) h₃))

theorem galerkinTermCapBackground (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧
      ∀ (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
            ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
              (ccTensor02Symm (I := I) (M := M) g₀
                (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
              (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
              (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).secondOrderCoefficient.toSection x) ≤
          Cδ ^ 2 := by
  obtain ⟨K, hK, hsplit⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowData_split (I := I) (M := M) g₀ g_bg
  refine ⟨K * (δ / (1 - δ) ^ 2),
    mul_nonneg hK (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  intro S c x
  exact (hsplit _
    (smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M)
      g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c))
    hδ3 hδ0 (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
      (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).2 x

def galerkinActionVectorBackground (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ) :=
  smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).secondOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) +
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).firstOrderAction
        (I := I) (M := M)
        (ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)))

open scoped Classical in
theorem galerkinForceTermBackground (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ Ctop B1 ρ P : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ P →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1
        (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
        (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
        S c i =
      if i ∈ S then
        (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le⟩).coeff i +
          (smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
            ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
                  (ccTensor02Symm (I := I) (M := M) g₀
                    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) hδ
                  (Galerkin.galerkinRepFib (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal) S c)
                  (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal))).secondOrderAction (I := I) (M := M)
                (ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) +
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
                  (ccTensor02Symm (I := I) (M := M) g₀
                    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) hδ
                  (Galerkin.galerkinRepFib (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal) S c)
                  (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal))).firstOrderAction (I := I) (M := M)
                (ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)))).coeff i
      else 0 := by
  have harm := galerkinTermIdBackground (I := I) (M := M) g₀ g_bg
    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP) hδ hδ0 hδ3
    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
      hP.le hreal) hcore S c
  have hval :
      LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal
          ⟨Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c,
            Intrinsic.HeatSemigroup.Galerkin.galerkinTameStateC_mem (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le S c⟩ =
        LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le⟩ +
          smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
            ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
                  (ccTensor02Symm (I := I) (M := M) g₀
                    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) hδ
                  (Galerkin.galerkinRepFib (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal) S c)
                  (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal))).secondOrderAction (I := I) (M := M)
                (ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) +
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg
                  (ccTensor02Symm (I := I) (M := M) g₀
                    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c)) hδ
                  (Galerkin.galerkinRepFib (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal) S c)
                  (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
                    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop)
                      (B1 := B1) (ρ := ρ) hP.le hreal))).firstOrderAction (I := I) (M := M)
                (ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀
                    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) S c))) :=
    sub_eq_iff_eq_add'.mp harm
  rw [Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ite_eq_left hi, hval, Tensor.SobolevScale.TensorHs.add_coeff]
  · rw [ite_eq_right hi, ite_eq_right hi]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Forcing

end
