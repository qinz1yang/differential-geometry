module

public import DifferentialGeometry.Analysis.Integration.Measure.ModelChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Naturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lCost_pullback_cross
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (x y : M) (tau : ℝ) :
    lCost (S.pullback Φ) T x y tau = lCost S T (Φ x) (Φ y) tau := by
  unfold lCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, hzero, hend, hlength⟩
    refine ⟨fun s => Φ (alpha s),
      (Φ.contMDiff.of_le (by norm_num)).comp halpha,
      congrArg Φ hzero, congrArg Φ hend, ?_⟩
    rw [lLength_pullback_cross] at hlength
    exact hlength
  · rintro ⟨alpha, halpha, hzero, hend, hlength⟩
    refine ⟨fun s => Φ.symm (alpha s),
      (Φ.symm.contMDiff.of_le (by norm_num)).comp halpha, ?_, ?_, ?_⟩
    · change Φ.symm (alpha 0) = x
      rw [hzero, Φ.symm_apply_apply]
    · change Φ.symm (alpha (Real.sqrt tau)) = y
      rw [hend, Φ.symm_apply_apply]
    · rw [lLength_pullback_cross]
      change lLength S T (fun r => Φ (Φ.symm (alpha (Real.sqrt r)))) 0 tau = r
      have hfun : (fun r => Φ (Φ.symm (alpha (Real.sqrt r)))) =
          squareRootReparametrization alpha := by
        funext r
        simp only [Φ.apply_symm_apply, squareRootReparametrization]
      rw [hfun]
      exact hlength

end DifferentialGeometry.RicciFlow.Perelman

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem redDensity_transContinuousLinearEquiv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (e : E ≃L[ℝ] F)
    (T : ℝ) (x y : M) (tau : ℝ) :
    redDensity (S.pullback (ContinuousLinearEquiv.toTransContinuousLinearEquiv
      (n := ∞) I M e).symm) T x y tau = redDensity S T x y tau := by
  have hcost := lCost_pullback_cross S
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm T x y tau
  change lCost (S.pullback (ContinuousLinearEquiv.toTransContinuousLinearEquiv
    (n := ∞) I M e).symm) T x y tau = lCost S T x y tau at hcost
  unfold redDensity redLength
  rw [hcost, ← e.toLinearEquiv.finrank_eq]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem redVolume_transContinuousLinearEquiv [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (e : E ≃L[ℝ] F)
    (T : ℝ) (x : M) (tau : ℝ) :
    redVolume (S.pullback (ContinuousLinearEquiv.toTransContinuousLinearEquiv
      (n := ∞) I M e).symm) T x tau = redVolume S T x tau := by
  unfold redVolume
  simp_rw [redDensity_transContinuousLinearEquiv]
  change (∫⁻ y, ENNReal.ofReal (redDensity S T x y tau)
    ∂riemannianVolumeMeasure (I := I.transContinuousLinearEquiv e)
      (M := M) ((S.metric (T - tau)).transContinuousLinearEquiv e)) = _
  rw [Analysis.Integration.Measure.riemannianVolumeMeasure_transContinuousLinearEquiv]

end DifferentialGeometry.RicciFlow.Perelman
