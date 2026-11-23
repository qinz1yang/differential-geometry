module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.ConnectionLaplacianJetBounds.Defs
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Symmetry
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.SlotSwapEquivariance

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem swap_deTurckRHSTerm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  rw [domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
    (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) x]
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have h1 := unitModel_of_deTurckRHSSection_realize (I := I) (M := M) g₀ g_bg T
    hδ_lt hδ (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) rfl x
    (fun i => v ((Equiv.swap (0 : Fin 2) 1) i))
  have h2 := unitModel_of_deTurckRHSSection_realize (I := I) (M := M) g₀ g_bg T
    hδ_lt hδ (deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ) rfl x v
  rw [h1, h2]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact deTurckRicciRHS_symm (I := I) g_bg
    (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x (v 1) (v 0)

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem smoothRem_eq_term_sub (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ =
      deTurckRHSTerm (I := I) g₀ g_bg T hδ_lt hδ -
        rawTensorConnLapSmooth (I := I) g₀ 0 2 T :=
  rfl

omit [SigmaCompactSpace M] in
theorem swap_smoothRem (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T = T) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ := by
  rw [smoothRem_eq_term_sub (I := I) (M := M) g₀ g_bg T hδ_lt hδ,
    ddc_swap_sub (I := I) (M := M) g₀,
    swap_deTurckRHSTerm (I := I) (M := M) g₀ g_bg T hδ_lt hδ,
    ← rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) T,
    hT]

omit [SigmaCompactSpace M] in
theorem ccTensor02Symm_deTurckSmoothRemainder_of_ccTensor02Symm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T)) δ) :
    ccTensor02Symm (I := I) (M := M) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ T) hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ T) hδ_lt hδ :=
  ccTensor02Symm_of_swap (I := I) (M := M) g₀
    (swap_smoothRem (I := I) (M := M) g₀ g_bg
      (ccTensor02Symm (I := I) (M := M) g₀ T) hδ_lt hδ
      (swap_of_ccTensor02Symm (I := I) (M := M) g₀
        (ccTensor02Symm_idem (I := I) (M := M) g₀ T)))

omit [SigmaCompactSpace M] in
theorem bilin_smoothRem_symm (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) x v w =
      ccTensorBilin (I := I) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) x w v :=
  bilin_symm_of_ccTensor02Symm (I := I) (M := M) g₀
    (ccTensor02Symm_of_swap (I := I) (M := M) g₀
      (swap_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ
        (swap_of_ccTensor02Symm (I := I) (M := M) g₀ hT))) x v w

end DifferentialGeometry.Analysis.Spectral

end
