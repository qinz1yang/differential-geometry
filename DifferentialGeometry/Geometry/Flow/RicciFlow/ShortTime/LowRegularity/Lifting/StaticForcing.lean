module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.SmallTimeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.FixedPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.ZeroOrderBounds
public import DifferentialGeometry.Analysis.Integration.Lp.Const

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformPathBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Perturbation

section TimeConst

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

def timeConstL2 (T : ℝ) (x : X) : timeL2 X T :=
  (memLp_const (μ := timeMeasure T) (p := 2) x).toLp _

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem norm_timeConstL2_le (T : ℝ) (x : X) :
    ‖timeConstL2 T x‖ ≤ ‖x‖ * Real.sqrt T :=
  norm_toLp_le_bd (memLp_const (μ := timeMeasure T) (p := 2) x) (norm_nonneg x)
    (Filter.Eventually.of_forall fun _ => le_rfl)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem compLpL_timeConstL2 (L : X →L[ℝ] Y) (T : ℝ) (x : X) :
    L.compLpL 2 (timeMeasure T) (timeConstL2 T x) = timeConstL2 T (L x) := by
  simpa [timeConstL2] using
    ContinuousLinearMap.compLpL_const (μ := timeMeasure T) L x

end TimeConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem timeL2Inclusion_const {g : SmoothRiemannianMetric I M} {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : ℝ) (x : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hτσ
        (timeConstL2 T x) =
      timeConstL2 T
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hτσ x) :=
  compLpL_timeConstL2 _ T x

def staticForce (g₀ g_bg : SmoothRiemannianMetric I M) (σ : ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 σ :=
  smoothCcToTensorHs (I := I) (M := M) g₀ σ
    (DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg g₀)

omit [BoundarylessManifold I M] in
theorem staticForce_incl (g₀ g_bg : SmoothRiemannianMetric I M) {τ σ : ℝ}
    (hτσ : τ ≤ σ) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hτσ
        (staticForce (I := I) (M := M) g₀ g_bg σ) =
      staticForce (I := I) (M := M) g₀ g_bg τ :=
  tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀ hτσ _

omit [BoundarylessManifold I M] in
theorem staticForce_congr (g₀ g_bg : SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a = b) :
    Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2 hab
        (staticForce (I := I) (M := M) g₀ g_bg a) =
      staticForce (I := I) (M := M) g₀ g_bg b := by
  cases hab
  rfl

omit [BoundarylessManifold I M] in
theorem staticForcing_eq_zeroStateDeTurckRemainderH2 (g₀ g_bg : SmoothRiemannianMetric I M) :
    Intrinsic.DeTurck.Remainder.zeroStateDeTurckRemainderH2 (I := I) (M := M) g₀ g_bg =
      staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ) := by
  refine Eq.trans (congrArg (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ))
    (DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainder_zero (I := I) (M := M) g₀ g_bg _ _)) ?_
  exact Tensor.SobolevScale.TensorHs.ext (funext fun _ => rfl)

omit [BoundarylessManifold I M] in
theorem lowerScaleForce_eq_static (g : SmoothRiemannianMetric I M) :
    LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g =
      staticForce (I := I) (M := M) g g (1 : ℝ) := by
  refine Eq.trans (congrArg
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
    (staticForcing_eq_zeroStateDeTurckRemainderH2 (I := I) (M := M) g g)) ?_
  exact staticForce_incl (I := I) (M := M) g g _

theorem deTurckRemainderOnLowerState_zero_eq_staticForce (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal)) :
    deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ =
      staticForce (I := I) (M := M) g₀ g_bg ((1 : ℕ) : ℝ) :=
  LowRegularity.Uniform.Remainder.deTurckRemainderOnLowerState_zero_eq_deTurckRHS (I := I) (M := M) g₀ g_bg hR hδ hreal hcore

theorem deTurckRemainderOnLowerState_zero_h1_eq_staticForce (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal)) :
    Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
          ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩) =
      staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ) := by
  refine Eq.trans (congrArg
    (fun v => Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) v)
    (deTurckRemainderOnLowerState_zero_eq_staticForce (I := I) (M := M) g₀ g_bg hR hδ hreal hcore)) ?_
  exact staticForce_congr (I := I) (M := M) g₀ g_bg _

def liftForceHi (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)) T :=
  timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ))

def liftForceLo (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (1 : ℝ)) T :=
  timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ))

omit [BoundarylessManifold I M] in
theorem timeConst_static_incl (g₀ g_bg : SmoothRiemannianMetric I M) {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : ℝ) :
    timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hτσ
        (timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg σ)) =
      timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg τ) := by
  rw [timeL2Inclusion_const, staticForce_incl]

omit [BoundarylessManifold I M] in
theorem lift_force_incl (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (by norm_num : (1 : ℝ) ≤ (2 : ℝ))
        (liftForceHi (I := I) (M := M) g₀ g_bg T) =
      liftForceLo (I := I) (M := M) g₀ g_bg T :=
  timeConst_static_incl (I := I) (M := M) g₀ g_bg _ T

omit [BoundarylessManifold I M] in
theorem norm_liftForceHi_le (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    {D : ℝ} (hD : ‖staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ)‖ ≤ D) :
    ‖liftForceHi (I := I) (M := M) g₀ g_bg T‖ ≤ D * Real.sqrt T :=
  (norm_timeConstL2_le T _).trans
    (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg T))

omit [BoundarylessManifold I M] in
theorem norm_liftForceLo_le (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    {D : ℝ} (hD : ‖staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ)‖ ≤ D) :
    ‖liftForceLo (I := I) (M := M) g₀ g_bg T‖ ≤ D * Real.sqrt T :=
  (norm_timeConstL2_le T _).trans
    (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg T))

omit [BoundarylessManifold I M] in
theorem liftForceLo_lowerScale (g : SmoothRiemannianMetric I M) (T : ℝ) :
    liftForceLo (I := I) (M := M) g g T =
      timeConstL2 T (LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g) := by
  rw [liftForceLo, lowerScaleForce_eq_static]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

end
