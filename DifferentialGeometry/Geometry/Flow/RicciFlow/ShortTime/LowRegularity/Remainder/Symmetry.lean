module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Forcing.SmoothIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.SymmetryPreservation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Symmetry
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
theorem ccTensor02Symm_smoothRem (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T) :
    ccTensor02Symm (I := I) (M := M) g₀
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ :=
  ccTensor02Symm_of_swap (I := I) (M := M) g₀
    (swap_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ
      (swap_of_ccTensor02Symm (I := I) (M := M) g₀ hT))

omit [BoundarylessManifold I M] in
theorem smoothN_eq_embed (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ =
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) := by
  ext i
  rfl

theorem symmHs_smoothN (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (hσ : (0 : ℝ) ≤ (a : ℝ)) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hT : ccTensor02Symm (I := I) (M := M) g₀ T = T) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ) =
      deTurckSmoothN (I := I) (M := M) g₀ g_bg a T hδ_lt hδ := by
  rw [smoothN_eq_embed (I := I) (M := M) g₀ g_bg a T hδ_lt hδ]
  exact symmHs_smoothCc_eq_self (I := I) (M := M) g₀ hσ _
    (ccTensor02Symm_smoothRem (I := I) (M := M) g₀ g_bg T hδ_lt hδ hT)

theorem symmHs_deTurckRemainderOnSmoothCore (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (x : smoothCore (I := I) (M := M) g₀ R) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal x) =
      deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal x :=
  symmHs_smoothN (I := I) (M := M) g₀ g_bg 1 hσ
    (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x)) hδ
    (hreal _ (coreSymm_h2 (I := I) (M := M) g₀ x))
    (ccTensor02Symm_idem (I := I) (M := M) g₀ (coreRep g₀ x))

theorem symmHs_deTurckRemainderOnLowerState (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (u : lowerState (I := I) (M := M) g₀ 1 R) :
    symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal u) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal u := by
  set C : Set (lowerState (I := I) (M := M) g₀ 1 R) :=
    {w | symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w} with hC_def
  have hclosed : IsClosed C :=
    isClosed_eq ((symmHs (I := I) (M := M) g₀ hσ).continuous.comp hcont) hcont
  have hsub : smoothCore (I := I) (M := M) g₀ R ⊆ C := by
    intro w hw
    have hx := deTurckRemainderOnLowerState_on_smoothCore (I := I) (M := M) g₀ g_bg hR hδ hreal hcore ⟨w, hw⟩
    change symmHs (I := I) (M := M) g₀ hσ
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w) =
      deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal w
    rw [hx]
    exact symmHs_deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal hσ ⟨w, hw⟩
  have hCuniv : C = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (smoothCore_dense (I := I) (M := M) g₀ hR).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  have hu : u ∈ C := by rw [hCuniv]; trivial
  exact hu

theorem deTurck_remainder_forcing_symmetric_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (hσ : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ hσ (gforce t) = gforce t := by
  filter_upwards [hforce] with t ht
  rw [ht]
  exact symmHs_deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal hcont hcore hσ (u t)

theorem duhamel_solution_of_deTurck_remainder_symmetric_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (ha : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)) (h2 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    (hT : 0 < T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce t :=
  duhamel_solution_symmetric_ae (I := I) (M := M) g₀ ha h2 hT gforce
    (deTurck_remainder_forcing_symmetric_ae (I := I) (M := M) g₀ g_bg hR hδ hreal hcont hcore ha u
      gforce hforce)

theorem symmHs_congr (g : SmoothRiemannianMetric I M) {a b : ℝ} (hab : a = b)
    (ha : (0 : ℝ) ≤ a) (hb : (0 : ℝ) ≤ b)
    (u : TensorHs (I := I) (M := M) g 0 2 a) :
    symmHs (I := I) (M := M) g hb
        (tensorHsCongr (I := I) (M := M) g 0 2 hab u) =
      tensorHsCongr (I := I) (M := M) g 0 2 hab
        (symmHs (I := I) (M := M) g ha u) := by
  cases hab
  rfl

theorem duhamel_solution_of_deTurck_remainder_symmetric_h3_ae (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (ha : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)) (h2 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    (h3 : (0 : ℝ) ≤ (3 : ℝ)) (hex : ((1 : ℕ) : ℝ) + 2 = (3 : ℝ))
    (hT : 0 < T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t)) :
    ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g₀ h3
          (tensorHsCongr (I := I) (M := M) g₀ 0 2 hex
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce t)) =
        tensorHsCongr (I := I) (M := M) g₀ 0 2 hex
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
            gforce t) := by
  filter_upwards [duhamel_solution_of_deTurck_remainder_symmetric_ae (I := I) (M := M) g₀ g_bg hR hδ hreal
    hcont hcore ha h2 hT u gforce hforce] with t ht
  rw [symmHs_congr (I := I) (M := M) g₀ hex h2 h3, ht]

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end
