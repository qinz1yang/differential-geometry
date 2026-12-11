module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.CrossEstimate
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a T : ℝ}

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem timeIncl_trans
    {ρ τ σ : ℝ} (hρτ : ρ ≤ τ) (hτσ : τ ≤ σ)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (hρτ.trans hτσ) f =
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hρτ
        (timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hτσ f) := by
  refine timeModeCoeff_injective (I := I) (M := M) hcompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M),
    timeModeCoeff_timeL2Inclusion (I := I) (M := M),
    timeModeCoeff_timeL2Inclusion (I := I) (M := M)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem ha1_down
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 1 by linarith)
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
          a hT 0 f) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) := by
  refine timeModeCoeff_injective (I := I) (M := M) hcompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M),
    maximalRegularityDuhamelSolutionFieldHa1, maximalRegularityDuhamelSolutionField,
    timeModeCoeff_add (I := I) (M := M),
    timeModeCoeff_add (I := I) (M := M),
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (a := a) (T := T) hT.le,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M)
      (a := a - 1) (T := T) hT.le,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a) hT hT1,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a - 1) hT.le,
    homModeCoeff_zero (I := I) (M := M) (a := a) hT i,
    homModeCoeff_zero (I := I) (M := M) (a := a - 1) hT i,
    zero_add]
  unfold solutionModeCoeff
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M)]
  simp only [zero_add]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem duhamel_down
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 f) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) := by
  let hmid : a + 1 ≤ a + 2 := by linarith
  let heq : (a - 1) + 2 ≤ a + 1 := by linarith
  have htrans := timeIncl_trans (I := I) (M := M) heq hmid hcompact
    (maximalRegularityDuhamelSolutionField (I := I) (M := M)
      a hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) f)
  have hduh := duhamel_incl (I := I) (M := M)
    hT hT1 hcompact
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) f
  calc
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 f) =
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        heq
        (timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) hmid
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 f)) := by simpa only using htrans
    _ = timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) heq
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
            a hT 0 f) := congrArg _ hduh
    _ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) :=
      ha1_down (I := I) (M := M) hT hT1 hcompact f

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem duhamel_mid_down
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a - 1) + 1 ≤ a + 1 by linarith)
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
          a hT 0 f) =
      maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
        (a - 1) hT 0
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) := by
  refine timeModeCoeff_injective (I := I) (M := M) hcompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M),
    maximalRegularityDuhamelSolutionFieldHa1, maximalRegularityDuhamelSolutionFieldHa1,
    timeModeCoeff_add (I := I) (M := M),
    timeModeCoeff_add (I := I) (M := M),
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (a := a) (T := T) hT.le,
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (a := a - 1) (T := T) hT.le,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a) hT hT1,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a - 1) hT hT1,
    homModeCoeff_zero (I := I) (M := M) (a := a) hT i,
    homModeCoeff_zero (I := I) (M := M) (a := a - 1) hT i,
    zero_add]
  unfold solutionModeCoeff
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M)]
  simp only [zero_add]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem zeroRepr_down_ae
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    (fun t =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 1 ≤ a + 1 by linarith)
        ((zeroDuhamelCross (I := I) (M := M)
          hT hcompact f).repr t)) =ᵐ[timeMeasure T]
      fun t =>
        (zeroDuhamelCross (I := I) (M := M)
          (a := a - 1) hT hcompact
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f)).repr t := by
  let hmid : (a - 1) + 1 ≤ a + 1 := by linarith
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s) hmid
  let fLo := timeL2Inclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show a - 1 ≤ a by linarith) f
  let uHi := maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
    a hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) f
  let uLo := maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
    (a - 1) hT
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 2)) fLo
  have hcoe :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) hmid uHi =ᵐ[timeMeasure T]
        fun t => J (uHi t) :=
    J.coeFn_compLpL (p := 2) (μ := timeMeasure T) uHi
  have hfield :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) hmid uHi = uLo := by
    simpa only [hmid, uHi, uLo, fLo] using
      duhamel_mid_down (I := I) (M := M) hT hT1 hcompact f
  have hpoint : (fun t => J (uHi t)) =ᵐ[timeMeasure T] fun t => uLo t := by
    refine hcoe.symm.trans ?_
    rw [hfield]
  have hhi := zeroRepr_ae (I := I) (M := M)
    hT hT1 hcompact f
  have hlo := zeroRepr_ae (I := I) (M := M)
    (a := a - 1) hT hT1 hcompact fLo
  filter_upwards [hhi, hpoint, hlo] with t hhit hpointt hlot
  change J ((zeroDuhamelCross (I := I) (M := M)
    hT hcompact f).repr t) =
      (zeroDuhamelCross (I := I) (M := M)
        (a := a - 1) hT hcompact fLo).repr t
  rw [hhit, hlot]
  exact hpointt

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem timeOp_down
    (AHi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hAHi : AEStronglyMeasurable AHi (timeMeasure T))
    (CHi : NNReal) (hCHi : ∀ᵐ t ∂timeMeasure T, ‖AHi t‖ ≤ (CHi : ℝ))
    (ALo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hALo : AEStronglyMeasurable ALo (timeMeasure T))
    (CLo : NNReal) (hCLo : ∀ᵐ t ∂timeMeasure T, ‖ALo t‖ ≤ (CLo : ℝ))
    (hcompat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (AHi t) =
        (ALo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 2 ≤ a + 2 by linarith)))
    (u : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T) :
    timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith)
        (timeOp AHi hAHi CHi hCHi u) =
      timeOp ALo hALo CLo hCLo
        (timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show (a - 1) + 2 ≤ a + 2 by linarith) u) := by
  let Jout := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show a - 1 ≤ a by linarith)
  let Jin := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show (a - 1) + 2 ≤ a + 2 by linarith)
  have hout :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)
          (timeOp AHi hAHi CHi hCHi u) =ᵐ[timeMeasure T]
        fun t => Jout (timeOp AHi hAHi CHi hCHi u t) :=
    Jout.coeFn_compLpL (p := 2) (μ := timeMeasure T)
      (timeOp AHi hAHi CHi hCHi u)
  have hin :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show (a - 1) + 2 ≤ a + 2 by linarith) u =ᵐ[timeMeasure T]
        fun t => Jin (u t) :=
    Jin.coeFn_compLpL (p := 2) (μ := timeMeasure T) u
  apply Lp.ext
  filter_upwards [hout, hin,
    timeOp_apply_ae AHi hAHi CHi hCHi u,
    timeOp_apply_ae ALo hALo CLo hCLo
      (timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith) u),
    hcompat] with t houtt hint hhit hlot hct
  rw [houtt, hhit, hlot, hint]
  have happ := congrArg (fun L => L (u t)) hct
  simpa only [Jout, Jin, ContinuousLinearMap.comp_apply] using happ

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem a1L2_down
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (AHi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hAHi : MemLp AHi 2 (timeMeasure T))
    (ALo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hALo : MemLp ALo 2 (timeMeasure T))
    (hcompat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (AHi t) =
        (ALo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 1 ≤ a + 1 by linarith)))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith)
        (a1L2Term (I := I) (M := M)
          hT hT1 hcompact AHi hAHi f) =
      a1L2Term (I := I) (M := M)
        (a := a - 1) hT hT1 hcompact ALo hALo
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) := by
  let Jout := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show a - 1 ≤ a by linarith)
  let Jin := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show (a - 1) + 1 ≤ a + 1 by linarith)
  let fLo := timeL2Inclusion (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (show a - 1 ≤ a by linarith) f
  have hout :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)
          (a1L2Term (I := I) (M := M)
            hT hT1 hcompact AHi hAHi f) =ᵐ[timeMeasure T]
        fun t => Jout
          (a1L2Term (I := I) (M := M)
            hT hT1 hcompact AHi hAHi f t) :=
    Jout.coeFn_compLpL (p := 2) (μ := timeMeasure T)
      (a1L2Term (I := I) (M := M)
        hT hT1 hcompact AHi hAHi f)
  have hhi :
      a1L2Term (I := I) (M := M)
          hT hT1 hcompact AHi hAHi f =ᵐ[timeMeasure T]
        fun t => AHi t
          ((zeroDuhamelCross (I := I) (M := M)
            hT hcompact f).repr t) := by
    simpa only [a1L2Term] using
      timeOpL2_apply_ae AHi hAHi
        (fun t => (zeroDuhamelCross (I := I) (M := M)
          hT hcompact f).repr t)
        (zeroRepr_meas (I := I) (M := M)
          hT hT1 hcompact f)
        (zeroReprNN (I := I) (M := M) hT f)
        (zeroRepr_ae_le (I := I) (M := M)
          hT hcompact f)
  have hlo :
      a1L2Term (I := I) (M := M)
          (a := a - 1) hT hT1 hcompact ALo hALo fLo =ᵐ[timeMeasure T]
        fun t => ALo t
          ((zeroDuhamelCross (I := I) (M := M)
            (a := a - 1) hT hcompact fLo).repr t) := by
    simpa only [a1L2Term] using
      timeOpL2_apply_ae ALo hALo
        (fun t => (zeroDuhamelCross (I := I) (M := M)
          (a := a - 1) hT hcompact fLo).repr t)
        (zeroRepr_meas (I := I) (M := M)
          (a := a - 1) hT hT1 hcompact fLo)
        (zeroReprNN (I := I) (M := M) (a := a - 1) hT fLo)
        (zeroRepr_ae_le (I := I) (M := M)
          (a := a - 1) hT hcompact fLo)
  have hrepr := zeroRepr_down_ae (I := I) (M := M)
    hT hT1 hcompact f
  apply Lp.ext
  filter_upwards [hout, hhi, hlo, hrepr, hcompat] with
      t houtt hhit hlot hrept hct
  rw [houtt, hhit, hlot]
  have happ := congrArg
    (fun L => L ((zeroDuhamelCross (I := I) (M := M)
      hT hcompact f).repr t)) hct
  have happ' :
      Jout (AHi t
        ((zeroDuhamelCross (I := I) (M := M)
          hT hcompact f).repr t)) =
        ALo t (Jin
          ((zeroDuhamelCross (I := I) (M := M)
            hT hcompact f).repr t)) := by
    simpa only [Jout, Jin, ContinuousLinearMap.comp_apply] using happ
  have hrept' :
      Jin ((zeroDuhamelCross (I := I) (M := M)
          hT hcompact f).repr t) =
        (zeroDuhamelCross (I := I) (M := M)
          (a := a - 1) hT hcompact fLo).repr t := by
    simpa only [Jin, fLo] using hrept
  change Jout (AHi t
      ((zeroDuhamelCross (I := I) (M := M)
        hT hcompact f).repr t)) =
    ALo t ((zeroDuhamelCross (I := I) (M := M)
      (a := a - 1) hT hcompact fLo).repr t)
  rw [happ', hrept']

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem nonautL2_down
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (A2Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (A2Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (A2Hi t) =
        (A2Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 2 ≤ a + 2 by linarith)))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (A1Hi t) =
        (A1Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 1 ≤ a + 1 by linarith)))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith)
        (nonautL2Map (I := I) (M := M)
          hT hT1 hcompact A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f) =
      nonautL2Map (I := I) (M := M)
        (a := a - 1) hT hT1 hcompact
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo
          (timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) f) := by
  unfold nonautL2Map
  rw [map_add]
  have htop := timeOp_down (I := I) (M := M)
    A2Hi hA2Hi C2Hi hC2Hi A2Lo hA2Lo C2Lo hC2Lo hA2compat
    (maximalRegularityDuhamelSolutionField (I := I) (M := M)
      a hT (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) f)
  rw [htop, duhamel_down (I := I) (M := M) hT hT1 hcompact f,
    a1L2_down (I := I) (M := M)
      hT hT1 hcompact A1Hi hA1Hi A1Lo hA1Lo hA1compat f]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem affine_unique
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (A2 : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : ℝ))
    (A1 : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : MemLp A1 2 (timeMeasure T))
    (f0 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hsmall :
      (C2 : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1.toLp A1‖ < 1)
    {f q : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T}
    (hf : f =
      nonautL2Map (I := I) (M := M)
        hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 f + f0)
    (hq : q =
      nonautL2Map (I := I) (M := M)
        hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 q + f0) :
    f = q := by
  let K : NNReal :=
    ⟨(C2 : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1.toLp A1‖,
      add_nonneg
        (mul_nonneg C2.coe_nonneg (by linarith [hT.le]))
        (by positivity)⟩
  let F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T →
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T :=
    fun z =>
      nonautL2Map (I := I) (M := M)
        hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 z + f0
  have hbase := nonautL2_contract (I := I) (M := M)
    hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 hsmall
  have hcontr : ContractingWith K F := by
    refine ⟨hbase.1, ?_⟩
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    change dist
      (nonautL2Map (I := I) (M := M)
          hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 z + f0)
      (nonautL2Map (I := I) (M := M)
          hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 z' + f0) ≤
        (K : ℝ) * dist z z'
    rw [dist_add_right]
    exact hbase.2.dist_le_mul z z'
  have hfixf : Function.IsFixedPt F f := by
    change nonautL2Map (I := I) (M := M)
        hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 f + f0 = f
    exact hf.symm
  have hfixq : Function.IsFixedPt F q := by
    change nonautL2Map (I := I) (M := M)
        hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 q + f0 = q
    exact hq.symm
  exact hcontr.fixedPoint_unique' hfixf hfixq

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem nonautL2_lift
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (A2Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hsmallHi :
      (C2Hi : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1))
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1)) T)
    (hsmallLo :
      (C2Lo : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (A2Hi t) =
        (A2Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 2 ≤ a + 2 by linarith)))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith)).comp (A1Hi t) =
        (A1Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 1 ≤ a + 1 by linarith)))
    (hf0compat :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith) f0Hi = f0Lo)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1)) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M)
        (a := a - 1) hT hT1 hcompact
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := r) (s := s) a T)
      (fHi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T),
      uHi = maximalRegularityDuhamelMap (I := I) (M := M)
          a hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M)
              hT hT1 hcompact
                A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        TimeSobolev.timeH1.trace0 _ T uHi =
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) ∧
        TimeSobolev.timeH1.timeDeriv _ T uHi =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                a hT 0 fHi) +
            (timeOp A2Hi hA2Hi C2Hi hC2Hi
                (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                  a hT 0 fHi) +
              a1L2Term (I := I) (M := M)
                hT hT1 hcompact A1Hi hA1Hi fHi +
              f0Hi) ∧
        timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) fHi = fLo ∧
        timeL2Inclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show (a - 1) + 2 ≤ a + 2 by linarith)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) =
          maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (a - 1) hT 0 fLo := by
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv⟩ :=
    nonautL2_forced (I := I) (M := M)
      hT hT1 hcompact A2Hi hA2Hi C2Hi hC2Hi
        A1Hi hA1Hi f0Hi hsmallHi
  have hmap := nonautL2_down (I := I) (M := M)
    hT hT1 hcompact
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo
      hA2compat hA1compat fHi
  have hdownFix :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith) fHi =
        nonautL2Map (I := I) (M := M)
            (a := a - 1) hT hT1 hcompact
              A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo
              (timeL2Inclusion (I := I) (M := M)
                (g := g) (r := r) (s := s)
                (show a - 1 ≤ a by linarith) fHi) +
          f0Lo := by
    let J : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T →L[ℝ]
        timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1)) T :=
      timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith)
    calc
      J fHi =
          J (nonautL2Map (I := I) (M := M)
              hT hT1 hcompact
                A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi) :=
        congrArg J hfHi
      _ = J (nonautL2Map (I := I) (M := M)
              hT hT1 hcompact
                A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi) +
            J f0Hi := map_add J _ _
      _ = nonautL2Map (I := I) (M := M)
              (a := a - 1) hT hT1 hcompact
                A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo (J fHi) +
            f0Lo := by
        rw [show J (nonautL2Map (I := I) (M := M)
            hT hT1 hcompact
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi) =
          nonautL2Map (I := I) (M := M)
            (a := a - 1) hT hT1 hcompact
              A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo (J fHi) by
            simpa only [J] using hmap,
          show J f0Hi = f0Lo by simpa only [J] using hf0compat]
  have hforce :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show a - 1 ≤ a by linarith) fHi = fLo :=
    affine_unique (I := I) (M := M)
      (a := a - 1) hT hT1 hcompact
        A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo
        f0Lo hsmallLo hdownFix hfLo
  have hfield0 := duhamel_down (I := I) (M := M)
    hT hT1 hcompact fHi
  have hfield :
      timeL2Inclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show (a - 1) + 2 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo := by
    rw [hfield0, hforce]
  exact ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield⟩

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a T : ℝ}

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem crossRepr_lo
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t := by
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext i
  rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, u.repr_coeff hT ht]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) := by
  filter_upwards [u.ae_coeffFun_eq_highRegularity_coeff,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hcoeff ht
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext i
  rw [u.repr_coeff hT ht, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
  exact hcoeff i

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem nonautL2_realize
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (A2 : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : ℝ))
    (A1 : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : MemLp A1 2 (timeMeasure T))
    (f0 : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a - 1)) T)
    (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
      (g := g) (r := r) (s := s) a T)
    (fHi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hduh : uHi = maximalRegularityDuhamelMap (I := I) (M := M)
      a hT 0 fHi)
    (hfixed : fHi =
      nonautL2Map (I := I) (M := M)
          hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 fHi + f0)
    (htrace : timeH1.trace0 _ T uHi =
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (hpde : timeH1.timeDeriv _ T uHi =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi) +
        (timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) +
          a1L2Term (I := I) (M := M)
            hT hT1 hcompact A1 hA1 fHi +
          f0))
    (hforce : timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) fHi = fLo)
    (hfield : timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0 fLo) :
    ∃ u : CrossScaleField (I := I) (M := M) g r s a T,
      u.lowRegularity = uHi ∧
      u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M)
        a hT 0 fHi ∧
      timeH1.trace0 _ T u.lowRegularity =
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) ∧
      timeH1.timeDeriv _ T u.lowRegularity =
        timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi ∧
      timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) fHi = fLo ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t) =
          (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t) ∧
      u.repr 0 = (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) ∧
      ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a ≤ a + 1 by linarith) (u.repr t) =
          u.lowRegularity.toFun t) ∧
      (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 1 by linarith) (u.repr t)) =ᵐ[timeMeasure T]
          fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (a - 1) hT 0 fLo t := by
  have hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi) =
        timeH1.toTimeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T uHi := by
    have h := duhamelField_pin (I := I) (M := M)
      hT hcompact
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) fHi
    rwa [← hduh] at h
  let u : CrossScaleField (I := I) (M := M) g r s a T :=
    strongCross (I := I) (M := M)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        a hT 0 fHi) uHi hlink
  have hlo : u.lowRegularity = uHi := rfl
  have hhi : u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M)
      a hT 0 fHi := rfl
  have htrace' : timeH1.trace0 _ T u.lowRegularity =
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) := by
    simpa only [hlo] using htrace
  have hpde' : timeH1.timeDeriv _ T u.lowRegularity =
      timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi := by
    calc
      timeH1.timeDeriv _ T u.lowRegularity =
          timeH1.timeDeriv _ T uHi := by rw [hlo]
      _ = timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) +
          (timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                a hT 0 fHi) +
            a1L2Term (I := I) (M := M)
              hT hT1 hcompact A1 hA1 fHi +
            f0) := hpde
      _ = timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) + fHi :=
        congrArg
          (fun z => timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) + z)
          hfixed.symm
      _ = timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi := by
        rw [hhi]
  have hzero : u.repr 0 =
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) := by
    have hinit : u.lowRegularity.initial =
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) := by
      simpa only [timeH1.trace0_apply] using htrace'
    refine Tensor.SobolevScale.TensorHs.ext ?_
    funext i
    rw [u.repr_coeff hT ⟨le_rfl, hT.le⟩,
      CrossScaleField.coeffFun, timeH1.toFun_zero, hinit,
      Tensor.SobolevScale.TensorHs.zero_coeff, Tensor.SobolevScale.TensorHs.zero_coeff]
  have hrepr_hi := crossRepr_hi_ae (I := I) (M := M) u hT
  have hincl :
      ⇑(timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi)) =ᵐ[timeMeasure T]
      fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t) :=
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show (a - 1) + 2 ≤ a + 2 by linarith)).coeFn_compLpL
        (p := 2) (μ := timeMeasure T)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi)
  have hfield_coe :
      (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show (a - 1) + 2 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi t)) =ᵐ[timeMeasure T]
      fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0 fLo t := by
    refine hincl.symm.trans ?_
    rw [hfield]
  have hlow_link := solutionField_toFun_ae (I := I) (M := M)
    (a := a - 1) hT hcompact
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s ((a - 1) + 2)) fLo
  have hcarrier_ae :
      (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t)) =ᵐ[timeMeasure T]
          fun t => (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t := by
    filter_upwards [u.link, hfield_coe, hlow_link] with t hu hf hl
    refine Tensor.SobolevScale.TensorHs.ext ?_
    funext i
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
    have huc := congrArg (fun z => z.coeff i) hu
    change
      ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) (u.highRegularity t)).coeff i) =
          (u.lowRegularity.toFun t).coeff i at huc
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, hhi] at huc
    have hfc := congrArg (fun z => z.coeff i) hf
    change
      ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t)).coeff i) =
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t).coeff i at hfc
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply] at hfc
    have hlc := congrArg (fun z => z.coeff i) hl
    change
      ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ (a - 1) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t)).coeff i) =
        ((maximalRegularityDuhamelMap (I := I) (M := M)
          (a - 1) hT 0 fLo).toFun t).coeff i at hlc
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply] at hlc
    exact huc.symm.trans (hfc.trans hlc)
  have hleft_cont : ContinuousOn
      (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t))
      (Icc (0 : ℝ) T) :=
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show a - 1 ≤ a by linarith)).continuous.comp_continuousOn
        u.lowRegularity.continuousOn_toFun
  have hright_cont : ContinuousOn
      (fun t => (maximalRegularityDuhamelMap (I := I) (M := M)
        (a - 1) hT 0 fLo).toFun t) (Icc (0 : ℝ) T) :=
    (maximalRegularityDuhamelMap (I := I) (M := M)
      (a - 1) hT 0 fLo).continuousOn_toFun
  have hregular : Icc (0 : ℝ) T ⊆ closure (interior (Icc (0 : ℝ) T)) := by
    rw [interior_Icc, closure_Ioo (ne_of_lt hT)]
  have hcarrier_on :
      ∀ t ∈ Icc (0 : ℝ) T,
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t) =
          (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t :=
    MeasureTheory.Measure.eqOn_of_ae_eq
      hcarrier_ae hleft_cont hright_cont hregular
  have hrepr_lo :
      (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 1 by linarith) (u.repr t)) =ᵐ[timeMeasure T]
          fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (a - 1) hT 0 fLo t := by
    filter_upwards [hrepr_hi, hfield_coe] with t hrepr hlow
    refine Tensor.SobolevScale.TensorHs.ext ?_
    funext i
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, hrepr,
      Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
    have hc := congrArg (fun z => z.coeff i) hlow
    change
      ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t)).coeff i) =
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t).coeff i at hc
    rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply] at hc
    rw [hhi]
    exact hc
  refine ⟨u, hlo, hhi, htrace', hpde', hforce, hcarrier_on, hzero,
    u.continuousOn_normSq_repr hT, ?_, hrepr_lo⟩
  intro t ht
  exact crossRepr_lo (I := I) (M := M) u hT ht

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_compatible_cross_scale_solution
    {g : SmoothRiemannianMetric I M} {T aLo aHi : ℝ}
    (hlo : aLo = aHi - 1) (hOrd : aLo ≤ aHi)
    (hOrdA1 : aLo + 1 ≤ aHi + 1) (hOrdSt : aLo + 2 ≤ aHi + 2)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aHi + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aHi + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi) T)
    (hsmallHi : (C2Hi : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aLo + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aLo + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hsmallLo : (C2Lo : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A2Hi t) =
        (A2Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A1Hi t) =
        (A1Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdA1))
    (hf0 : timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd f0Hi = f0Lo)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := 0) (s := 2) aHi T)
      (fHi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi) T),
      uHi = maximalRegularityDuhamelMap (I := I) (M := M) aHi hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        timeH1.trace0 _ T uHi = 0 ∧
        timeH1.timeDeriv _ T uHi =
          timeScaleLaplacian (I := I) (M := M) aHi
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) +
            (timeOp A2Hi hA2Hi C2Hi hC2Hi
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) +
              a1L2Term (I := I) (M := M) hT hT1
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                A1Hi hA1Hi fHi +
              f0Hi) ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi = fLo ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi) =
          maximalRegularityDuhamelSolutionField (I := I) (M := M) aLo hT 0 fLo ∧
        (∀ᵐ t ∂timeMeasure T,
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) = fLo t) ∧
        (∀ᵐ t ∂timeMeasure T,
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) =
            maximalRegularityDuhamelSolutionField (I := I) (M := M) aLo hT 0 fLo t) := by
  subst hlo
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield⟩ :=
    nonautL2_lift (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi hsmallHi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo f0Lo hsmallLo
      hA2compat hA1compat hf0 fLo hfLo
  refine ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield, ?_, ?_⟩
  · have hcoe :
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi =ᵐ[timeMeasure T]
          fun t =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) :=
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd).coeFn_compLpL (p := 2) (μ := timeMeasure T) fHi
    have hcoe2 :
        fLo =ᵐ[timeMeasure T]
          fun t =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) := by
      rw [← hforce]
      exact hcoe
    filter_upwards [hcoe2] with t ht
    exact ht.symm
  · have hcoe :
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              aHi hT 0 fHi) =ᵐ[timeMeasure T]
          fun t =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) :=
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrdSt).coeFn_compLpL (p := 2) (μ := timeMeasure T)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi)
    have hcoe2 :
        maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (aHi - 1) hT 0 fLo =ᵐ[timeMeasure T]
          fun t =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdSt
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                aHi hT 0 fHi t) := by
      rw [← hfield]
      exact hcoe
    filter_upwards [hcoe2] with t ht
    exact ht.symm

omit [BoundarylessManifold I M] in
theorem exists_compatible_cross_scale_field_realization
    {g : SmoothRiemannianMetric I M} {T aLo aHi : ℝ}
    (hlo : aLo = aHi - 1) (hOrd : aLo ≤ aHi)
    (hOrdA1 : aLo + 1 ≤ aHi + 1) (hOrdSt : aLo + 2 ≤ aHi + 2)
    (hOrdUp : aHi ≤ aHi + 1) (hOrdRp : aLo + 2 ≤ aHi + 1)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aHi + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aHi + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi) T)
    (hsmallHi : (C2Hi : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aLo + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aLo + 1) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hsmallLo : (C2Lo : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A2Hi t) =
        (A2Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A1Hi t) =
        (A1Lo t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdA1))
    (hf0 : timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd f0Hi = f0Lo)
    (fLo : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := 0) (s := 2) aHi T)
      (fHi : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi) T)
      (u : CrossScaleField (I := I) (M := M) g 0 2 aHi T),
      u.lowRegularity = uHi ∧
        u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        timeH1.trace0 _ T u.lowRegularity =
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 aHi) ∧
        timeH1.timeDeriv _ T u.lowRegularity =
          timeScaleLaplacian (I := I) (M := M) aHi u.highRegularity + fHi ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi = fLo ∧
        (∀ᵐ t ∂timeMeasure T,
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) = fLo t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (u.lowRegularity.toFun t) =
            (maximalRegularityDuhamelMap (I := I) (M := M) aLo hT 0 fLo).toFun t) ∧
        u.repr 0 = (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (aHi + 1)) ∧
        ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdUp (u.repr t) = u.lowRegularity.toFun t) ∧
        (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrdRp (u.repr t)) =ᵐ[timeMeasure T]
            fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
              aLo hT 0 fLo t := by
  subst hlo
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield, hforce_ae, -⟩ :=
    exists_compatible_cross_scale_solution (I := I) (M := M) (g := g)
      rfl hOrd hOrdA1 hOrdSt hT hT1
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi hsmallHi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo f0Lo hsmallLo
      hA2compat hA1compat hf0 fLo hfLo
  obtain ⟨u, hulo, huhi, htrace', hpde', -, hcarrier, hzero, hcontsq,
      hreprlo, hreprlow⟩ :=
    nonautL2_realize (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi fLo uHi fHi huHi hfHi htrace
      hderiv hforce hfield
  exact ⟨uHi, fHi, u, hulo, huhi, hfHi, htrace', hpde', hforce, hforce_ae,
    hcarrier, hzero, hcontsq, hreprlo, hreprlow⟩


end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
