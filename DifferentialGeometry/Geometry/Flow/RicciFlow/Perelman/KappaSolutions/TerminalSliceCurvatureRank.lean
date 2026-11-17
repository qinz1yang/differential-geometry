module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Endomorphism
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Analysis.LinearAlgebra.FiniteDimensional.RankContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

universe uHF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type uHF} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
  (F : PointedFlowData.{0, 0, uHF} (I := I) D)

local instance terminalSliceCurvatureRankTopology : TopologicalSpace F.M := F.topology
local instance terminalSliceCurvatureRankCharted : ChartedSpace H F.M := F.charted
local instance terminalSliceCurvatureRankSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalSliceCurvatureRankC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalSliceCurvatureRankC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalSliceCurvatureRankC3 : IsManifold I 3 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalSliceCurvatureRankT2 : T2Space F.M := F.t2
local instance terminalSliceCurvatureRankSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance terminalSliceCurvatureRankInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance terminalSliceCurvatureRankFiniteDimensional (x : F.M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

noncomputable abbrev terminalSliceCurvatureOperatorAt (t : ℝ) (x : F.M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric t) x
    ⟨metricRm04At (I := I) (F.S.base.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.base.metric t) x⟩

noncomputable abbrev terminalSliceCurvatureImageAt (t : ℝ) (x : F.M) :
    Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  curvatureOperatorImageAt (I := I) (F.S.base.metric t) x
    ⟨metricRm04At (I := I) (F.S.base.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.base.metric t) x⟩

noncomputable def TerminalSliceCurvatureOperatorContinuousWithinAt : Prop :=
  ∀ x : F.M, ContinuousWithinAt (fun t : ℝ => terminalSliceCurvatureOperatorAt F t x) (Iio 0) 0

noncomputable def TerminalCurvatureKernelMonotoneAtTerminal : Prop :=
  ∀ t < (0 : ℝ), ∀ x : F.M,
    (terminalSliceCurvatureOperatorAt F 0 x).ker ≤ (terminalSliceCurvatureOperatorAt F t x).ker

omit [I.Boundaryless] in
theorem terminalSliceCurvatureOperatorAt_congr {t t' : ℝ}
    (h : F.S.base.metric t = F.S.base.metric t') (x : F.M) :
    terminalSliceCurvatureOperatorAt F t x = terminalSliceCurvatureOperatorAt F t' x := by
  exact congrArg (fun g : SmoothRiemannianMetric I F.M =>
    curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04At (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩) h

omit [I.Boundaryless] in
theorem terminalSliceCurvatureOperatorContinuousWithinAt_of_metric_eq
    (h : ∀ t < (0 : ℝ), F.S.base.metric t = F.S.base.metric 0) :
    TerminalSliceCurvatureOperatorContinuousWithinAt F := by
  intro x
  refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact terminalSliceCurvatureOperatorAt_congr F (h t ht) x

omit [I.Boundaryless] in
theorem terminalCurvatureKernelMonotoneAtTerminal_of_metric_eq
    (h : ∀ t < (0 : ℝ), F.S.base.metric t = F.S.base.metric 0) :
    TerminalCurvatureKernelMonotoneAtTerminal F := by
  intro t ht x
  rw [terminalSliceCurvatureOperatorAt_congr F (h t ht) x]

omit [I.Boundaryless] in
theorem terminalSliceCurvatureKernel_le_of_operatorKernel_le
    (h : ∀ t < (0 : ℝ), ∀ x : F.M,
      (terminalSliceCurvatureOperatorAt F 0 x).ker ≤
        (terminalSliceCurvatureOperatorAt F t x).ker) :
    ∀ t < (0 : ℝ), ∀ x : F.M,
      curvatureOperatorKernelAt (I := I) (F.S.base.metric 0) x
          ⟨metricRm04At (I := I) (F.S.base.metric 0) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric 0) x⟩ ≤
        curvatureOperatorKernelAt (I := I) (F.S.base.metric t) x
          ⟨metricRm04At (I := I) (F.S.base.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t) x⟩ := by
  intro t ht x
  rw [← curvatureOperatorEndomorphismAt_ker (I := I) (F.S.base.metric 0) x
      ⟨metricRm04At (I := I) (F.S.base.metric 0) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.base.metric 0) x⟩,
    ← curvatureOperatorEndomorphismAt_ker (I := I) (F.S.base.metric t) x
      ⟨metricRm04At (I := I) (F.S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.base.metric t) x⟩]
  exact h t ht x

omit [I.Boundaryless] in
theorem terminalSliceCurvatureRank_eq_of_continuousWithinAt_of_forall_lt_eq_of_image_le
    (hcont : TerminalSliceCurvatureOperatorContinuousWithinAt F) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), ∀ x : F.M,
      Module.finrank ℝ (terminalSliceCurvatureImageAt F t x) = q)
    (hnest : ∀ t < (0 : ℝ), ∀ x : F.M,
      terminalSliceCurvatureImageAt F t x ≤ terminalSliceCurvatureImageAt F 0 x) (x : F.M) :
    Module.finrank ℝ (terminalSliceCurvatureImageAt F 0 x) = q :=
  LinearMap.finrank_range_eq_of_continuousWithinAt_of_forall_lt_eq_of_range_le
    (fun t : ℝ => terminalSliceCurvatureOperatorAt F t x) (hcont x)
    (fun t ht => hq t ht x) (fun t ht => hnest t ht x)

omit [I.Boundaryless] in
theorem terminalSliceCurvatureRank_eq_of_continuousWithinAt_of_forall_lt_eq_of_kernel_le
    (hcont : TerminalSliceCurvatureOperatorContinuousWithinAt F) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), ∀ x : F.M,
      Module.finrank ℝ (terminalSliceCurvatureImageAt F t x) = q)
    (hker : TerminalCurvatureKernelMonotoneAtTerminal F) (x : F.M) :
    Module.finrank ℝ (terminalSliceCurvatureImageAt F 0 x) = q :=
  LinearMap.finrank_range_eq_of_continuousWithinAt_of_forall_lt_eq_of_ker_le
    (fun t : ℝ => terminalSliceCurvatureOperatorAt F t x) (hcont x)
    (fun t ht => hq t ht x) (fun t ht => hker t ht x)

omit [I.Boundaryless] in
theorem exists_terminalSliceCurvatureRank_eq_of_continuousWithinAt_of_forall_lt_eq
    (hcont : TerminalSliceCurvatureOperatorContinuousWithinAt F) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), ∀ x : F.M,
      Module.finrank ℝ (terminalSliceCurvatureImageAt F t x) = q)
    (hkernel : TerminalCurvatureKernelMonotoneAtTerminal F) :
    ∃ q' : ℕ, ∀ x : F.M, Module.finrank ℝ (terminalSliceCurvatureImageAt F 0 x) = q' :=
  ⟨q, fun x =>
    terminalSliceCurvatureRank_eq_of_continuousWithinAt_of_forall_lt_eq_of_kernel_le
      F hcont hq hkernel x⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
