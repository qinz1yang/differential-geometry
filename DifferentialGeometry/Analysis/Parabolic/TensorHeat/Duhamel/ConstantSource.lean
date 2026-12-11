module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Affine
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeat.Duhamel

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def constantHeatResponse (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeH1 (Tensor.SobolevScale.TensorHs g 0 0 m) T :=
  timeH1.mk 0 (TimeSobolev.const T
    (TensorHilbert.CovariantJet.ccTensorToHs g 0 m (scalarCc g ⟨fun _ => c, contMDiff_const⟩)))

def constantHeatResponseField (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeL2 (Tensor.SobolevScale.TensorHs g 0 0 (m + 2)) T :=
  (constantHeatResponse g (m + 2) T c).toFunL2

omit [BoundarylessManifold I M] in
theorem constantHeatResponse_toFun (g : SmoothRiemannianMetric I M)
    (m T c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (constantHeatResponse g m T c).toFun t =
      t • TensorHilbert.CovariantJet.ccTensorToHs g 0 m (scalarCc g ⟨fun _ => c, contMDiff_const⟩) := by
  rw [constantHeatResponse]
  exact (timeH1.toFun_mk_const 0 _ ht).trans (zero_add _)

omit [BoundarylessManifold I M] in
theorem constantHeatResponse_trace0 (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeH1.trace0 _ T (constantHeatResponse g m T c) = 0 := rfl

omit [BoundarylessManifold I M] in
theorem constantHeatResponse_timeDeriv (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeH1.timeDeriv _ T (constantHeatResponse g m T c) =
      TimeSobolev.const T
        (TensorHilbert.CovariantJet.ccTensorToHs g 0 m (scalarCc g ⟨fun _ => c, contMDiff_const⟩)) := rfl

omit [BoundarylessManifold I M] in
theorem constantHeatResponseField_inclusion
    (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show m ≤ m + 2 by linarith)).compLpL 2 (timeMeasure T)
        (constantHeatResponseField g m T c) =
      timeH1.toTimeL2 _ T (constantHeatResponse g m T c) := by
  rw [constantHeatResponseField, constantHeatResponse,
    timeH1.compLpL_toFunL2_mk_const, map_zero, tensorHsInclusion_ccTensorToHs]
  rfl

omit [BoundarylessManifold I M] in
theorem constantHeatResponseField_laplacian
    (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeScaleLaplacian m (constantHeatResponseField g m T c) = 0 := by
  rw [timeScaleLaplacian,constantHeatResponseField, constantHeatResponse,
    timeH1.compLpL_toFunL2_mk_const, map_zero,
    tensorScaleLaplacian_ccTensorToHs_scalarCc_const, TimeSobolev.const_zero]
  exact map_zero (timeH1.toTimeL2 (Tensor.SobolevScale.TensorHs g 0 0 m) T)

omit [BoundarylessManifold I M] in
theorem constantHeatResponse_equation
    (g : SmoothRiemannianMetric I M) (m T c : ℝ) :
    timeH1.timeDeriv _ T (constantHeatResponse g m T c) =
      timeScaleLaplacian m (constantHeatResponseField g m T c) +
      TimeSobolev.const T
        (TensorHilbert.CovariantJet.ccTensorToHs g 0 m (scalarCc g ⟨fun _ => c, contMDiff_const⟩)) := by
  rw [constantHeatResponseField_laplacian, zero_add, constantHeatResponse_timeDeriv]

end DifferentialGeometry.Analysis.Parabolic.TensorHeat.Duhamel
end
