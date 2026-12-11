module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

public section

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs

noncomputable section

open Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem ccToHs_injective (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    Function.Injective (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ) := by
  intro S T hST
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq S T
  let hcompact := tensorResolventL2_isCompactOperator
    (I := I) (M := M) g 0 s
  apply (tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) hcompact).repr.injective
  ext i
  have hi := congrArg (fun u => u.coeff i) hST
  simpa only [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff, Tensor.SobolevScale.tensorL2Coeff] using hi

end DifferentialGeometry.Analysis.Spectral

end
