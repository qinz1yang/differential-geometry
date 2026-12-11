module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.ChartComponentReconstruction
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorL2ChartComponentExt
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative




open DifferentialGeometry.Analysis.Integration.L2.Hilbert


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorSmooth_toL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (eigenvectorSmooth (I := I) (M := M) g r s i : TensorL2 r s g) =
      Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i :=
  EllipticBridge.Representation.tensorL2_eq_of_chartComponent_eq (I := I) (M := M) g r s
    (eigenvectorSmooth (I := I) (M := M) g r s i : TensorL2 r s g)
    (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
    (fun β P₀ => eigenvectorSmooth_tensorL2ChartComponent_eq
      (I := I) (M := M) g r s i β P₀)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem exists_smooth_tensorEigenvector
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    ∃ T : Integration.L2.SmoothSections.SmoothCcTensor g r s,
      (T : TensorL2 r s g) =
        Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i :=
  ⟨eigenvectorSmooth (I := I) (M := M) g r s i,
    eigenvectorSmooth_toL2 (I := I) (M := M) g r s i⟩

omit [CompleteSpace E] in
theorem eigenvectorSmooth_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        TotalSpace.mk' (TensorRSModel r s ℝ E) x
          ((eigenvectorSmooth (I := I) (M := M) g r s i).toSection x)) :=
  (eigenvectorSmooth (I := I) (M := M) g r s i).toSection.contMDiff

omit [CompleteSpace E] in
theorem eigenvectorSmooth_weak_eigen
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (S : Variational.SmoothCcTensorH1 g r s) :
    ⟪ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i,
        (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S)⟫_ℝ =
      ⟪(S.toCcTensor : TensorL2 r s g),
        (eigenvectorSmooth (I := I) (M := M) g r s i :
          TensorL2 r s g)⟫_ℝ := by
  rw [eigenvectorSmooth_toL2 (I := I) (M := M) g r s i]
  exact ChartPartial.eigenWeakEquation (I := I) (M := M) g r s i S




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative

end
