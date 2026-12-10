module

public import DifferentialGeometry.Geometry.Connection.HomBundle.General
public import DifferentialGeometry.Geometry.Connection.Trivial

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

noncomputable def dual (cov : CovariantDerivative I F V) :
    CovariantDerivative I (F →L[ℝ] ℝ) (fun x : M => V x →L[ℝ] ℝ) :=
  DifferentialGeometry.Geometry.Connection.HomBundle.General.homBundleCovariantDerivativeGen
    I M F V ℝ (Bundle.Trivial M ℝ) cov (trivial I M ℝ)

omit [CompleteSpace E] [SigmaCompactSpace M] [CompleteSpace F] in
theorem dual_apply
    (cov : CovariantDerivative I F V)
    (theta : Cₛ^∞⟮I; F →L[ℝ] ℝ, (fun x : M => V x →L[ℝ] ℝ)⟯)
    (Y : Cₛ^∞⟮I; F, V⟯) (x : M) (v : TangentSpace I x) :
    (dual cov theta x v) (Y x) =
      mvfderiv (I := I) (fun y => theta y (Y y)) x v - theta x (cov Y x v) := by
  change (DifferentialGeometry.Geometry.Connection.HomBundle.General.homBundleCovariantDerivativeGen
    I M F V ℝ (Bundle.Trivial M ℝ) cov (trivial I M ℝ)
    theta x v) (Y x) = _
  rw [DifferentialGeometry.Geometry.Connection.HomBundle.General.homBundleCovariantDerivativeGen_apply
    I M F V ℝ (Bundle.Trivial M ℝ) cov (trivial I M ℝ) theta Y x v]
  simp [trivial_apply]

noncomputable instance dual_contMDiff
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (dual cov) ∞ :=
  DifferentialGeometry.Geometry.Connection.HomBundle.General.homBundleCovariantDerivativeGen_contMDiff
    I M F V ℝ (Bundle.Trivial M ℝ) cov (trivial I M ℝ)

end CovariantDerivative
