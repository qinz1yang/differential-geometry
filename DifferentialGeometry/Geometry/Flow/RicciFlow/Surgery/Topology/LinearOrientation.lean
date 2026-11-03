module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Topology.GeneralLinearGroupConnected

@[expose] public section

noncomputable section
open Set Submodule InnerProductSpace
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology

section Pair
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

end Pair

section Triangular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

end Triangular

section PositiveLinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem positive_linear_homotopy
    (b : OrthonormalBasis (Fin 3) ℝ E) (L : E ≃L[ℝ] E)
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    ∃ H : (⟨L, L.continuous⟩ : C(E, E)).Homotopy (ContinuousMap.id E),
      (∀ t z, z ≠ 0 → H (t, z) ≠ 0) ∧
      ∃ C : ℝ, ∀ t z, ‖H (t, z)‖ ≤ C * ‖z‖ :=
  let _ := b
  DifferentialGeometry.Topology.linearEquiv_homotopic_id_of_det_pos L hpos

end PositiveLinear

end DifferentialGeometry.RicciFlow.Surgery.Topology
