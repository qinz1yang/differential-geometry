import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Tactic.NormNum
import DifferentialGeometry.Topology.GeneralLinearGroupConnected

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
