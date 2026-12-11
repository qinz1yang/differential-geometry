module

public import DifferentialGeometry.Geometry.Connection.NormalSection
public import DifferentialGeometry.Analysis.Multilinear.Composition

public section

namespace DifferentialGeometry.Geometry.Connection.TensorNabla


noncomputable section

open _root_.Bundle Set IsManifold ContinuousLinearMap Filter Function
open scoped Manifold Topology _root_.Bundle ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section TangentOneJet

variable [IsManifold I 2 M] [T2Space M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]

omit [I.Boundaryless] in
theorem exists_cov_eq_at
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (v : TangentSpace I x₀)
    (B₀ : TangentSpace I x₀ →L[Real] TangentSpace I x₀) :
    ∃ V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _),
      V x₀ = v ∧ cov (fun x => V x) x₀ = B₀ := by
  exact DifferentialGeometry.Geometry.Connection.exists_section_with_value_and_covariantDerivative
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) cov x₀ v B₀

omit [I.Boundaryless] in
theorem exists_cov_zero_at
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (v : TangentSpace I x₀) :
    ∃ V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _),
      V x₀ = v ∧ cov (fun x => V x) x₀ = 0 :=
  exists_cov_eq_at (I := I) cov x₀ v 0

omit [I.Boundaryless] in
theorem exists_cov_zero_at_apply
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (v : TangentSpace I x₀) :
    ∃ V : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _),
      V x₀ = v ∧
        ∀ W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _),
          ((cov (fun x => V x) x₀) (W x₀)) = 0 := by
  obtain ⟨V, hV, hcovV⟩ :=
    exists_cov_zero_at (I := I) cov x₀ v
  refine ⟨V, hV, ?_⟩
  intro W
  rw [hcovV]
  rfl

end TangentOneJet

end


end DifferentialGeometry.Geometry.Connection.TensorNabla
