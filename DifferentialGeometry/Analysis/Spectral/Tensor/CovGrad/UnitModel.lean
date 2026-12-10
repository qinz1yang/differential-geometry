module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel.Defs

public section

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[simp] theorem unitModel_zero (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g s (0 : SmoothCcTensor g 0 s) x = 0 := by
  rw [UnitModel.unitModel, SmoothCcTensor.toSection_zero]
  rfl

@[simp] theorem unitModel_add (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S T : SmoothCcTensor g 0 s) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g s (S + T) x =
      UnitModel.unitModel (I := I) (M := M) g s S x + UnitModel.unitModel (I := I) (M := M) g s T x := by
  rw [UnitModel.unitModel, UnitModel.unitModel, UnitModel.unitModel, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, add_apply, Tensor0SSpace.toModel_add]

@[simp] theorem unitModel_neg (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g s (-S) x = -UnitModel.unitModel (I := I) (M := M) g s S x := by
  rw [UnitModel.unitModel, UnitModel.unitModel, SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg,
    Pi.neg_apply, neg_apply, Tensor0SSpace.toModel_neg]

@[simp] theorem unitModel_sub (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S T : SmoothCcTensor g 0 s) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g s (S - T) x =
      UnitModel.unitModel (I := I) (M := M) g s S x - UnitModel.unitModel (I := I) (M := M) g s T x := by
  simpa only [sub_eq_add_neg, unitModel_neg] using
    unitModel_add (I := I) (M := M) g s S (-T) x

@[simp] theorem unitModel_smul (g : SmoothRiemannianMetric I M) (s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g 0 s) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g s (c • S) x =
      c • UnitModel.unitModel (I := I) (M := M) g s S x := by
  rw [UnitModel.unitModel, UnitModel.unitModel, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
    Pi.smul_apply, smul_apply, Tensor0SSpace.toModel_smul]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad
