module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Algebra
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Integrability

@[expose] public section

noncomputable section

open Manifold MeasureTheory Set Filter Bundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Integration.L2.SmoothSections




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section PreHilbert

variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

noncomputable instance instPreInnerProductSpaceCore :
    PreInnerProductSpace.Core ℝ (SmoothCcTensor g r s) where
  inner S T := Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun
  conj_inner_symm S T := by
    change (Pairing.tensorL2Inner (I := I) (M := M) g r s T.toFun S.toFun : ℝ) =
      Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun
    exact Pairing.tensorL2Inner_symm (I := I) (M := M) g r s T.toFun S.toFun
  re_inner_nonneg S := by
    change (0 : ℝ) ≤ Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun
    exact Pairing.tensorL2Inner_nonneg (I := I) (M := M) g r s S.toFun
  add_left S₁ S₂ T := by
    change Pairing.tensorL2Inner (I := I) (M := M) g r s (S₁ + S₂).toFun T.toFun =
      Pairing.tensorL2Inner (I := I) (M := M) g r s S₁.toFun T.toFun +
        Pairing.tensorL2Inner (I := I) (M := M) g r s S₂.toFun T.toFun
    rw [SmoothCcTensor.toFun_add]
    exact Pairing.tensorL2Inner_add_left (I := I) (M := M) g r s S₁.toFun S₂.toFun T.toFun
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) S₁ T)
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) S₂ T)
  smul_left S T c := by
    change Pairing.tensorL2Inner (I := I) (M := M) g r s (c • S).toFun T.toFun =
      c * Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun
    rw [SmoothCcTensor.toFun_smul]
    exact Pairing.tensorL2Inner_smul_left (I := I) (M := M) g r s c S.toFun T.toFun

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (SmoothCcTensor g r s) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (SmoothCcTensor g r s) :=
  InnerProductSpace.ofCore _

@[simp] theorem SmoothCcTensor.inner_def (S T : SmoothCcTensor g r s) :
    ⟪S, T⟫_ℝ = Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun := rfl

theorem SmoothCcTensor.norm_def (S : SmoothCcTensor g r s) :
    ‖S‖ = Pairing.tensorL2Norm (I := I) (M := M) g r s S.toFun := rfl

theorem tensorL2Inner_sub_left_smoothCc
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ T : SmoothCcTensor g r s) :
    Pairing.tensorL2Inner (I := I) (M := M) g r s
        (S₁.toFun - S₂.toFun) T.toFun =
      Pairing.tensorL2Inner (I := I) (M := M) g r s S₁.toFun T.toFun -
        Pairing.tensorL2Inner (I := I) (M := M) g r s S₂.toFun T.toFun := by
  rw [← SmoothCcTensor.toFun_sub]
  change ⟪S₁ - S₂, T⟫_ℝ = ⟪S₁, T⟫_ℝ - ⟪S₂, T⟫_ℝ
  exact inner_sub_left S₁ S₂ T

theorem tensorL2Inner_sub_right_smoothCc
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T₁ T₂ : SmoothCcTensor g r s) :
    Pairing.tensorL2Inner (I := I) (M := M) g r s
        S.toFun (T₁.toFun - T₂.toFun) =
      Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T₁.toFun -
        Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T₂.toFun := by
  rw [← SmoothCcTensor.toFun_sub]
  change ⟪S, T₁ - T₂⟫_ℝ = ⟪S, T₁⟫_ℝ - ⟪S, T₂⟫_ℝ
  exact inner_sub_right S T₁ T₂

end PreHilbert



end DifferentialGeometry.Analysis.Integration.L2.SmoothSections

end
