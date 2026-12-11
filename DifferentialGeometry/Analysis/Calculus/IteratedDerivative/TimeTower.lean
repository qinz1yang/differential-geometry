module

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Geometry.TensorField.Evaluation
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field

public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open Set DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensor_time_tower_derivWithin_Icc {r : ℕ}
    (B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    {c : ℝ} (hB : ∀ q t, t ≤ c → ∀ x : M,
      HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Iic c) t)
    {a b : ℝ} (hab : a < b) (hbc : b ≤ c)
    (q : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : M) (v : Fin r → TangentSpace I x) :
    B (q + 1) t x v = derivWithin (fun s => B q s x v) (Icc a b) t := by
  have hd := (hB q t (ht.2.trans hbc) x).mono
    (fun s hs => hs.2.trans hbc : Icc a b ⊆ Iic c)
  have hv : HasDerivWithinAt (fun s => B q s x v) (B (q + 1) t x v) (Icc a b) t :=
    (tensor0SEvalCLM (I := I) (x := x) v).hasFDerivAt.comp_hasDerivWithinAt t hd
  exact (hv.derivWithin (uniqueDiffOn_Icc hab t ht)).symm

end DifferentialGeometry.Analysis.Calculus
