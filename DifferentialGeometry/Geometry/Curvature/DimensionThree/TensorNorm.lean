module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry (SmoothRiemannianMetric)

universe u uE uH

def curvatureNormSq {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (x : M)
    (A : DifferentialGeometry.Geometry.Curvature.Tensor04At (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) x) : ℝ :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) g x 4 A

section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) {a : ℝ}
    (ha : ∀ i : Fin 3, |orderedSectionalCurvaturesAt (I := I) x basis A i| ≤ a) :
    Real.sqrt (normSq0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)) ≤
      2 * Real.sqrt 3 * a := by
  have hann : (0 : ℝ) ≤ a := le_trans (abs_nonneg _) (ha 0)
  have hsq : ∀ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i ^ 2 ≤ a ^ 2 := by
    intro i
    have h1 := ha i
    have h2 := abs_nonneg (orderedSectionalCurvaturesAt (I := I) x basis A i)
    nlinarith [sq_abs (orderedSectionalCurvaturesAt (I := I) x basis A i)]
  have hsum : ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i ^ 2 ≤ 3 * a ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [hsq 0, hsq 1, hsq 2]
  have hexp := normSq0S_eq_four_mul_sum_sq_orderedSectionalCurvaturesAt
    (I := I) g x basis horth A
  have hle : normSq0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x) ≤ 12 * a ^ 2 := by
    rw [hexp]
    linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq12 : (12 : ℝ) * a ^ 2 = (2 * Real.sqrt 3 * a) ^ 2 := by
    nlinarith [h3]
  calc Real.sqrt (normSq0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x))
      ≤ Real.sqrt (12 * a ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * Real.sqrt 3 * a := by
        rw [hsq12]
        exact Real.sqrt_sq (by positivity)

end

end DifferentialGeometry.Geometry.Curvature.DimensionThree
