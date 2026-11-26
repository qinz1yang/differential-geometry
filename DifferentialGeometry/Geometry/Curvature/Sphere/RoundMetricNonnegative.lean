module

public import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
public import DifferentialGeometry.Geometry.Curvature.SectionalBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold Topology ContDiff RealInnerProductSpace

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem metricRm04At_round_nonneg
    (x : Metric.sphere (0 : E) 1) (b : Fin 4 → TangentSpace (𝓡 n) x) (h03 : b 0 = b 3)
    (h12 : b 1 = b 2) : 0 ≤ metricRm04At (roundMetric (E := E) (n := n)) x b := by
  have hconst : HasConstantSectionalCurvature (roundMetric (E := E) (n := n)) 1 :=
    (hasConstantSectionalCurvature_iff (roundMetric (E := E) (n := n)) 1).mpr
      (fun x X Y => by
        rw [one_mul]
        exact roundMetric_sec_value x X Y)
  have hbound : SectionalBoundedBelow (roundMetric (E := E) (n := n)) 0 := by
    simpa only [min_eq_right zero_le_one] using
      sectionalBoundedBelow_of_hasConstantSectionalCurvature
        (g := roundMetric (E := E) (n := n)) (κ := 1) hconst
  have hb : b = vec4 (b 0) (b 1) (b 2) (b 3) := by
    ext k
    fin_cases k <;> rfl
  rw [hb, ← metricRm04StandardAt_apply, ← h03, ← h12]
  simpa using hbound x (b 0) (b 1)

end DifferentialGeometry.Geometry
