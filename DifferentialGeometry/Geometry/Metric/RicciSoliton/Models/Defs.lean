module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Sqrt
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

noncomputable def gaussianPotential : C^∞⟮𝓘(Real, E), E; Real⟯ :=
  ⟨fun x : E => ‖x‖ ^ 2 / 4,
    ((contDiff_norm_sq Real).div_const 4).contMDiff⟩

noncomputable def roundSphereShrinkerRadius (n : Nat) : Real :=
  Real.sqrt (2 * ((n : Real) - 1))

theorem roundSphereShrinkerRadius_pos {n : Nat} (hn : 2 ≤ n) :
    0 < roundSphereShrinkerRadius n := by
  rw [roundSphereShrinkerRadius, Real.sqrt_pos]
  have h : (1 : Real) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  positivity

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]
  [FiniteDimensional Real A]
variable {n : Nat} [Fact (Module.finrank Real A = n + 1)]

noncomputable def roundSphereShrinkerMetric (hn : 2 ≤ n) :
    SmoothRiemannianMetric (𝓡 n) (Metric.sphere (0 : A) 1) :=
  scaleMetric (roundSphereShrinkerRadius n ^ 2)
    (sq_pos_of_pos (roundSphereShrinkerRadius_pos hn))
    (roundMetric (E := A) (n := n))

noncomputable def roundSphereShrinkerPotential :
    C^∞⟮𝓡 n, Metric.sphere (0 : A) 1; Real⟯ :=
  ContMDiffMap.const ((n : Real) / 2)

noncomputable def roundTwoSphereShrinkerMetric :
    SmoothRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) := by
  let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  exact roundSphereShrinkerMetric
    (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)

noncomputable def roundTwoSphereShrinkerPotential :
    C^∞⟮𝓡 2, Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1; Real⟯ :=
  ContMDiffMap.const 1

noncomputable def roundThreeSphereShrinkerMetric :
    SmoothRiemannianMetric (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) := by
  let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) :=
    ⟨by simp⟩
  exact roundSphereShrinkerMetric
    (A := EuclideanSpace Real (Fin 4)) (n := 3) (by decide)

noncomputable def roundThreeSphereShrinkerPotential :
    C^∞⟮𝓡 3, Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1; Real⟯ :=
  ContMDiffMap.const (3 / 2 : Real)

noncomputable def roundThreeCylinderShrinkerMetric :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(Real, Real))
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :=
  roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := Real))

noncomputable def roundThreeCylinderShrinkerPotential :
    C^∞⟮(𝓡 2).prod 𝓘(Real, Real),
      Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real; Real⟯ :=
  roundTwoSphereShrinkerPotential.comp ContMDiffMap.fst +
    gaussianPotential.comp ContMDiffMap.snd

def roundThreeCylinderCentralSlice :
    Set (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :=
  {x | x.2 = 0}

def isGaussianGradientRicciSoliton
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (σ : Real) : Prop :=
  ∃ hσ : 0 < σ, ∃ Ψ : M ≃ₘ⟮I, 𝓘(Real, E)⟯ E, ∃ b : Real,
    Diffeomorph.pullbackMetricCross euclideanMetric Ψ =
        scaleMetric (I := I) σ hσ g ∧
      f + ContMDiffMap.const b = gaussianPotential.comp Ψ.toContMDiffMap

end DifferentialGeometry.Geometry
