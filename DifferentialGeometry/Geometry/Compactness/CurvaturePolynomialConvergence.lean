import DifferentialGeometry.Analysis.Calculus.TimeJet.PolynomialEvolution
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood.FiniteHorn
open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open CanonicalNeighborhood

section Scalar

variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem polynomial_eval_contDiffOn {W : Set E} {v : E → σ → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun y => v y i) W) (P : MvPolynomial σ ℝ) :
    ContDiffOn ℝ ∞ (fun y => MvPolynomial.eval (v y) P) W := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contDiffOn_const (c := c))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP =>
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (hv i)

theorem mapCInfConvergence_polynomial_eval {W : Set E} (hW : IsOpen W)
    {v : ℕ → E → σ → ℝ} {v₀ : E → σ → ℝ}
    (h : ∀ i, MapCInfConvergenceOnCompacts W (fun n y => v n y i) (fun y => v₀ y i))
    (hv : ∀ n i, ContDiffOn ℝ ∞ (fun y => v n y i) W)
    (hv₀ : ∀ i, ContDiffOn ℝ ∞ (fun y => v₀ y i) W) (P : MvPolynomial σ ℝ) :
    MapCInfConvergenceOnCompacts W (fun n y => MvPolynomial.eval (v n y) P)
      (fun y => MvPolynomial.eval (v₀ y) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using (mapCInfConvergence_const (fun _ : E => c) (U := W))
  | add P Q hP hQ =>
    have hh := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 + z.2)
      (contDiff_fst.add contDiff_snd) hP hQ
      (fun n => polynomial_eval_contDiffOn (hv n) P)
      (polynomial_eval_contDiffOn hv₀ P)
      (fun n => polynomial_eval_contDiffOn (hv n) Q)
      (polynomial_eval_contDiffOn hv₀ Q)
    simpa only [map_add] using hh
  | mul_X P i hP =>
    have hh := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 * z.2)
      (contDiff_fst.mul contDiff_snd) hP (h i)
      (fun n => polynomial_eval_contDiffOn (hv n) P)
      (polynomial_eval_contDiffOn hv₀ P) (fun n => hv n i) (hv₀ i)
    simpa only [map_mul, MvPolynomial.eval_X] using hh

end Scalar

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

export DifferentialGeometry.CheegerGromovCompactness (mapCInfConvergence_chartInvGram_of_gram)

variable [T2Space M]

variable [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M]

end Geometry
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
