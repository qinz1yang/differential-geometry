import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Topology.MetricSpace.PathVariation

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

variable {X : Type*} [PseudoMetricSpace X]

theorem eVariationOn_extend_trans_eq {x y z : X} (p : Path x y) (q : Path y z) :
    eVariationOn (p.trans q).extend (Icc (0 : ℝ) 1) =
      eVariationOn p.extend (Icc (0 : ℝ) 1) +
        eVariationOn q.extend (Icc (0 : ℝ) 1) := by
  exact Path.eVariationOn_extend_trans p q

theorem collar_excursion_length_lower {x y : X} (p : Path x y)
    {r : ℝ} (hr : 0 ≤ r) (s : unitInterval)
    (hleft : ENNReal.ofReal r ≤ edist x (p s))
    (hright : ENNReal.ofReal r ≤ edist (p s) y) :
    ENNReal.ofReal (2 * r) ≤ eVariationOn p.extend (Icc (0 : ℝ) 1) := by
  exact Path.eVariationOn_two_mul_le_of_edist_ge p hr s hleft hright

theorem exists_shorter_path_of_collar_excursion {a x y b : X}
    (prefixPath : Path a x) (excursion : Path x y) (suffix : Path y b)
    (hprefix : BoundedVariationOn prefixPath.extend (Icc (0 : ℝ) 1))
    (hsuffix : BoundedVariationOn suffix.extend (Icc (0 : ℝ) 1))
    {r D delta : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hgap : D + delta < 2 * r) (s : unitInterval)
    (hleft : ENNReal.ofReal r ≤ edist x (excursion s))
    (hright : ENNReal.ofReal r ≤ edist (excursion s) y)
    (shortcut : Path x y)
    (hshort : eVariationOn shortcut.extend (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal D)
    (hdelta : 0 ≤ delta) :
    ∃ replacement : Path a b,
      Set.range replacement ⊆ Set.range prefixPath ∪ Set.range shortcut ∪ Set.range suffix ∧
      eVariationOn replacement.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta <
        eVariationOn ((prefixPath.trans excursion).trans suffix).extend (Icc (0 : ℝ) 1) := by
  exact Path.exists_shorter_path_of_excursion prefixPath excursion suffix hprefix hsuffix
    hr hD hgap s hleft hright shortcut hshort hdelta

theorem no_collar_return_of_near_minimal {x y : X} (p : Path x y)
    {r D delta : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hdelta : 0 ≤ delta)
    (hgap : D + delta < 2 * r)
    (hminimal : ∀ q : Path x y,
      eVariationOn p.extend (Icc (0 : ℝ) 1) ≤
        eVariationOn q.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta)
    (shortcut : Path x y)
    (hshort : eVariationOn shortcut.extend (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal D) :
    ¬ ∃ s : unitInterval, ENNReal.ofReal r ≤ edist x (p s) ∧
      ENNReal.ofReal r ≤ edist (p s) y := by
  exact DifferentialGeometry.Topology.no_return_of_near_minimal_path p hr hD hdelta hgap
    hminimal shortcut hshort

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
