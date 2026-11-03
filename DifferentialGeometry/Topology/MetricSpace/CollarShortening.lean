module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.MetricSpace.PathVariation

@[expose] public section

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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
