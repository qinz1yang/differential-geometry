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
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.Real.Sign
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
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Topology.LoopSpace.CircleDegree
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
namespace DifferentialGeometry.RicciFlow.LongTime

def coprimeNormalizer_CPP (p q a b : ℤ) (hab : a * p + b * q = 1) :
    Multiplicative ℤ × Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative ℤ :=
  { toFun := fun z =>
      (Multiplicative.ofAdd (a * z.1.toAdd + b * z.2.toAdd),
       Multiplicative.ofAdd (- q * z.1.toAdd + p * z.2.toAdd))
    invFun := fun w =>
      (Multiplicative.ofAdd (p * w.1.toAdd - b * w.2.toAdd),
       Multiplicative.ofAdd (q * w.1.toAdd + a * w.2.toAdd))
    left_inv := by
      rintro ⟨x, y⟩
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
      simp only [toAdd_ofAdd, Prod.mk.injEq]
      constructor
      · apply congrArg Multiplicative.ofAdd
        linear_combination x * hab
      · apply congrArg Multiplicative.ofAdd
        linear_combination y * hab
    right_inv := by
      rintro ⟨u, w⟩
      obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective w
      simp only [toAdd_ofAdd, Prod.mk.injEq]
      constructor
      · apply congrArg Multiplicative.ofAdd
        linear_combination u * hab
      · apply congrArg Multiplicative.ofAdd
        linear_combination w * hab
    map_mul' := by
      rintro ⟨x, y⟩ ⟨x', y'⟩
      simp only [Prod.mk_mul_mk, toAdd_mul, toAdd_ofAdd, Prod.mk.injEq]
      constructor <;> (apply congrArg Multiplicative.ofAdd; simp only [toAdd_ofAdd]; ring) }

theorem coprimeNormalizer_CPP_apply (p q a b : ℤ) (hab : a * p + b * q = 1) :
    coprimeNormalizer_CPP p q a b hab (Multiplicative.ofAdd p, Multiplicative.ofAdd q) =
      (Multiplicative.ofAdd 1, 1) := by
  simp only [coprimeNormalizer_CPP, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, Prod.mk.injEq]
  constructor
  · apply congrArg Multiplicative.ofAdd; linear_combination hab
  · change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ℤ)
    apply congrArg Multiplicative.ofAdd
    ring

theorem primitive_of_coprime_CPP
    (hcop : ∀ γ : freeLoop DifferentialGeometry.Topology.Torus, Topology.IsEmbedding γ → ¬ γ.Nullhomotopic →
      ∀ β : Path ((1 : Circle), (1 : Circle)) (γ 0),
        IsCoprime
          (torusFundamentalGroup
            (fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1))).1.toAdd
          (torusFundamentalGroup
            (fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1))).2.toAdd) :
    ∀ γ : freeLoop DifferentialGeometry.Topology.Torus, Topology.IsEmbedding γ → ¬ γ.Nullhomotopic →
      ∃ e : FundamentalGroup DifferentialGeometry.Topology.Torus (γ 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass γ 1) = (Multiplicative.ofAdd 1, 1) := by
  intro γ hγ hn
  obtain ⟨β⟩ : Nonempty (Path ((1 : Circle), (1 : Circle)) (γ 0)) :=
    ⟨PathConnectedSpace.somePath _ _⟩
  have hc := hcop γ hγ hn β
  obtain ⟨a, b, hab⟩ := hc
  have hc := hcop γ hγ hn β
  set v := torusFundamentalGroup
    (fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1)) with hv
  refine ⟨((fundamentalGroupChangeBasepoint β).trans
    torusFundamentalGroup).trans (coprimeNormalizer_CPP _ _ a b hab), ?_⟩
  change coprimeNormalizer_CPP _ _ a b hab (torusFundamentalGroup
    (fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1))) = _
  have : v = (Multiplicative.ofAdd v.1.toAdd, Multiplicative.ofAdd v.2.toAdd) := rfl
  exact (congrArg (coprimeNormalizer_CPP _ _ a b hab) this).trans
    (coprimeNormalizer_CPP_apply _ _ a b hab)

end DifferentialGeometry.RicciFlow.LongTime
