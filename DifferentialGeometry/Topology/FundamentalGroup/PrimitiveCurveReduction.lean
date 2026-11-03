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
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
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
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Topology.LoopSpace.CircleDegree
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
namespace DifferentialGeometry.RicciFlow.LongTime

def coprimeNormalizer (p q a b : ℤ) (hab : a * p + b * q = 1) :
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

theorem coprimeNormalizer_apply (p q a b : ℤ) (hab : a * p + b * q = 1) :
    coprimeNormalizer p q a b hab (Multiplicative.ofAdd p, Multiplicative.ofAdd q) =
      (Multiplicative.ofAdd 1, 1) := by
  simp only [coprimeNormalizer, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, Prod.mk.injEq]
  constructor
  · apply congrArg Multiplicative.ofAdd; linear_combination hab
  · change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ℤ)
    apply congrArg Multiplicative.ofAdd
    ring

theorem primitive_of_coprime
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
    torusFundamentalGroup).trans (coprimeNormalizer _ _ a b hab), ?_⟩
  change coprimeNormalizer _ _ a b hab (torusFundamentalGroup
    (fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1))) = _
  have : v = (Multiplicative.ofAdd v.1.toAdd, Multiplicative.ofAdd v.2.toAdd) := rfl
  exact (congrArg (coprimeNormalizer _ _ a b hab) this).trans
    (coprimeNormalizer_apply _ _ a b hab)

end DifferentialGeometry.RicciFlow.LongTime
