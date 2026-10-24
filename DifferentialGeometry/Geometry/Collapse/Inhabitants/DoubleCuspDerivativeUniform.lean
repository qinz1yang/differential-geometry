import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspInterior
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormLocalPull
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Bounds.Lattice
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

abbrev scaleChartModel := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))

def circleScale (a t : ℝ) : Circle := AnnulusStraightening.cexp (a⁻¹ * t)

theorem isLocalDiffeomorph_circleScale {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleScale a) := by
  let D := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 a⁻¹ (inv_ne_zero ha))).toDiffeomorph
  have he : AnnulusStraightening.cexp ∘ D = circleScale a := by
    funext t
    rfl
  rw [← he]
  exact isLocalDiffeomorph_comp AnnulusStraightening.isLocalDiffeomorph_cexp D.isLocalDiffeomorph

theorem mfderiv_circleScale (a t u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) t u =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp (a⁻¹ * t) (a⁻¹ * u) := by
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a⁻¹ * s) t
      (a⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id t).const_smul a⁻¹)
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp (a⁻¹ * t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp (a⁻¹ * t)) :=
    (AnnulusStraightening.contMDiff_cexp.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hc.comp t hl
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (AnnulusStraightening.cexp ∘ fun s : ℝ => a⁻¹ * s) t u = _
  rw [h.mfderiv]
  rfl

theorem standardCuspCircleMetric_inner_cexp (s u u' : ℝ) :
    standardCuspCircleMetric.inner (AnnulusStraightening.cexp s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp s u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp s u') = u * u' := by
  have h1 : AddCircle.diffeomorphCircle.symm ∘ AnnulusStraightening.cexp =
      (fun t : ℝ => (t : AddCircle (1 : ℝ))) := by
    funext t
    exact AddCircle.diffeomorphCircle.symm_apply_apply _
  have h2 (v : ℝ) : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) AddCircle.diffeomorphCircle.symm
      (AnnulusStraightening.cexp s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) AnnulusStraightening.cexp s v) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) s v := by
    rw [← h1, mfderiv_comp s (AddCircle.diffeomorphCircle.symm.contMDiff.mdifferentiableAt
      (by simp)) (AnnulusStraightening.contMDiff_cexp.mdifferentiableAt (by simp))]
    rfl
  have h3 : AddCircle.diffeomorphCircle.symm (AnnulusStraightening.cexp s) =
      (s : AddCircle (1 : ℝ)) :=
    AddCircle.diffeomorphCircle.symm_apply_apply _
  rw [standardCuspCircleMetric, Diffeomorph.pullbackMetricCross_inner, h2, h2, h3]
  exact AddCircle.flatMetric_inner_mfderiv_coe s u u'

def doubleCuspScaleChart (a : ℝ) : ℝ × (ℝ × ℝ) → ℝ × Topology.Torus :=
  Prod.map id (Prod.map (circleScale a) (circleScale a))

theorem isLocalDiffeomorph_doubleCuspScaleChart {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph scaleChartModel (𝓘(ℝ, ℝ).prod torusModel) ∞
      (doubleCuspScaleChart a) :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
    ((isLocalDiffeomorph_circleScale ha).prodMap (isLocalDiffeomorph_circleScale ha))

theorem doubleCuspRealMetric_inner_scaleChart (a : ℝ) (ha : 0 < a) (q : ℝ × (ℝ × ℝ))
    (v w : ℝ × (ℝ × ℝ)) :
    (doubleCuspRealMetric a ha).inner (doubleCuspScaleChart a q)
        (mfderiv scaleChartModel (𝓘(ℝ, ℝ).prod torusModel)
          (doubleCuspScaleChart a) q v)
        (mfderiv scaleChartModel (𝓘(ℝ, ℝ).prod torusModel)
          (doubleCuspScaleChart a) q w) =
      (DifferentialGeometry.euclideanMetric (E := ℝ)).inner q.1 v.1 w.1 +
        Real.exp (doubleCuspLogProfile q.1) ^ 2 * (v.2.1 * w.2.1 + v.2.2 * w.2.2) := by
  have hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) :=
    (isLocalDiffeomorph_circleScale ha.ne').contMDiff.mdifferentiable (by simp)
  have hd (z : ℝ × (ℝ × ℝ)) :
      mfderiv scaleChartModel (𝓘(ℝ, ℝ).prod torusModel)
        (doubleCuspScaleChart a) q z =
      (z.1, ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.1) z.2.1,
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.2) z.2.2)) := by
    rw [doubleCuspScaleChart, mfderiv_prodMap mdifferentiableAt_id
      ((hc q.2.1).prodMap (hc q.2.2)), mfderiv_prodMap (hc q.2.1) (hc q.2.2),
      mfderiv_id]
    rfl
  rw [hd v, hd w]
  erw [doubleCuspRealMetric, SmoothRiemannianMetric.warpedProduct_inner]
  erw [SmoothRiemannianMetric.prod_inner]
  change (DifferentialGeometry.euclideanMetric (E := ℝ)).inner q.1 v.1 w.1 +
      doubleCuspWarp a q.1 ^ 2 *
        (standardCuspCircleMetric.inner (circleScale a q.2.1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.1 v.2.1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.1 w.2.1) +
          standardCuspCircleMetric.inner (circleScale a q.2.2)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.2 v.2.2)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) q.2.2 w.2.2)) = _
  have hcircle (s x y : ℝ) :
      standardCuspCircleMetric.inner (circleScale a s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) s x)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleScale a) s y) =
      (a⁻¹ * x) * (a⁻¹ * y) := by
    rw [mfderiv_circleScale, mfderiv_circleScale]
    exact standardCuspCircleMetric_inner_cexp (a⁻¹ * s) (a⁻¹ * x) (a⁻¹ * y)
  rw [hcircle, hcircle, doubleCuspWarp]
  congr 1
  field_simp [ha.ne']

theorem doubleCuspScaleChart_pullback (a : ℝ) (ha : 0 < a) :
    localPullMetric (doubleCuspRealMetric a ha) (doubleCuspScaleChart a)
        (isLocalDiffeomorph_doubleCuspScaleChart ha.ne') =
      localPullMetric (doubleCuspRealMetric 1 one_pos) (doubleCuspScaleChart 1)
        (isLocalDiffeomorph_doubleCuspScaleChart one_ne_zero) := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [localPullMetric_inner, localPullMetric_inner]
  exact (doubleCuspRealMetric_inner_scaleChart a ha q v w).trans
    (doubleCuspRealMetric_inner_scaleChart 1 one_pos q v w).symm

theorem doubleCuspRealMetric_derivative_eq (a : ℝ) (ha : 0 < a) (k : ℕ)
    (q : ℝ × (ℝ × ℝ)) :
    curvatureDerivativeNorm (doubleCuspRealMetric a ha) k (doubleCuspScaleChart a q) =
      curvatureDerivativeNorm (doubleCuspRealMetric 1 one_pos) k
        (doubleCuspScaleChart 1 q) := by
  rw [← curvatureDerivativeNorm_localPullMetric _ _
      (isLocalDiffeomorph_doubleCuspScaleChart ha.ne'),
    ← curvatureDerivativeNorm_localPullMetric _ _
      (isLocalDiffeomorph_doubleCuspScaleChart one_ne_zero),
    doubleCuspScaleChart_pullback]

theorem exists_doubleCuspRealMetric_derivative_bound (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (ha : 0 < a) (k : ℕ), k ≤ K → ∀ p : ℝ × Topology.Torus,
      p.1 ∈ Icc (0 : ℝ) 240 → curvatureDerivativeNorm (doubleCuspRealMetric a ha) k p ≤ B := by
  have hS : IsCompact (Icc (0 : ℝ) 240 ×ˢ (univ : Set Topology.Torus)) :=
    isCompact_Icc.prod isCompact_univ
  have hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ p ∈ Icc (0 : ℝ) 240 ×ˢ (univ : Set Topology.Torus),
      curvatureDerivativeNorm (doubleCuspRealMetric 1 one_pos) k p ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := hS.bddAbove_image
      (continuous_curvatureDerivativeNorm (doubleCuspRealMetric 1 one_pos) k).continuousOn
    exact ⟨C, fun p hp => hC (mem_image_of_mem _ hp)⟩
  choose C hC using hbound
  refine ⟨∑ k ∈ Finset.range (K + 1), max 0 (C k),
    Finset.sum_nonneg fun k _ => le_max_left _ _, ?_⟩
  intro a ha k hk p hp
  obtain ⟨s₁, hs₁⟩ := AnnulusStraightening.cexp_surjective p.2.1
  obtain ⟨s₂, hs₂⟩ := AnnulusStraightening.cexp_surjective p.2.2
  have hq : doubleCuspScaleChart a (p.1, (a * s₁, a * s₂)) = p := by
    change (p.1, (AnnulusStraightening.cexp (a⁻¹ * (a * s₁)),
      AnnulusStraightening.cexp (a⁻¹ * (a * s₂)))) = p
    rw [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne', hs₁, hs₂]
  rw [← hq, doubleCuspRealMetric_derivative_eq]
  refine (hC k (doubleCuspScaleChart 1 (p.1, (a * s₁, a * s₂))) ⟨hp, mem_univ _⟩).trans ?_
  exact (le_max_right _ _).trans (Finset.single_le_sum (fun j _ => le_max_left 0 (C j))
    (Finset.mem_range.mpr (by omega)))

local instance doubleCuspCompact : CompactSpace (productSet.{u} 2) :=
  annulusCircleCarrier.{u}.compact

local instance doubleCuspSigma : SigmaCompactSpace (productSet.{u} 2) :=
  CompactSpace.sigmaCompact

theorem doubleCuspInteriorCoordinate_derivative
    (x : doubleCuspInteriorDomain.{u}) (v : TangentSpace (𝓡∂ 3) x) :
    mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspInteriorCoordinate.{u} x v =
      mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} x.val v := by
  change mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel)
    (doubleCuspCoordinate.{u} ∘ Subtype.val) x v = _
  rw [mfderiv_comp x (doubleCuspCoordinate_smooth.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := (𝓡∂ 3)) (n := ∞)).mdifferentiableAt (by simp))]
  change mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} x.val
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) Subtype.val x v) = _
  rw [mfderiv_subtype_val_apply]

theorem doubleCuspInterior_metric_eq (a : ℝ) (ha : 0 < a) :
    localPullMetric (doubleCuspMetric.{u} a ha)
        (Subtype.val : doubleCuspInteriorDomain.{u} → productSet.{u} 2)
        (isLocalDiffeomorph_subtype_val doubleCuspInteriorDomain.{u}) =
      localPullMetric (doubleCuspRealMetric a ha) doubleCuspInteriorCoordinate.{u}
        doubleCuspInteriorCoordinate_localDiffeomorph.{u} := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, localPullMetric_inner,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
    doubleCuspInteriorCoordinate_derivative, doubleCuspInteriorCoordinate_derivative]
  rfl

theorem doubleCuspMetric_derivative_interior (a : ℝ) (ha : 0 < a) (k : ℕ)
    (p : productSet.{u} 2) (hp : p ∈ (𝓡∂ 3).interior (productSet.{u} 2)) :
    curvatureDerivativeNorm (doubleCuspMetric.{u} a ha) k p =
      curvatureDerivativeNorm (doubleCuspRealMetric a ha) k (doubleCuspCoordinate.{u} p) := by
  let x : doubleCuspInteriorDomain.{u} := ⟨p, hp⟩
  let : SigmaCompactSpace doubleCuspInteriorDomain.{u} :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡∂ 3)
        doubleCuspInteriorDomain.{u}.isOpen)
  have h1 := curvatureDerivativeNorm_localPullMetric (doubleCuspMetric.{u} a ha)
    (Subtype.val : doubleCuspInteriorDomain.{u} → productSet.{u} 2)
    (isLocalDiffeomorph_subtype_val doubleCuspInteriorDomain.{u}) k x
  have h2 := curvatureDerivativeNorm_localPullMetric (doubleCuspRealMetric a ha)
    doubleCuspInteriorCoordinate.{u} doubleCuspInteriorCoordinate_localDiffeomorph.{u} k x
  rw [doubleCuspInterior_metric_eq] at h1
  exact h1.symm.trans h2

theorem doubleCuspCoordinate_height_mem (p : productSet.{u} 2) :
    (doubleCuspCoordinate.{u} p).1 ∈ Icc (0 : ℝ) 240 := by
  change 240 * ((torusMonodromyPolarDiffeomorph.{u} p).2 : ℝ) ∈ Icc (0 : ℝ) 240
  obtain ⟨h0, h1⟩ := (torusMonodromyPolarDiffeomorph.{u} p).2.property
  constructor <;> nlinarith

theorem exists_doubleCuspMetric_derivative_bound (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (ha : 0 < a) (k : ℕ), k ≤ K → ∀ p : productSet.{u} 2,
      curvatureDerivativeNorm (doubleCuspMetric.{u} a ha) k p ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_doubleCuspRealMetric_derivative_bound K
  refine ⟨B, hB, fun a ha k hk => ?_⟩
  have hint : (𝓡∂ 3).interior (productSet.{u} 2) ⊆
      {p | curvatureDerivativeNorm (doubleCuspMetric.{u} a ha) k p ≤ B} := by
    intro p hp
    change curvatureDerivativeNorm (doubleCuspMetric.{u} a ha) k p ≤ B
    rw [doubleCuspMetric_derivative_interior a ha k p hp]
    exact hb a ha k hk _ (doubleCuspCoordinate_height_mem p)
  have hclosed : IsClosed {p : productSet.{u} 2 |
      curvatureDerivativeNorm (doubleCuspMetric.{u} a ha) k p ≤ B} :=
    isClosed_le (continuous_curvatureDerivativeNorm _ k) continuous_const
  intro p
  exact closure_minimal hint hclosed
    (ModelWithCorners.dense_interior (𝓡∂ 3) (M := productSet.{u} 2) p)

end DifferentialGeometry.Geometry.Collapse
