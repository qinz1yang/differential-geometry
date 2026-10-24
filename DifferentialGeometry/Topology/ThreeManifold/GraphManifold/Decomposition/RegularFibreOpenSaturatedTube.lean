import DifferentialGeometry.Topology.Manifold.FiniteInteriorCharts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
import DifferentialGeometry.Topology.Manifold.ConnectedInterior
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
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
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2
import DifferentialGeometry.Geometry.Fibration.SaturatedTube

set_option autoImplicit false

noncomputable section

open Set Metric Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration

universe u

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}

private def openSaturatedTranslation (a : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

private def openSaturatedScaledPlane (a : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    PlaneLift.{u} ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
  (uliftDiffeomorph 𝓘(ℝ, ℂ) ℂ).symm.trans
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph.trans
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
        (M₁ := EuclideanSpace ℝ (Fin 2)) (Units.mk0 r hr.ne')).toDiffeomorph.trans
          (openSaturatedTranslation a)))

private theorem openSaturatedScaledPlane_dist (a : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r) (z : PlaneLift.{u}) :
    dist (openSaturatedScaledPlane a r hr z) a = r * ‖z.down‖ := by
  change dist (r • Complex.orthonormalBasisOneI.repr z.down + a) a = _
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, Complex.orthonormalBasisOneI.repr.norm_map]

private theorem exists_openSaturatedBaseChart (F : CircleFibration C U) :
    ∃ b : F.base.Carrier,
    ∃ β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model F.base.kind)
        PlaneLift.{u} F.base.Carrier ∞,
      {z | ‖z.down‖ ≤ 3} ⊆ β.source ∧
      β.target ⊆ F.neighborhood b ∧
      β.target ⊆ (SurfaceModel.model F.base.kind).interior F.base.Carrier := by
  obtain ⟨b, hb⟩ :=
    (DifferentialGeometry.Topology.Manifold.dense_manifold_interior
      (I := SurfaceModel.model F.base.kind) (M := F.base.Carrier)).nonempty
  let c := DifferentialGeometry.Manifold.interiorChart (SurfaceModel.model F.base.kind) ∞ b
  obtain ⟨R, hR, ht, hV⟩ :=
    DifferentialGeometry.Manifold.exists_interiorChart_closedBall_subset
      (SurfaceModel.model F.base.kind) hb
      ((F.neighborhood b).isOpen.mem_nhds (F.mem_neighborhood b))
  let d := DifferentialGeometry.Topology.PartialDiffeomorph.restrict c
    (F.neighborhood b) (F.neighborhood b).isOpen
  let A := openSaturatedScaledPlane (c b) (R / 4) (by positivity)
  let β := A.toPartialDiffeomorph.trans d.symm
  refine ⟨b, β, ?_, ?_, ?_⟩
  · intro z hz
    have hdist : dist (A z) (c b) ≤ R := by
      rw [openSaturatedScaledPlane_dist]
      have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ R / 4)
      linarith
    have hball : A z ∈ closedBall (c b) R := hdist
    change z ∈ Set.univ ∧ A z ∈ c.target ∩ c.symm ⁻¹' (F.neighborhood b)
    exact ⟨mem_univ z, ht hball, hV ⟨A z, hball, rfl⟩⟩
  · intro y hy
    exact hy.1.2
  · intro y hy
    exact DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source
      (SurfaceModel.model F.base.kind) ∞ (by simp) hy.1.1

private theorem openSaturatedTube_targetInterior
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
        (PlaneLift.{u} × Circle) C.Carrier ∞)
    (hφU : φ.target ⊆ U) :
    φ.target ⊆ (U ⊓ C.interior : TopologicalSpace.Opens C.Carrier) := by
  intro y hy
  refine ⟨hφU hy, ?_⟩
  have hx := φ.toPartialEquiv.map_target hy
  have hlocal := φ.isLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model ∞ hx
  have hi := (hlocal.isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).mp
    BoundarylessManifold.isInteriorPoint
  rwa [φ.toPartialEquiv.right_inv hy] at hi

theorem openSaturatedTube_saturated (F : CircleFibration C U)
    (β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model F.base.kind)
        PlaneLift.{u} F.base.Carrier ∞)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
        (PlaneLift.{u} × Circle) C.Carrier ∞)
    (hφ : φ.source = β.source ×ˢ Set.univ)
    (hφU : φ.target ⊆ U)
    (hprojection : ∀ z t, z ∈ β.source → ∀ hu : φ (z, t) ∈ U,
      F.projection ⟨φ (z, t), hu⟩ = β z)
    (hcover : ∀ xU : U, F.projection xU ∈ β.target →
      ∃ p ∈ φ.source, φ p = xU.val) :
    φ.target = Subtype.val '' {x : U | F.projection x ∈ β.target} :=
  DifferentialGeometry.Geometry.Fibration.saturated_target_of_bundleChart
    (IP := 𝓘(ℝ, ℂ)) (IF := 𝓡 1) (IB := SurfaceModel.model F.base.kind) (IE := C.model)
    (P := PlaneLift.{u}) (F := Circle) (B := F.base.Carrier) (E := C.Carrier)
    U F.projection β φ hφ hφU hprojection hcover

private theorem openSaturatedTube_image (F : CircleFibration C U)
    (β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model F.base.kind)
        PlaneLift.{u} F.base.Carrier ∞)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
        (PlaneLift.{u} × Circle) C.Carrier ∞)
    (hφ : φ.source = β.source ×ˢ Set.univ)
    (hφU : φ.target ⊆ U)
    (hprojection : ∀ z t, z ∈ β.source → ∀ hu : φ (z, t) ∈ U,
      F.projection ⟨φ (z, t), hu⟩ = β z)
    (hsaturated : φ.target = Subtype.val '' {x : U | F.projection x ∈ β.target})
    (S : Set PlaneLift.{u}) (hS : S ⊆ β.source) :
    φ '' (S ×ˢ univ) = Subtype.val '' {x : U | F.projection x ∈ β '' S} :=
  DifferentialGeometry.Geometry.Fibration.image_of_bundleChart
    (IP := 𝓘(ℝ, ℂ)) (IF := 𝓡 1) (IB := SurfaceModel.model F.base.kind) (IE := C.model)
    (P := PlaneLift.{u}) (F := Circle) (B := F.base.Carrier) (E := C.Carrier)
    U F.projection β φ hφ hφU hprojection hsaturated S hS

theorem exists_openSaturatedRegularFibreTube (F : CircleFibration C U) :
    ∃ β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model F.base.kind)
        PlaneLift.{u} F.base.Carrier ∞,
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
        (PlaneLift.{u} × Circle) C.Carrier ∞,
      {z | ‖z.down‖ ≤ 3} ⊆ β.source ∧
      φ.source = β.source ×ˢ Set.univ ∧
      φ.target ⊆ (U ⊓ C.interior : TopologicalSpace.Opens C.Carrier) ∧
      β.target ⊆ (SurfaceModel.model F.base.kind).interior F.base.Carrier ∧
      (∀ (z : PlaneLift.{u}) (t : Circle), z ∈ β.source →
        ∃ hu : φ (z, t) ∈ U, F.projection ⟨φ (z, t), hu⟩ = β z) ∧
      φ.target = Subtype.val '' {x : U | F.projection x ∈ β.target} ∧
      φ '' {p | ‖p.1.down‖ ≤ 1} =
        Subtype.val '' {x : U | F.projection x ∈ β '' {z | ‖z.down‖ ≤ 1}} ∧
      φ '' {p | ‖p.1.down‖ < 1} =
        Subtype.val '' {x : U | F.projection x ∈ β '' {z | ‖z.down‖ < 1}} := by
  obtain ⟨b, β, hβ, hV, hI⟩ := exists_openSaturatedBaseChart F
  let V := F.neighborhood b
  have hVne : Nonempty V := ⟨⟨b, F.mem_neighborhood b⟩⟩
  let incV := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    (I := SurfaceModel.model F.base.kind) V hVne
  have hincV : incV.target = (V : Set F.base.Carrier) :=
    V.openPartialHomeomorphSubtypeCoe_target hVne
  let α := β.trans incV.symm
  have hα : α.source = β.source := by
    ext z
    change (z ∈ β.source ∧ β z ∈ incV.target) ↔ z ∈ β.source
    rw [hincV]
    exact ⟨And.left, fun hz => ⟨hz, hV (β.toPartialEquiv.map_source hz)⟩⟩
  have hαval : ∀ z, z ∈ β.source → (α z).val = β z := by
    intro z hz
    have hzV := hV (β.toPartialEquiv.map_source hz)
    exact incV.toPartialEquiv.right_inv (hincV.symm ▸ hzV)
  let W := TopologicalSpace.Opens.comap F.projection V
  have hWne : Nonempty W := ⟨(F.trivialization b).symm (⟨b, F.mem_neighborhood b⟩, 1)⟩
  have hUne : Nonempty U := ⟨(Classical.choice hWne).val⟩
  let incW := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    (I := C.model) W hWne
  let incU := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    (I := C.model) U hUne
  have hincU : incU.target = (U : Set C.Carrier) :=
    U.openPartialHomeomorphSubtypeCoe_target hUne
  let B := ((F.trivialization b).symm.toPartialDiffeomorph.trans incW).trans incU
  have hB : B.source = Set.univ := by
    ext q
    change ((q ∈ Set.univ ∧ (F.trivialization b).symm q ∈ Set.univ) ∧
      incW ((F.trivialization b).symm q) ∈ Set.univ) ↔ q ∈ Set.univ
    simp only [mem_univ, and_self]
  let T := DifferentialGeometry.Topology.PartialDiffeomorph.prod α
    (Diffeomorph.refl (𝓡 1) Circle ∞).toPartialDiffeomorph
  let φ := T.trans B
  have hφ : φ.source = β.source ×ˢ Set.univ := by
    ext p
    change (p ∈ α.source ×ˢ Set.univ ∧ T p ∈ B.source) ↔
      p ∈ β.source ×ˢ Set.univ
    rw [hα, hB]
    simp only [mem_univ, and_true]
  have hφU : φ.target ⊆ U := by
    intro y hy
    exact hincU ▸ hy.1.1
  have htarget : φ.target ⊆ (U ⊓ C.interior : TopologicalSpace.Opens C.Carrier) :=
    openSaturatedTube_targetInterior φ hφU
  have hprojection : ∀ z t, z ∈ β.source → ∀ hu : φ (z, t) ∈ U,
      F.projection ⟨φ (z, t), hu⟩ = β z := by
    intro z t hz hu
    have hproj := F.projection_trivialization b ((F.trivialization b).symm (α z, t))
    rw [Diffeomorph.apply_symm_apply, hαval z hz] at hproj
    exact hproj.symm
  have hcover : ∀ xU : U, F.projection xU ∈ β.target →
      ∃ p ∈ φ.source, φ p = xU.val := by
    intro xU hx
    let xW : W := ⟨xU, hV hx⟩
    let z := β.symm (F.projection xU)
    have hz : z ∈ β.source := β.map_target hx
    have he : α z = (F.trivialization b xW).1 := by
      apply Subtype.ext
      rw [hαval z hz]
      exact (β.right_inv (x := F.projection xU) hx).trans
        (F.projection_trivialization b xW).symm
    have hpoint : φ (z, (F.trivialization b xW).2) = xU.val := by
      change (((F.trivialization b).symm (α z, (F.trivialization b xW).2)).val).val = _
      rw [he, Prod.mk.eta, Diffeomorph.symm_apply_apply]
    exact ⟨(z, (F.trivialization b xW).2), hφ.symm ▸ ⟨hz, mem_univ _⟩, hpoint⟩
  have hsaturated : φ.target = Subtype.val '' {x : U | F.projection x ∈ β.target} :=
    openSaturatedTube_saturated F β φ hφ hφU hprojection hcover
  refine ⟨β, φ, hβ, hφ, htarget, hI, ?_, hsaturated, ?_, ?_⟩
  · intro z t hz
    have hp : (z, t) ∈ φ.source := hφ.symm ▸ ⟨hz, mem_univ t⟩
    have hu := hφU (φ.map_source hp)
    exact ⟨hu, hprojection z t hz hu⟩
  · have hS : {z : PlaneLift.{u} | ‖z.down‖ ≤ 1} ⊆ β.source := by
      intro z hz
      apply hβ
      change ‖z.down‖ ≤ 3
      change ‖z.down‖ ≤ 1 at hz
      exact hz.trans (by norm_num : (1 : ℝ) ≤ 3)
    have he : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} =
        {z : PlaneLift.{u} | ‖z.down‖ ≤ 1} ×ˢ univ := by
      ext p
      exact ⟨fun h => ⟨h, mem_univ _⟩, And.left⟩
    rw [he]
    exact openSaturatedTube_image F β φ hφ hφU hprojection hsaturated _ hS
  · have hS : {z : PlaneLift.{u} | ‖z.down‖ < 1} ⊆ β.source := by
      intro z hz
      apply hβ
      change ‖z.down‖ ≤ 3
      change ‖z.down‖ < 1 at hz
      exact hz.le.trans (by norm_num : (1 : ℝ) ≤ 3)
    have he : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1} =
        {z : PlaneLift.{u} | ‖z.down‖ < 1} ×ˢ univ := by
      ext p
      exact ⟨fun h => ⟨h, mem_univ _⟩, And.left⟩
    rw [he]
    exact openSaturatedTube_image F β φ hφ hφU hprojection hsaturated _ hS


theorem _root_.DifferentialGeometry.Geometry.Fibration.exists_saturated_bundleChart (F : CircleFibration C U) :
    ∃ β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model F.base.kind)
        PlaneLift.{u} F.base.Carrier ∞,
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
        (PlaneLift.{u} × Circle) C.Carrier ∞,
      {z | ‖z.down‖ ≤ 3} ⊆ β.source ∧
      φ.source = β.source ×ˢ Set.univ ∧
      φ.target ⊆ (U ⊓ C.interior : TopologicalSpace.Opens C.Carrier) ∧
      β.target ⊆ (SurfaceModel.model F.base.kind).interior F.base.Carrier ∧
      (∀ (z : PlaneLift.{u}) (t : Circle), z ∈ β.source →
        ∃ hu : φ (z, t) ∈ U, F.projection ⟨φ (z, t), hu⟩ = β z) ∧
      φ.target = Subtype.val '' {x : U | F.projection x ∈ β.target} ∧
      φ '' {p | ‖p.1.down‖ ≤ 1} =
        Subtype.val '' {x : U | F.projection x ∈ β '' {z | ‖z.down‖ ≤ 1}} ∧
      φ '' {p | ‖p.1.down‖ < 1} =
        Subtype.val '' {x : U | F.projection x ∈ β '' {z | ‖z.down‖ < 1}}  :=
  F.exists_openSaturatedRegularFibreTube

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration
