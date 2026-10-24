import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BlockGeometryFlat
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsGeometry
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

set_option autoImplicit false

universe u

noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

attribute [local instance] finrank_real_complex_fact'

def pantsImage : TopologicalSpace.Opens (ℂ × Circle) :=
  ⟨{y | planarFunction 3 y.1 < 0},
    isOpen_lt ((contDiff_planarFunction 3).continuous.comp continuous_fst) continuous_const⟩

theorem mem_pantsImage {y : ℂ × Circle} : y ∈ pantsImage ↔ planarFunction 3 y.1 < 0 :=
  Iff.rfl

def PantsQuotientDiffeo : Prop :=
  Nonempty (PantsQuotient ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ pantsImage)

theorem isInteriorPoint_planarSet_iff (k : ℕ) (x : planarSet.{u} k) :
    (𝓡∂ 2).IsInteriorPoint x ↔ planarFunction k x.val.down < 0 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, planarSet_isBoundaryPoint_iff]
  exact ⟨fun h => lt_of_le_of_ne (x.2 : planarFunction k x.val.down ≤ 0) h, fun h => h.ne⟩

theorem isInteriorPoint_productSet_iff (k : ℕ) (x : productSet.{u} k) :
    (𝓡∂ 3).IsInteriorPoint x ↔ planarFunction k x.val.1.down < 0 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, productSet_isBoundaryPoint_iff]
  exact ⟨fun h => lt_of_le_of_ne (x.2 : planarFunction k x.val.1.down ≤ 0) h, fun h => h.ne⟩

def pantsCircleCarrier : CompactCarrier.{u} := productCarrier 3 (Or.inr rfl)

def pantsCirclePresentation : TorusPresentation pantsCircleCarrier.{u} :=
  productPresentation 3 (Or.inr rfl)

def pantsCirclePiece :
    ProductFibredPiece pantsCirclePresentation.{u} ⟨0, Nat.one_pos⟩ 3 :=
  productFibredPiece 3 (Or.inr rfl)

def pantsInteriorEquiv :
    pantsImage ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 1), pantsCircleCarrier.{u}.model⟯
      pantsCircleCarrier.{u}.pieceInterior ⊤ where
  toFun y := ⟨⟨(ULift.up y.1.1, y.1.2), (mem_pantsImage.1 y.2).le⟩,
    ⟨trivial, (isInteriorPoint_productSet_iff 3 ⟨(ULift.up y.1.1, y.1.2),
      (mem_pantsImage.1 y.2).le⟩).2 (mem_pantsImage.1 y.2)⟩⟩
  invFun x := ⟨(x.1.1.1.down, x.1.1.2),
    mem_pantsImage.2 ((isInteriorPoint_productSet_iff 3 x.1).1 x.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (pantsCircleCarrier.{u}.pieceInterior ⊤) _).1 ?_
    refine ((productAtlas.{u} 3).contMDiff_iff_subtype_val _).2 ?_
    exact (contMDiff_planeLift_up.comp (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
      (contMDiff_snd.comp contMDiff_subtype_val)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff pantsImage _).1 ?_
    have hval : ContMDiff pantsCircleCarrier.{u}.model (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
        (fun x : pantsCircleCarrier.{u}.Carrier =>
          @Subtype.val (PlaneLift.{u} × Circle) (· ∈ productSet.{u} 3) x) :=
      (productAtlas.{u} 3).contMDiff_subtype_val
    have hv := hval.comp (contMDiff_subtype_val (U := pantsCircleCarrier.{u}.pieceInterior ⊤))
    exact (contMDiff_planeLift_down.comp (contMDiff_fst.comp hv)).prodMk (contMDiff_snd.comp hv)

def pantsCircleInteriorDiffeo (h : PantsQuotientDiffeo) :
    pantsCircleCarrier.{u}.pieceInterior ⊤ ≃ₘ⟮pantsCircleCarrier.{u}.model, 𝓡 3⟯
      PantsQuotient :=
  pantsInteriorEquiv.symm.trans h.some.symm

def productPantsInteriorGeometry (h : PantsQuotientDiffeo) :
    pantsCircleCarrier.{u}.InteriorGeometry ⊤ :=
  interiorGeometryOfDiffeomorph pantsQuotientGeometry pantsCircleCarrier.{u} ⊤
    (pantsCircleInteriorDiffeo h)

theorem productPantsInteriorGeometry_model (h : PantsQuotientDiffeo) :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace pantsCircleCarrier.{u}.model ∞
      (M := pantsCircleCarrier.{u}.pieceInterior ⊤)
    letI := DifferentialGeometry.Manifold.interiorIsManifold pantsCircleCarrier.{u}.model ∞
      (M := pantsCircleCarrier.{u}.pieceInterior ⊤)
    (productPantsInteriorGeometry h).model = ThurstonModel.hyperbolicProduct :=
  rfl

section Piece

variable {W : CompactCarrier.{u}} {T : TorusPresentation.{u} W} {i : Fin T.components.count}
  {k : ℕ}

def ProductFibredPiece.pantsInteriorDiffeo (P : ProductFibredPiece T i k) (hk : k = 3)
    (h : PantsQuotientDiffeo) :
    T.cutCarrier.pieceInterior (T.components.piece i) ≃ₘ⟮T.cutCarrier.model, 𝓡 3⟯
      PantsQuotient := by
  subst hk
  exact (pieceInteriorCongr (P.pieceDiffeomorph pantsCirclePiece.{u})).trans
    (pantsCircleInteriorDiffeo h)

def ProductFibredPiece.pantsInteriorGeometry (P : ProductFibredPiece T i k) (hk : k = 3)
    (h : PantsQuotientDiffeo) : T.cutCarrier.InteriorGeometry (T.components.piece i) :=
  interiorGeometryOfDiffeomorph pantsQuotientGeometry _ _ (P.pantsInteriorDiffeo hk h)

theorem ProductFibredPiece.pantsInteriorGeometry_model (P : ProductFibredPiece T i k)
    (hk : k = 3) (h : PantsQuotientDiffeo) :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace T.cutCarrier.model ∞
      (M := T.cutCarrier.pieceInterior (T.components.piece i))
    letI := DifferentialGeometry.Manifold.interiorIsManifold T.cutCarrier.model ∞
      (M := T.cutCarrier.pieceInterior (T.components.piece i))
    (P.pantsInteriorGeometry hk h).model = ThurstonModel.hyperbolicProduct :=
  rfl

end Piece

def pantsBlockInteriorGeometry {W : CompactCarrier.{u}} {d : SeifertData} (B : SeifertBlock W d)
    (hk : d.k = 3) (h : PantsQuotientDiffeo) :
    B.presentation.cutCarrier.InteriorGeometry (B.presentation.components.piece (B.piece none)) :=
  B.product.pantsInteriorGeometry hk h

theorem pantsBlockInteriorGeometry_model {W : CompactCarrier.{u}} {d : SeifertData}
    (B : SeifertBlock W d) (hk : d.k = 3) (h : PantsQuotientDiffeo) :
    letI := DifferentialGeometry.Manifold.interiorChartedSpace B.presentation.cutCarrier.model ∞
      (M := B.presentation.cutCarrier.pieceInterior
        (B.presentation.components.piece (B.piece none)))
    letI := DifferentialGeometry.Manifold.interiorIsManifold B.presentation.cutCarrier.model ∞
      (M := B.presentation.cutCarrier.pieceInterior
        (B.presentation.components.piece (B.piece none)))
    (pantsBlockInteriorGeometry B hk h).model = ThurstonModel.hyperbolicProduct :=
  rfl

def FilledPantsBlockGeometry : Prop :=
  ∀ (W : CompactCarrier.{u}) (d : SeifertData) (B : SeifertBlock W d), d.k = 3 →
    0 < d.fillingCount → ∀ (hopen : 0 < d.ports) (hgood : ¬ d.IsSolidTorus), B.IsGoodBlock →
      d.openModelOf hopen hgood = .hyperbolicProduct →
        ∃ G : W.InteriorGeometry ⊤,
          letI := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞
            (M := W.pieceInterior ⊤)
          letI := DifferentialGeometry.Manifold.interiorIsManifold W.model ∞
            (M := W.pieceInterior ⊤)
          G.model = ThurstonModel.hyperbolicProduct

end DifferentialGeometry.Topology.ThreeManifold.Seifert
