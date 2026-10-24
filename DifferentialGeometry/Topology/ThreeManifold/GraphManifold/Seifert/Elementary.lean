import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClassicalInputs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Flatten
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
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

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

structure ElementaryPresentation (W : CompactCarrier.{u}) where
  toTorus : TorusPresentation.{u} W
  kind : Fin toTorus.components.count → ℕ
  kind_mem : ∀ i, kind i ∈ ({1, 2, 3} : Finset ℕ)
  piece : ∀ i, ProductFibredPiece toTorus i (kind i)

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}}

def toRaw (E : ElementaryPresentation W) : RawGraphPresentation W :=
  E.toTorus.toRawOfProductPieces E.kind E.piece

@[simp]
theorem toRaw_toTorusPresentation (E : ElementaryPresentation W) :
    E.toRaw.toTorusPresentation = E.toTorus := rfl

theorem toRaw_fibration (E : ElementaryPresentation W) (i : Fin E.toTorus.components.count) :
    E.toRaw.fibration i = (E.piece i).fibration := rfl

@[simp]
theorem toRaw_externalCount (E : ElementaryPresentation W) :
    E.toRaw.externalCount = E.toTorus.externalCount := rfl

@[simp]
theorem toRaw_external (E : ElementaryPresentation W) : E.toRaw.external = E.toTorus.external :=
  rfl

end ElementaryPresentation

def Elementarize : Prop :=
  ∀ (W : CompactCarrier.{u}) (G : RawGraphPresentation W),
    ∃ E : ElementaryPresentation W, ∃ h : E.toTorus.externalCount = G.externalCount,
      ∃ ψ : Fin G.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus),
        ∀ i p, p ∈ halfCollarSource →
          E.toTorus.external.collar (Fin.cast h.symm i) p = G.external.collar i (ψ i p.1, p.2)

def ElementarizePiece : Prop :=
  ∀ (W : CompactCarrier.{u}) (T : TorusPresentation.{u} W) (i : Fin T.components.count),
    CircleFibration T.cutCarrier (T.components.piece i) →
      ∃ E : ElementaryPresentation (DifferentialGeometry.Topology.componentCarrier T.cutCarrier T.components i),
        ∃ h : E.toTorus.externalCount = (T.ofPiece i).externalCount,
          ∃ ψ : Fin (T.ofPiece i).externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus),
            ∀ j p, p ∈ halfCollarSource → E.toTorus.external.collar (Fin.cast h.symm j) p =
              (T.ofPiece i).external.collar j (ψ j p.1, p.2)

theorem elementarizePiece_of_elementarize (h : Elementarize.{u}) : ElementarizePiece.{u} :=
  fun _ T i F => h _ ((T.ofPiece i).withFibration fun _ => F.toComponent T.components i)

structure MobiusBase where
  surface : CompactSurface.{u}
  collar : PartialDiffeomorph circleCollarModel (SurfaceModel.model surface.kind)
    (Circle × EuclideanHalfSpace 1) surface.Carrier ∞
  source_eq : collar.source = circleCollarSource
  boundary_exhausted : (SurfaceModel.model surface.kind).boundary surface.Carrier =
    range fun t => collar (t, halfZero)
  embedding : surface.Carrier → EuclideanSpace ℝ (Fin 3)
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (SurfaceModel.model surface.kind)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ embedding
  range_embedding : range embedding = mobiusModel
  embedding_collar : ∀ t, embedding (collar (t, halfZero)) = mobiusPoint t 0

inductive ElementaryBase : Type (u + 1)
  | planar (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (P : PlanarBase.{u} k)
  | mobius (M : MobiusBase.{u})

namespace ElementaryBase

def surface : ElementaryBase.{u} → CompactSurface.{u}
  | planar _ _ P => P.surface
  | mobius M => M.surface

def boundaryCount : ElementaryBase.{u} → ℕ
  | planar k _ _ => k
  | mobius _ => 1

def collar : (P : ElementaryBase.{u}) → Fin P.boundaryCount →
    PartialDiffeomorph circleCollarModel (SurfaceModel.model P.surface.kind)
      (Circle × EuclideanHalfSpace 1) P.surface.Carrier ∞
  | planar _ _ P, j => P.collar j
  | mobius M, _ => M.collar

end ElementaryBase

structure PlanarDecomposition (B : CompactSurface.{u}) where
  cutCount : ℕ
  cut : Fin cutCount → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (SurfaceModel.model B.kind)
    (Circle × ℝ) B.Carrier ∞
  cut_source : ∀ c, (cut c).source = {p | -1 < p.2 ∧ p.2 < 1}
  cut_interior : ∀ c, (cut c).target ⊆ (SurfaceModel.model B.kind).interior B.Carrier
  cut_disjoint : Pairwise fun c d => Disjoint (cut c).target (cut d).target
  pieceCount : ℕ
  piece : Fin pieceCount → ElementaryBase.{u}
  inclusion : ∀ j, (piece j).surface.Carrier → B.Carrier
  isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding
    (SurfaceModel.model (piece j).surface.kind) (SurfaceModel.model B.kind) ∞ (inclusion j)
  covers : ⋃ j, range (inclusion j) = univ
  cutSide : Fin cutCount → Bool → Σ j, Fin (piece j).boundaryCount
  cutSide_injective : Function.Injective (Function.uncurry cutSide)
  cutSide_collar : ∀ c b, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, ∀ t s (hs : 0 ≤ s), s < 1 →
    inclusion (cutSide c b).1 ((piece (cutSide c b).1).collar (cutSide c b).2
      (t, halfSpacePoint s hs)) = cut c (σ t, if b then s else -s)
  boundary_side : ∀ j l, (∀ c b, cutSide c b ≠ ⟨j, l⟩) → ∀ t,
    (SurfaceModel.model B.kind).IsBoundaryPoint (inclusion j ((piece j).collar l (t, halfZero)))
  overlap : ∀ j j' x x', j ≠ j' → inclusion j x = inclusion j' x' →
    ∃ c t, inclusion j x = cut c (t, 0)

def CircleBundlesOverPlanarBasesStandard : Prop :=
  ∀ (C : CompactCarrier.{u}) (U : TopologicalSpace.Opens C.Carrier) (F : CircleFibration C U),
    (∀ k, k ∈ ({1, 2, 3} : Finset ℕ) → ∀ (P : PlanarBase.{u} k)
      (e : F.base.Carrier ≃ₘ⟮SurfaceModel.model F.base.kind,
        SurfaceModel.model P.surface.kind⟯ P.surface.Carrier),
      ∃ Φ : U ≃ₘ⟮C.model, (SurfaceModel.model P.surface.kind).prod (𝓡 1)⟯
          P.surface.Carrier × Circle, ∀ x, (Φ x).1 = e (F.projection x)) ∧
    ∀ (M : MobiusBase.{u}) (e : F.base.Carrier ≃ₘ⟮SurfaceModel.model F.base.kind,
        SurfaceModel.model M.surface.kind⟯ M.surface.Carrier),
      ∃ Ψ : (Circle × unitInterval) × Circle → U, IsTwistedChart F (M.embedding ∘ e) Ψ

def PlanarSurfaceDecomposition : Prop :=
  ∀ B : CompactSurface.{u}, Nonempty (PlanarDecomposition B)

end DifferentialGeometry.Topology.ThreeManifold.Seifert
