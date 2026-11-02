import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Slope
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible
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
open Set Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology ComplexConjugate

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def planarCenter (k : ℕ) (j : Fin k) : ℝ :=
  if k = 2 then 0 else if j.val = 1 then 3 / 2 else if j.val = 2 then -(3 / 2) else 0

def planarRadius {k : ℕ} (j : Fin k) : ℝ := if j.val = 0 then 3 else 1 / 2

def planarModel (k : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ 3 ∧ ∀ j : Fin k, j.val ≠ 0 → 1 / 2 ≤ ‖z - planarCenter k j‖}

def planarCircleMap (k : ℕ) (j : Fin k) (t : Circle) : ℂ :=
  planarCenter k j + planarRadius j * (if j.val = 0 then (t : ℂ) else conj (t : ℂ))

theorem planarModel_one : planarModel 1 = closedBall 0 3 := by
  ext z
  simp [planarModel]

theorem norm_planarCircleMap_sub (k : ℕ) (j : Fin k) (t : Circle) :
    ‖planarCircleMap k j t - planarCenter k j‖ = planarRadius j := by
  unfold planarCircleMap planarRadius
  rw [add_sub_cancel_left, norm_mul]
  split_ifs <;> simp

theorem planarCircleMap_mem_planarModel {k : ℕ} (hk : k ≤ 3) (j : Fin k) (t : Circle) :
    planarCircleMap k j t ∈ planarModel k := by
  have hz := norm_planarCircleMap_sub k j t
  refine ⟨?_, fun j' hj' => ?_⟩
  · have h := norm_add_le (planarCenter k j : ℂ) (planarCircleMap k j t - planarCenter k j)
    rw [add_sub_cancel, hz, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_
    interval_cases k <;> fin_cases j <;> norm_num [planarCenter, planarRadius]
  · have h := abs_norm_sub_norm_le ((planarCenter k j : ℂ) - planarCenter k j')
      ((planarCenter k j : ℂ) - planarCircleMap k j t)
    rw [sub_sub_sub_cancel_left, norm_sub_rev _ (planarCircleMap k j t), hz,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    refine le_trans ?_ h
    interval_cases k <;> fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj' | norm_num [planarCenter, planarRadius]

abbrev circleCollarModel := (𝓡 1).prod (𝓡∂ 1)

def circleCollarSource : Set (Circle × EuclideanHalfSpace 1) := {p | p.2.val 0 < 1}

structure PlanarBase (k : ℕ) where
  surface : CompactSurface.{u}
  collar : Fin k → PartialDiffeomorph circleCollarModel (SurfaceModel.model surface.kind)
    (Circle × EuclideanHalfSpace 1) surface.Carrier ∞
  source_eq : ∀ j, (collar j).source = circleCollarSource
  boundary_zero : ∀ j t,
    (SurfaceModel.model surface.kind).IsBoundaryPoint (collar j (t, halfZero))
  disjoint : Pairwise fun i j => Disjoint (collar i).target (collar j).target
  boundary_exhausted : (SurfaceModel.model surface.kind).boundary surface.Carrier =
    ⋃ j, range fun t => collar j (t, halfZero)
  embedding : surface.Carrier → ℂ
  isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (SurfaceModel.model surface.kind) 𝓘(ℝ, ℂ) ∞ embedding
  range_embedding : range embedding = planarModel k
  embedding_collar : ∀ j t, embedding (collar j (t, halfZero)) = planarCircleMap k j t

structure ProductFibredPiece {W : CompactCarrier.{u}} (T : TorusPresentation.{u} W)
    (i : Fin T.components.count) (k : ℕ) where
  base : PlanarBase.{u} k
  port : Fin k ≃ T.OwnedSide i
  trivialization : (base.surface.Carrier × Circle) ≃ₘ⟮
    (SurfaceModel.model base.surface.kind).prod (𝓡 1), T.cutCarrier.model⟯ T.components.piece i
  collar_eq : ∀ j p, p ∈ halfCollarSource →
    T.pieceCollar i (port j) p = trivialization (base.collar j (p.1.1, p.2), p.1.2)

namespace ProductFibredPiece

variable {W : CompactCarrier.{u}} {T : TorusPresentation.{u} W} {i : Fin T.components.count}
  {k : ℕ}

def fibration (P : ProductFibredPiece T i k) :
    CircleFibration T.cutCarrier (T.components.piece i) :=
  CircleFibration.ofProductDiffeomorph P.base.surface P.trivialization.symm

theorem fibration_projection_pieceCollar (P : ProductFibredPiece T i k) (j : Fin k)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    P.fibration.projection (T.pieceCollar i (P.port j) p) = P.base.collar j (p.1.1, p.2) := by
  change (P.trivialization.symm _).1 = _
  rw [P.collar_eq j p hp, Diffeomorph.symm_apply_apply]

theorem card_ownedSide (P : ProductFibredPiece T i k) : Fintype.card (T.OwnedSide i) = k := by
  rw [← Fintype.card_congr P.port, Fintype.card_fin]

end ProductFibredPiece

abbrev SolidTorusPiece {W : CompactCarrier.{u}} (T : TorusPresentation.{u} W)
    (i : Fin T.components.count) :=
  ProductFibredPiece T i 1

namespace SeifertData

abbrev fillingCount (d : SeifertData) : ℕ := d.cones.length + d.normals.length

theorem ports_add_fillingCount (d : SeifertData) : d.ports + d.fillingCount = d.k :=
  (add_assoc _ _ _).symm.trans d.ports_add_length_add_length

def fillingSlope (d : SeifertData) : Fin d.fillingCount → ℤ × ℤ :=
  Fin.append (fun c : Fin d.cones.length => ((d.cones[c].1 : ℤ), d.cones[c].2))
    (fun n : Fin d.normals.length => (1, d.normals[n]))

theorem isPrimitive_fillingSlope (d : SeifertData) (m : Fin d.fillingCount) :
    IsPrimitive (d.fillingSlope m) := by
  induction m using Fin.addCases with
  | left c =>
    rw [fillingSlope, Fin.append_left]
    exact d.gcd_eq_one_of_mem_cones _ (List.getElem_mem _)
  | right n =>
    rw [fillingSlope, Fin.append_right]
    exact Int.gcd_one_left _

theorem fillingSlope_fst_pos (d : SeifertData) (m : Fin d.fillingCount) :
    0 < (d.fillingSlope m).1 := by
  induction m using Fin.addCases with
  | left c =>
    rw [fillingSlope, Fin.append_left]
    have := d.two_le_of_mem_cones d.cones[c] (List.getElem_mem _)
    dsimp only
    omega
  | right n =>
    rw [fillingSlope, Fin.append_right]
    exact one_pos

end SeifertData

def meridianSlope : PrimitiveSlope := PrimitiveSlope.mk (1, 0) (by decide)

def fiberSlope : PrimitiveSlope := PrimitiveSlope.mk (0, 1) (by decide)

structure SeifertBlock (W : CompactCarrier.{u}) (d : SeifertData) where
  presentation : TorusPresentation.{u} W
  piece : Option (Fin d.fillingCount) ≃ Fin presentation.components.count
  product : ProductFibredPiece presentation (piece none) d.k
  solid : (m : Fin d.fillingCount) → SolidTorusPiece presentation (piece (some m))
  port : Fin d.ports ⊕ Fin d.fillingCount ≃ Fin d.k
  seam : Fin d.fillingCount ≃ Fin presentation.pairing.count
  free : Fin d.ports ≃ Fin presentation.externalCount
  free_port : ∀ r, (product.port (port (.inl r))).val = .inr (.inr (free r))
  filled_port : ∀ m, (product.port (port (.inr m))).val = .inr (.inl (seam m))
  solid_port : ∀ m, ((solid m).port 0).val = .inl (seam m)
  slope : ∀ m, torusUnit (presentation.pairing.matching (seam m)) • meridianSlope =
    PrimitiveSlope.mk (d.fillingSlope m) (d.isPrimitive_fillingSlope m)

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : SeifertData}

theorem components_count (B : SeifertBlock W d) :
    B.presentation.components.count = d.fillingCount + 1 := by
  rw [← Fintype.card_fin B.presentation.components.count, ← Fintype.card_congr B.piece,
    Fintype.card_option, Fintype.card_fin]

theorem pairing_count (B : SeifertBlock W d) :
    B.presentation.pairing.count = d.fillingCount :=
  (Fin.equiv_iff_eq.mp ⟨B.seam⟩).symm

theorem externalCount_eq (B : SeifertBlock W d) : B.presentation.externalCount = d.ports :=
  (Fin.equiv_iff_eq.mp ⟨B.free⟩).symm

theorem torusMatrix_meridian (B : SeifertBlock W d) (m : Fin d.fillingCount) :
    (torusMatrix (B.presentation.pairing.matching (B.seam m)) 0 0,
        torusMatrix (B.presentation.pairing.matching (B.seam m)) 1 0) = d.fillingSlope m ∨
      (torusMatrix (B.presentation.pairing.matching (B.seam m)) 0 0,
        torusMatrix (B.presentation.pairing.matching (B.seam m)) 1 0) = -d.fillingSlope m := by
  have h := B.slope m
  rw [meridianSlope, PrimitiveSlope.smul_mk, PrimitiveSlope.mk_eq_mk_iff] at h
  simp only [smulVec, val_torusUnit, mul_one, mul_zero, add_zero] at h
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem delta_fiberSlope (B : SeifertBlock W d) (m : Fin d.fillingCount) :
    PrimitiveSlope.delta (torusUnit (B.presentation.pairing.matching (B.seam m)) • meridianSlope)
      fiberSlope = (d.fillingSlope m).1.natAbs := by
  rw [B.slope m, fiberSlope, PrimitiveSlope.delta_mk]
  simp [slopeDet]

def IsGoodBlock (B : SeifertBlock W d) : Prop := B.presentation.external.incompressible

theorem isGoodBlock_iff (B : SeifertBlock W d) : B.IsGoodBlock ↔ ∀ r x, Function.Injective
    (FundamentalGroup.map (B.presentation.external.boundaryMap (B.free r)) x) := by
  refine ⟨fun h r => h (B.free r), fun h e => ?_⟩
  have := h (B.free.symm e)
  rwa [Equiv.apply_symm_apply] at this

theorem isGoodBlock_of_ports_eq_zero (B : SeifertBlock W d) (h : d.ports = 0) :
    B.IsGoodBlock := by
  intro e
  exact absurd (B.free.symm e).isLt (by omega)

end SeifertBlock

def t2IntervalData : SeifertData :=
  ⟨2, 2, [], [], by norm_num, by norm_num, by decide, by decide, rfl⟩

def twistedIBundleData : SeifertData :=
  ⟨3, 1, [(2, 1), (2, -1)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

theorem twistedIBundleData_eq_retwist : twistedIBundleData = SeifertData.retwist
    ⟨3, 1, [(2, 1), (2, 1)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩ ![0, 1] := by
  simp [twistedIBundleData, SeifertData.retwist, List.ofFn_succ]

abbrev T2Interval (W : CompactCarrier.{u}) := SeifertBlock W t2IntervalData

abbrev TwistedIBundle (W : CompactCarrier.{u}) := SeifertBlock W twistedIBundleData

theorem not_isSolidTorus_t2IntervalData : ¬ t2IntervalData.IsSolidTorus := by
  simp [SeifertData.IsSolidTorus, t2IntervalData]

theorem not_isSolidTorus_twistedIBundleData : ¬ twistedIBundleData.IsSolidTorus := by
  simp [SeifertData.IsSolidTorus, twistedIBundleData]

theorem openModelOf_t2IntervalData :
    t2IntervalData.openModelOf (by decide) not_isSolidTorus_t2IntervalData = .euclidean :=
  (SeifertData.openModelOf_eq_euclidean_iff _ _ _).2 (Or.inl ⟨rfl, rfl⟩)

theorem openModelOf_twistedIBundleData :
    twistedIBundleData.openModelOf (by decide) not_isSolidTorus_twistedIBundleData =
      .euclidean :=
  (SeifertData.openModelOf_eq_euclidean_iff _ _ _).2 (Or.inr ⟨rfl, rfl⟩)

def SphereBoundsBallIn (W : CompactCarrier.{u})
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.Carrier) : Prop :=
  ∃ G : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞,
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ G.source ∧
      G '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = range e

def IsIrreducibleCarrier (W : CompactCarrier.{u}) : Prop :=
  ∀ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.Carrier,
    Manifold.IsSmoothEmbedding (𝓡 2) W.model ∞ e → range e ⊆ W.interior →
      SphereBoundsBallIn W e

theorem isIrreducibleCarrier_carrier_iff (P : ConnectedClosedOrientedManifold.{u} 3) :
    IsIrreducibleCarrier (NoCuts.carrier P) ↔ ThreeManifold.IsIrreducible P :=
  ⟨fun h e he => h e he fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun h e he _ => h e he⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert
