import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Splitting
import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleSimplyConnected
import DifferentialGeometry.Topology.VanKampen.Pi1FiniteConnectedSumSimplyConnected
import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
import DifferentialGeometry.Topology.ThreeManifold.PairedBallEmptySmooth
import DifferentialGeometry.Topology.ThreeManifold.PairedBallLoopRadial
import DifferentialGeometry.Topology.ThreeManifold.PairedBallLoopSmooth
import DifferentialGeometry.Topology.ThreeManifold.PairedBallQuotientSmooth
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
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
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
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

def SphereBoundsBall {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X) : Prop :=
  ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X ∞,
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ G.source ∧
      G '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = range e

protected def IsIrreducible (M : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M.Carrier,
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e → SphereBoundsBall e

def tubeMiddleSphere {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)
    (a : T.Index) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M.Carrier :=
  fun z => T.tube a (z, ⟨0, by norm_num, by norm_num⟩)

def SphereTubeExtension : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M.Carrier),
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e →
      ∃ T : SphericalTubeSystem M.toClosedOrientedManifold, Subsingleton T.Index ∧
        ∃ a : T.Index, tubeMiddleSphere T a = e

def SphereSystemCapping : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (T : SphericalTubeSystem M.toClosedOrientedManifold), Nonempty T.Index →
      ∃ (Q : ClosedOrientedManifold.{u} 3)
        (E : SphericalCutCapTransition M.toClosedOrientedManifold Q), E.tubes = T

def CapSideBallRecognition : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3) (Q : ClosedOrientedManifold.{u} 3)
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    (side : Bool), Subsingleton E.tubes.Index →
      E.cutCapVertex a false ≠ E.cutCapVertex a true →
      Nonempty ((E.capped.component (E.cutCapVertex a side)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        standardThreeSphereLift.{u}.Carrier) →
      SphereBoundsBall (tubeMiddleSphere E.tubes a)

theorem simplyConnectedSpace_standardThreeSphereLift :
    SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier := by
  have : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  exact Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace

theorem not_diffeomorph_sphereTwoTimesCircle_sphere :
    ¬ Nonempty ((sphereTwoTimesCircleLift.ulift.{0, u}).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.Carrier) := by
  rintro ⟨f⟩
  have := simplyConnectedSpace_standardThreeSphereLift.{u}
  exact not_simplyConnectedSpace_sphereTwoTimesCircleLift_ulift
    (f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance)

theorem diffeomorph_sphere_or_diffeomorph_of_mem_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : IsPrime M)
    {F : List (ConnectedClosedOrientedManifold.{u} 3)}
    (d : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum F).Carrier)
    {A : ConnectedClosedOrientedManifold.{u} 3} (hA : A ∈ F) :
    Nonempty (A.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) ∨
      Nonempty (A.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier) := by
  rcases orientedDiffeomorph_or_opposite_of_diffeomorph M (finiteConnectedSum F) d with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hA
    rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hM
      e.symm i with h | ⟨⟨f⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨f.1⟩
  · obtain ⟨g⟩ := finiteConnectedSum_opposite F
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp
      (List.mem_map_of_mem (f := ConnectedClosedOrientedManifold.opposite) hA)
    rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hM
      (e.trans g).symm i with h | ⟨⟨f⟩⟩
    · rw [hi] at h
      exact Or.inl h
    · rw [hi] at f
      exact Or.inr ⟨f.1⟩

theorem nonempty_diffeomorph_sigma_fiber {M : ConnectedClosedOrientedManifold.{u} 3}
    {W : Type u} (X : W → ConnectedClosedOrientedManifold.{u} 3)
    (D : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Σ w, (X w).Carrier)) :
    ∃ w₀ : W, (∀ w, w = w₀) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (X w₀).Carrier) := by
  have : ConnectedSpace (Σ w, (X w).Carrier) :=
    D.toHomeomorph.connectedSpace_iff.mp inferInstance
  obtain ⟨w₀, t, -, huniv⟩ :=
    Sigma.isConnected_iff.mp (isConnected_univ :
      IsConnected (univ : Set (Σ w, (X w).Carrier)))
  have hall : ∀ w, w = w₀ := by
    intro w
    obtain ⟨x⟩ := (inferInstance : Nonempty (X w).Carrier)
    have hmem : (⟨w, x⟩ : Σ w, (X w).Carrier) ∈ Sigma.mk w₀ '' t := by
      rw [← huniv]
      exact mem_univ _
    obtain ⟨y, -, hxy⟩ := hmem
    exact (Sigma.mk.inj hxy).1.symm
  have hf := isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (M := fun w => (X w).Carrier) (n := ∞) w₀
  have hbij : Function.Bijective (Sigma.mk (β := fun w => (X w).Carrier) w₀) := by
    refine ⟨sigma_mk_injective, ?_⟩
    rintro ⟨w, x⟩
    obtain rfl := hall w
    exact ⟨x, rfl⟩
  exact ⟨w₀, hall, ⟨D.trans (hf.diffeomorphOfBijective hbij).symm⟩⟩

theorem nonempty_diffeomorph_connectedSum_sphereTwoTimesCircle_of_cutCapVertex_eq
    {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hloop : E.cutCapVertex a false = E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (E.capped.component (E.cutCapVertex a false))
        sphereTwoTimesCircleLift).Carrier) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a, t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  choose C _ using fun K =>
    PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N ep ch v) := fun v => (C v).toChartedSpace
  obtain ⟨S, F, b, hb, hd', H, hfirst, hu, -, J, hJ⟩ :=
    PairedBallGluing.exists_quotient_homeomorph_loop N ep ch a hloop.symm hd
      (fun _ => boundaryAttachment) rfl
  let N' := PairedBallGluing.loopFactor N ep a
  let ep' := fun e t => (PairedBallGluing.loopFlag N ep ch a b e t).fst
  let ch' := fun e t => (PairedBallGluing.loopFlag N ep ch a b e t).snd
  choose C' _ using fun v =>
    PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd' v
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
  have : IsEmpty {e : E.tubes.Index // e ≠ a} :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  obtain ⟨Qcharts', hm', hc', hs', D', -⟩ :=
    PairedBallGluing.exists_smooth_quotient_atlas_of_isEmpty N' ep' ch' hd'
      (fun _ => boundaryAttachment) C'
  let _ := Qcharts'
  let _ := hm'
  obtain ⟨A, -, hcH, hsH, G, hG⟩ :=
    PairedBallGluing.exists_loop_smooth_atlas_of_factor_representatives N ep ch a hloop.symm
      hd S F b hb C C' H hfirst hu
  let _ := A
  have hGc : (fun q => G q) = H := funext hG
  have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamCoreInclusion N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
    simpa only [hGc] using hh
  have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (H ∘ PairedBallGluing.seamChart N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
    simpa only [hGc] using hh
  have hrad := PairedBallGluing.loop_homeomorph_radialPoint N ep ch a hloop.symm hd
    S F b hb H hfirst hu hd'
  obtain ⟨Qcharts, -, hc, hs, D, -⟩ :=
    PairedBallGluing.exists_smooth_quotient_step_atlas N ep ch hd (fun _ => boundaryAttachment) a
      N' ep' ch' hd' H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
  let _ := Qcharts
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hc
    (fun e z => hs e ⟨(z, 0), Set.mem_univ _, by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  obtain ⟨w₀, hall, ⟨K⟩⟩ :=
    nonempty_diffeomorph_sigma_fiber N' ((U.symm.trans D).trans D')
  obtain rfl := hall none
  exact ⟨K⟩

theorem diffeomorph_sphereTwoTimesCircle_of_cutCapVertex_eq_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : IsPrime M)
    {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hloop : E.cutCapVertex a false = E.cutCapVertex a true) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier) := by
  obtain ⟨d⟩ := nonempty_diffeomorph_connectedSum_sphereTwoTimesCircle_of_cutCapVertex_eq E a
    hloop
  obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := E.capped.component (E.cutCapVertex a false))
    (M' := E.capped.component (E.cutCapVertex a false))
    (N := sphereTwoTimesCircleLift) (N' := sphereTwoTimesCircleLift.ulift.{0, u})
    (ClosedOrientedManifold.OrientedDiffeomorph.refl
      (E.capped.component (E.cutCapVertex a false)).toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold)
  have hZ : sphereTwoTimesCircleLift.ulift.{0, u} ∈
      [E.capped.component (E.cutCapVertex a false), sphereTwoTimesCircleLift.ulift.{0, u}] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  rcases diffeomorph_sphere_or_diffeomorph_of_mem_of_isPrime hM (F := [_, _]) (d.trans g.1) hZ
    with h | ⟨⟨f⟩⟩
  · exact absurd h not_diffeomorph_sphereTwoTimesCircle_sphere
  · exact ⟨f.symm⟩

end DifferentialGeometry.Topology.ThreeManifold
