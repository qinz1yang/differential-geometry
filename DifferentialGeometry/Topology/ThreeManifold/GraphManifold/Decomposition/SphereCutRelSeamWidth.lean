import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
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

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem isCompact_tubeDisk (ρ : ℝ) :
    IsCompact {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ ρ} := by
  have hc : IsCompact {z : PlaneLift.{u} | ‖z.down‖ ≤ ρ} := by
    have he : {z : PlaneLift.{u} | ‖z.down‖ ≤ ρ} =
        (Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.closedBall 0 ρ := by
      ext z
      rcases z with ⟨z⟩
      simp [Metric.mem_closedBall, dist_zero_right, Homeomorph.ulift]
    rw [he]
    exact (isCompact_closedBall (0 : ℂ) ρ).image Homeomorph.ulift.symm.continuous
  have he : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ ρ} =
      {z : PlaneLift.{u} | ‖z.down‖ ≤ ρ} ×ˢ univ := by
    ext p
    simp
  rw [he]
  exact hc.prod isCompact_univ

section Tubes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem isCompact_tubeImage
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) I (PlaneLift.{u} × Circle) M ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source) {ρ : ℝ} (hρ : ρ ≤ 3) :
    IsCompact (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ ρ}) :=
  (isCompact_tubeDisk ρ).image_of_continuousOn (φ.contMDiffOn.continuousOn.mono
    fun p hp => h3 (le_trans (show ‖p.1.down‖ ≤ ρ from hp) hρ))

theorem tubeImage_mono
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) I (PlaneLift.{u} × Circle) M ∞)
    {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ ρ} ⊆
      φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ ρ'} :=
  image_mono fun _ hp => le_trans (show _ ≤ ρ from hp) h

variable [T2Space M]

theorem exists_tubeImage_disjoint
    (φ φ' : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) I (PlaneLift.{u} × Circle) M ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (h3' : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ'.source)
    (hd : Disjoint (φ '' {p | ‖p.1.down‖ ≤ 1}) (φ' '' {p | ‖p.1.down‖ ≤ 1})) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧
      Disjoint (φ '' {p | ‖p.1.down‖ ≤ 1 + κ₀}) (φ' '' {p | ‖p.1.down‖ ≤ 1 + κ₀}) := by
  let T : Set (PlaneLift.{u} × Circle) := {p | ‖p.1.down‖ ≤ 2}
  have hT3 : T ⊆ {p | ‖p.1.down‖ ≤ 3} := fun p hp => le_trans (show ‖p.1.down‖ ≤ 2 from hp)
    (by norm_num)
  let f : (PlaneLift.{u} × Circle) × (PlaneLift.{u} × Circle) → M × M := fun z => (φ z.1, φ' z.2)
  have hf : ContinuousOn f (T ×ˢ T) :=
    ((φ.contMDiffOn.continuousOn.mono (hT3.trans h3)).comp continuous_fst.continuousOn
      fun z hz => hz.1).prodMk
    ((φ'.contMDiffOn.continuousOn.mono (hT3.trans h3')).comp continuous_snd.continuousOn
      fun z hz => hz.2)
  let Z := T ×ˢ T ∩ f ⁻¹' diagonal M
  have hTT : IsCompact (T ×ˢ T) := (isCompact_tubeDisk 2).prod (isCompact_tubeDisk 2)
  have hZ : IsCompact Z :=
    hTT.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hTT.isClosed isClosed_diagonal)
      inter_subset_left
  let g : (PlaneLift.{u} × Circle) × (PlaneLift.{u} × Circle) → ℝ :=
    fun z => max ‖z.1.1.down‖ ‖z.2.1.down‖
  have hg : Continuous g :=
    (continuous_norm.comp (continuous_uliftDown.comp (continuous_fst.comp continuous_fst))).max
      (continuous_norm.comp (continuous_uliftDown.comp (continuous_fst.comp continuous_snd)))
  have hmem : ∀ {κ : ℝ}, κ ≤ 1 → ∀ x, x ∈ φ '' {p | ‖p.1.down‖ ≤ 1 + κ} →
      x ∈ φ' '' {p | ‖p.1.down‖ ≤ 1 + κ} → ∃ z ∈ Z, g z ≤ 1 + κ := by
    intro κ hκ x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hp' : ‖p.1.down‖ ≤ 1 + κ := hp
    have hq' : ‖q.1.down‖ ≤ 1 + κ := hq
    refine ⟨(p, q), ⟨⟨?_, ?_⟩, ?_⟩, max_le hp' hq'⟩
    · change ‖p.1.down‖ ≤ 2
      linarith
    · change ‖q.1.down‖ ≤ 2
      linarith
    · change (φ p, φ' q) ∈ diagonal M
      rw [mem_diagonal_iff, hpx, hqx]
  rcases Z.eq_empty_or_nonempty with hZe | hZn
  · refine ⟨1, one_pos, le_rfl, disjoint_left.mpr fun x hx hx' => ?_⟩
    obtain ⟨z, hz, -⟩ := hmem le_rfl x hx hx'
    rw [hZe] at hz
    exact hz
  obtain ⟨z₀, hz₀, hmin⟩ := hZ.exists_isMinOn hZn hg.continuousOn
  have hg₀ : 1 < g z₀ := by
    by_contra hle
    push Not at hle
    obtain ⟨-, hdiag⟩ := hz₀
    have h1 : ‖z₀.1.1.down‖ ≤ 1 := le_trans (le_max_left _ _) hle
    have h2 : ‖z₀.2.1.down‖ ≤ 1 := le_trans (le_max_right _ _) hle
    have he : φ z₀.1 = φ' z₀.2 := hdiag
    exact disjoint_left.mp hd ⟨z₀.1, h1, rfl⟩ ⟨z₀.2, h2, he.symm⟩
  refine ⟨min 1 ((g z₀ - 1) / 2), lt_min one_pos (by linarith), min_le_left _ _,
    disjoint_left.mpr fun x hx hx' => ?_⟩
  obtain ⟨z, hz, hgz⟩ := hmem (min_le_left _ _) x hx hx'
  have h := hmin hz
  have hm : min 1 ((g z₀ - 1) / 2) ≤ (g z₀ - 1) / 2 := min_le_right _ _
  change g z₀ ≤ g z at h
  linarith

theorem eventually_tubeImage_pairwiseDisjoint {k : ℕ}
    (φ : Fin k → PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) I (PlaneLift.{u} × Circle) M ∞)
    (h3 : ∀ t, {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ (φ t).source)
    (hd : Pairwise fun t t' =>
      Disjoint (φ t '' {p | ‖p.1.down‖ ≤ 1}) (φ t' '' {p | ‖p.1.down‖ ≤ 1})) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), Pairwise fun t t' =>
      Disjoint (φ t '' {p | ‖p.1.down‖ ≤ 1 + κ}) (φ t' '' {p | ‖p.1.down‖ ≤ 1 + κ}) := by
  have h : ∀ t t' : Fin k, ∀ᶠ κ in 𝓝[>] (0 : ℝ), t ≠ t' →
      Disjoint (φ t '' {p | ‖p.1.down‖ ≤ 1 + κ}) (φ t' '' {p | ‖p.1.down‖ ≤ 1 + κ}) := by
    intro t t'
    by_cases htt : t = t'
    · exact Eventually.of_forall fun _ hne => (hne htt).elim
    obtain ⟨κ₀, hκ₀, -, hdisj⟩ := exists_tubeImage_disjoint (φ t) (φ t') (h3 t) (h3 t') (hd htt)
    filter_upwards [Ioo_mem_nhdsGT hκ₀] with κ hκ _
    exact hdisj.mono (tubeImage_mono (φ t) (by linarith [hκ.2]))
      (tubeImage_mono (φ t') (by linarith [hκ.2]))
  have h' := eventually_all.mpr fun t => eventually_all.mpr (h t)
  filter_upwards [h'] with κ hκ t t' htt
  exact hκ t t' htt

end Tubes

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
