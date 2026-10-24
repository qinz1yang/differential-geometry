import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarBundlePieces
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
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
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

section MobiusAtlas

private theorem mobius_collar_mem_source (M : MobiusBase.{u}) (t : Circle) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s < 1) : (t, halfSpacePoint s hs) ∈ M.collar.source := by
  rw [M.source_eq]
  exact hs1

private theorem mobius_isInteriorPoint_collar (M : MobiusBase.{u}) (t : Circle) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    (SurfaceModel.model M.surface.kind).IsInteriorPoint (M.collar (t, halfSpacePoint s hs.le)) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : M.collar (t, halfSpacePoint s hs.le) ∈
      (SurfaceModel.model M.surface.kind).boundary M.surface.Carrier := hb
  rw [M.boundary_exhausted] at hb'
  obtain ⟨t', hj⟩ := hb'
  have h := M.collar.toOpenPartialHomeomorph.injOn
    (mobius_collar_mem_source M t' le_rfl one_pos) (mobius_collar_mem_source M t hs.le hs1) hj
  have h2 := congrArg (fun p : Circle × EuclideanHalfSpace 1 => p.2.val 0) h
  change (0 : ℝ) = s at h2
  linarith

variable {B : CompactSurface.{u}} (M : MobiusBase.{u})
  {ι : M.surface.Carrier → B.Carrier}
  (hι : Manifold.IsSmoothEmbedding (SurfaceModel.model M.surface.kind)
    (SurfaceModel.model B.kind) ∞ ι)
  (c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (SurfaceModel.model B.kind)
    (Circle × ℝ) B.Carrier ∞)
  (hc : c.source = {p | -1 < p.2 ∧ p.2 < 1}) (b : Bool)
  (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
  (hcol : ∀ t s (hs : 0 ≤ s), s < 1 →
    ι (M.collar (t, halfSpacePoint s hs)) = c (σ t, if b then s else -s))
  (hint : ∀ q, (SurfaceModel.model B.kind).IsInteriorPoint (ι q))

include hcol in
theorem mobius_zero_eq (t : Circle) : ι (M.collar (t, halfZero)) = c (σ t, 0) := by
  have h := hcol t 0 le_rfl one_pos
  have h0 : (if b then (0 : ℝ) else -0) = 0 := by cases b <;> simp
  rw [h0] at h
  exact h

include hι in
private theorem isClosed_range_mobius : IsClosed (range ι) :=
  (isCompact_range hι.contMDiff.continuous).isClosed

include hι hint in
private theorem interior_range_mobius_of_isInteriorPoint {q : M.surface.Carrier}
    (hq : (SurfaceModel.model M.surface.kind).IsInteriorPoint q) : ι q ∈ interior (range ι) :=
  mem_interior_range_of_isInteriorPoint hι hq (hint q)

include hι hc hcol hint in
private theorem closure_interior_range_mobius : closure (interior (range ι)) = range ι := by
  refine subset_antisymm (closure_minimal interior_subset (isClosed_range_mobius M hι)) ?_
  rintro _ ⟨q, rfl⟩
  rcases (SurfaceModel.model M.surface.kind).isInteriorPoint_or_isBoundaryPoint q with hq | hq
  · exact subset_closure (interior_range_mobius_of_isInteriorPoint M hι hint hq)
  have hq' : q ∈ (SurfaceModel.model M.surface.kind).boundary M.surface.Carrier := hq
  rw [M.boundary_exhausted] at hq'
  obtain ⟨t, rfl⟩ := hq'
  let g : ℝ → B.Carrier := fun s => c (σ t, if b then s else -s)
  have hg : ContinuousAt g 0 := by
    have hpath : Continuous (fun s : ℝ => ((σ t, if b then s else -s) : Circle × ℝ)) := by
      cases b
      · exact continuous_const.prodMk continuous_neg
      · exact continuous_const.prodMk continuous_id
    have h0 : ((σ t, if b then (0 : ℝ) else -0) : Circle × ℝ) ∈ c.source := by
      rw [hc]
      cases b <;> norm_num
    have hcont : ContinuousAt c ((σ t, if b then (0 : ℝ) else -0) : Circle × ℝ) :=
      c.toOpenPartialHomeomorph.continuousOn.continuousAt (c.open_source.mem_nhds h0)
    exact ContinuousAt.comp (g := c)
      (f := fun s : ℝ => ((σ t, if b then s else -s) : Circle × ℝ)) (x := 0) hcont
      hpath.continuousAt
  have hg0 : g 0 = ι (M.collar (t, halfZero)) := by
    rw [mobius_zero_eq M c b σ hcol]
    change c (σ t, if b then (0 : ℝ) else -0) = _
    cases b <;> simp
  change ι (M.collar (t, halfZero)) ∈ _
  rw [← hg0]
  refine mem_closure_of_tendsto (f := g) (b := 𝓝[>] (0 : ℝ))
    (hg.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have h := hcol t s hs.1.le hs.2
  change c (σ t, if b then s else -s) ∈ interior (range ι)
  rw [← h]
  exact interior_range_mobius_of_isInteriorPoint M hι hint
    (mobius_isInteriorPoint_collar M t hs.1 hs.2)

include hι hcol hint in
private theorem frontier_range_mobius_subset :
    frontier (range ι) ⊆ range (fun θ : Circle => c (θ, 0)) := by
  intro x hx
  have hxK : x ∈ range ι := (isClosed_range_mobius M hι).frontier_subset hx
  obtain ⟨q, rfl⟩ := hxK
  rcases (SurfaceModel.model M.surface.kind).isInteriorPoint_or_isBoundaryPoint q with hq | hq
  · exact absurd (interior_range_mobius_of_isInteriorPoint M hι hint hq) hx.2
  have hq' : q ∈ (SurfaceModel.model M.surface.kind).boundary M.surface.Carrier := hq
  rw [M.boundary_exhausted] at hq'
  obtain ⟨t, rfl⟩ := hq'
  exact ⟨σ t, (mobius_zero_eq M c b σ hcol t).symm⟩

include hι hc hcol hint in
theorem nonempty_mobiusAtlas :
    Nonempty (SmoothBoundaryAtlas (SurfaceModel.model B.kind) 2 (range ι)) :=
  exists_smoothBoundaryAtlas_of_collars (fun _ : Unit => c) (fun _ q => by rw [hc]; norm_num)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (closure_interior_range_mobius M hι c hc b σ hcol hint)
    (fun x hx => mem_iUnion.mpr ⟨(), frontier_range_mobius_subset M hι c b σ hcol hint hx⟩)
    (fun x hx => by
      obtain ⟨q, rfl⟩ := interior_subset hx
      exact hint q)

include hι hc hcol in
theorem exists_side_mobius :
    ∃ r > (0 : ℝ), ∀ θ s, |s| < r → c (θ, s) ∈ range ι → 0 ≤ (if b then s else -s) := by
  obtain ⟨V, hVo, hV⟩ := hι.isEmbedding.isOpen_iff.mp M.collar.open_target
  have hzero : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ c.source ∩ c ⁻¹' V := by
    rintro ⟨θ, s⟩ ⟨-, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    refine ⟨by rw [hc]; norm_num, ?_⟩
    have h := mobius_zero_eq M c b σ hcol (σ.symm θ)
    rw [Diffeomorph.apply_symm_apply] at h
    change c (θ, 0) ∈ V
    rw [← h]
    change M.collar _ ∈ ι ⁻¹' V
    rw [hV]
    exact M.collar.map_source (mobius_collar_mem_source M _ le_rfl one_pos)
  obtain ⟨u, v, -, hvo, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton
    (c.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage c.open_source hVo) hzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hvo 0 (h0v rfl)
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  rintro θ s hs ⟨q, hq⟩
  have hsv : s ∈ v := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hs.trans_le (min_le_left _ _))
  have hθs : (θ, s) ∈ c.source ∩ c ⁻¹' V := huv ⟨hu (mem_univ θ), hsv⟩
  have hqV : q ∈ M.collar.target := by
    rw [← hV]
    change ι q ∈ V
    rw [hq]
    exact hθs.2
  obtain ⟨⟨t', h⟩, hp, hpq⟩ : ∃ p ∈ M.collar.source, M.collar p = q :=
    ⟨_, M.collar.toOpenPartialHomeomorph.map_target hqV,
      M.collar.toOpenPartialHomeomorph.right_inv hqV⟩
  have hp1 : h.val 0 < 1 := by
    rw [M.source_eq] at hp
    exact hp
  have h1 := hcol t' (h.val 0) h.2 hp1
  rw [halfPoint_coord_eq, hpq, hq] at h1
  have hsrc : (σ t', if b then h.val 0 else -h.val 0) ∈ c.source := by
    rw [hc]
    have h0 : 0 ≤ h.val 0 := h.2
    cases b
    · exact ⟨neg_lt_neg hp1, lt_of_le_of_lt (neg_nonpos.mpr h0) one_pos⟩
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr one_pos) h0, hp1⟩
  have h2 := congrArg Prod.snd (c.toOpenPartialHomeomorph.injOn hθs.1 hsrc h1)
  change s = if b then h.val 0 else -h.val 0 at h2
  have h0 : 0 ≤ h.val 0 := h.2
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    rw [h2, neg_neg]
    exact h0
  · simp only [↓reduceIte] at h2 ⊢
    rw [h2]
    exact h0

include hι hcol in
theorem mem_zero_mobius_iff (q : M.surface.Carrier) :
    ι q ∈ range (fun θ : Circle => c (θ, 0)) ↔ q ∈ range (fun t => M.collar (t, halfZero)) := by
  constructor
  · rintro ⟨θ, hθ⟩
    have h := mobius_zero_eq M c b σ hcol (σ.symm θ)
    rw [Diffeomorph.apply_symm_apply] at h
    exact ⟨σ.symm θ, hι.isEmbedding.injective (h.trans hθ)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨σ t, (mobius_zero_eq M c b σ hcol t).symm⟩

end MobiusAtlas

section MobiusDiffeo

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier} (F : CircleFibration C U)
  (M : MobiusBase.{u}) {ι : M.surface.Carrier → F.base.Carrier}
  (hι : Manifold.IsSmoothEmbedding (SurfaceModel.model M.surface.kind)
    (SurfaceModel.model F.base.kind) ∞ ι)
  (A : SmoothBoundaryAtlas (SurfaceModel.model F.base.kind) 2 (range ι)) (hK : IsClosed (range ι))

include hι in
theorem connectedSpace_range_mobius : ConnectedSpace (range ι) :=
  Subtype.connectedSpace (isConnected_range hι.contMDiff.continuous)

def mobiusDiffeo :
    letI := connectedSpace_range_mobius F M hι
    M.surface.Carrier ≃ₘ⟮SurfaceModel.model M.surface.kind,
      SurfaceModel.model (CircleFibration.restrictBase F A hK).kind⟯
      (CircleFibration.restrictBase F A hK).Carrier :=
  letI := connectedSpace_range_mobius F M hι
  { toEquiv := hι.isEmbedding.toHomeomorph.toEquiv
    contMDiff_toFun := by
      let _ := A.toChartedSpace
      exact (A.contMDiff_iff_subtype_val (fun q => hι.isEmbedding.toHomeomorph q)).mpr
        hι.contMDiff
    contMDiff_invFun := by
      let _ := A.toChartedSpace
      have h : ContMDiff (𝓡∂ 2) (SurfaceModel.model M.surface.kind) ∞
          (fun y : range ι => hι.isEmbedding.toHomeomorph.symm y) := by
        apply (ContMDiff.iff_comp_isImmersion hι.isImmersion).mpr
        refine ⟨hι.isEmbedding.toHomeomorph.symm.continuous, ?_⟩
        refine A.contMDiff_subtype_val.congr fun y => ?_
        exact congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply y)
      exact h }

theorem mobiusDiffeo_apply_val (q : M.surface.Carrier) :
    letI := connectedSpace_range_mobius F M hι
    Subtype.val (p := fun x => x ∈ range ι) (mobiusDiffeo F M hι A hK q) = ι q := rfl

end MobiusDiffeo

end DifferentialGeometry.Topology.ThreeManifold.Seifert
