module

public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial
public import DifferentialGeometry.Geometry.Neck.PrecisionMonotonicity
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Gluing
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance

universe u

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}

private theorem interior_neckClosedSlab (δ R : ℝ) :
    interior {z : StaticCap.neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} =
      {z : StaticCap.neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hh := (StaticCap.neckBuffer δ).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage (continuous_subtype_val : Continuous
      (Subtype.val : StaticCap.neckBuffer δ → StaticCap.NeckCylinder)) (univ ×ˢ Icc (-R) R)
  rw [interior_prod_eq, interior_univ, interior_Icc] at hh
  have hleft : (Subtype.val : StaticCap.neckBuffer δ → StaticCap.NeckCylinder) ⁻¹' (univ ×ˢ Icc (-R) R) =
      {z : StaticCap.neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq]
  have hright : (Subtype.val : StaticCap.neckBuffer δ → StaticCap.NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : StaticCap.neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hleft ▸ hright ▸ hh.symm

omit [T2Space M] in
theorem StaticCap.NormalizedNeck.interior_image_closedSlab (N : NormalizedNeck g δ k) (R : ℝ) :
    interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R}) =
      N.chart '' {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hopen : IsOpen (range N.chart) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod])
      N.chart_smooth
  have he : _root_.Topology.IsOpenEmbedding N.chart := ⟨N.chart_smooth.isEmbedding, hopen⟩
  have hh := he.isOpenMap.preimage_interior_eq_interior_preimage N.chart.continuous
    (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})
  rw [Set.preimage_image_eq _ N.chart_smooth.isEmbedding.injective,
    interior_neckClosedSlab δ R] at hh
  rw [← hh, image_preimage_eq_of_subset]
  exact (interior_subset.trans (image_subset_range _ _))

omit [T2Space M] in
theorem StaticCap.NormalizedNeck.isConnected_interior_image_closedSlab
    (N : NormalizedNeck g δ k) {R : ℝ} (hR : 0 < R) (hfit : R < δ⁻¹ + 1) :
    IsConnected (interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})) := by
  let _ : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hslab : IsConnected (univ ×ˢ Ioo (-R) R : Set NeckCylinder) :=
    isConnected_univ.prod (isConnected_Ioo (by linarith))
  have hsub : (univ ×ˢ Ioo (-R) R : Set NeckCylinder) ⊆
      range (Subtype.val : neckBuffer δ → NeckCylinder) := by
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hc := hslab.preimage_of_isOpenMap Subtype.val_injective
    (neckBuffer δ).isOpen.isOpenMap_subtype_val hsub
  rw [N.interior_image_closedSlab R]
  have hset : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hset ▸ hc.image N.chart N.chart.continuous.continuousOn

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open Set
open scoped DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance

universe u

theorem StaticCap.NormalizedNeck.exists_compact_long_neck_footprint
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ₀ δ eps : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ₀ k) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1)
    (hprecision : δ₀ ≤ eps) (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹) :
    ∃ K : Set M,
      K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact K ∧ IsConnected K ∧ N.center ∈ K ∧
      range (N.monoDelta hδ hδ1).chart ⊆ interior K ∧
      IsCompact (riemannianClosedBallOf g N.center (2 * a / Real.sqrt N.scale)) ∧
      riemannianClosedBallOf g N.center (2 * a / Real.sqrt N.scale) ⊆ interior K ∧
      K ⊆ riemannianBallOf g N.center (4 * a / Real.sqrt N.scale) ∧
      ∀ x ∈ K, N.scale / 2 ≤ metricScalarAt g x ∧ metricScalarAt g x ≤ 2 * N.scale := by
  have hepspos : 0 < eps := N.delta_pos.trans_le hprecision
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have ha0 : 0 < a := by linarith
  have hsmall' : eps < 1 / 11 := hsmall.trans_lt (by norm_num)
  obtain ⟨nk,hmark,hmap⟩ := N.exists_spatialNeck hprecision hsmall' hk
  have hQ : 0 < metricScalarAt g N.center := N.scale_scalar ▸ N.scale_pos
  have h3 : 3 * a < eps⁻¹ := by linarith
  have hslab : (univ ×ˢ Icc (-(3*a)) (3*a) : Set NeckCylinder) ⊆
      univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨hz.1,(neg_lt_neg h3).trans_le hz.2.1,hz.2.2.trans_lt h3⟩
  let K := nk.map '' (univ ×ˢ Icc (-(3*a)) (3*a))
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hconn : IsConnected K := (isConnected_univ.prod (isConnected_Icc (by linarith : -(3*a) ≤ 3*a))).image nk.map
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  have hp : N.center ∈ K := ⟨(nk.center,0),⟨mem_univ _,by constructor <;> linarith⟩,nk.center_eq⟩
  have hopen : IsOpen (nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a))) :=
    nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      (fun z hz => nk.domain (hslab ⟨hz.1,hz.2.1.le,hz.2.2.le⟩))
  have hinter : nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a)) ⊆ interior K :=
    hopen.subset_interior_iff.mpr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hchart : range (N.monoDelta hδ hδ1).chart ⊆ interior K := by
    rintro x ⟨q,rfl⟩
    apply hinter
    refine ⟨q.val,⟨mem_univ _,?_,?_⟩,?_⟩
    · linarith [q.property.1]
    · linarith [q.property.2]
    · exact hmap (TopologicalSpace.Opens.inclusion (neckBuffer_le_of_le N.delta_pos hδ) q)
  have hball : riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale) ⊆ interior K := by
    have hcap := nk.ball_subset_image_slab (by linarith : 0 < 5*a/2)
      (by linarith : 5*a/2 < eps⁻¹)
    have hsqrt : 4/5 < Real.sqrt (1-eps) := by
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
      nlinarith [Real.sqrt_nonneg (1-eps)]
    have hr : 2*a/Real.sqrt N.scale <
        (5*a/2)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center) := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    have hxopen : x ∈ riemannianBallOf g N.center
        ((5*a/2)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr)
    obtain ⟨z,hz,rfl⟩ := hcap hxopen
    apply hinter
    exact ⟨z,⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
  have hcball : IsCompact (riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale)) :=
    hK.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist g N.center) continuous_const)
      (hball.trans interior_subset)
  have houter : K ⊆ riemannianBallOf g N.center (4*a/Real.sqrt N.scale) := by
    have hdist := nk.image_slab_subset_closedBall (by linarith : 0 ≤ 3*a) h3
    have hsqrt : Real.sqrt (1+eps) < 11/10 := by
      have hs := Real.sq_sqrt (by linarith [hepspos] : 0 ≤ 1+eps)
      nlinarith [Real.sqrt_nonneg (1+eps)]
    have hr : (3*a+6)*Real.sqrt (1+eps)/Real.sqrt (metricScalarAt g N.center) <
        4*a/Real.sqrt N.scale := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    exact (hdist hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (by positivity) (Real.sqrt_pos.mpr N.scale_pos))).mpr hr)
  have hKexact : K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by
        constructor <;> linarith [hz.2.1,hz.2.2]
      exact ⟨⟨z,hzbuf⟩,hz.2,(hmap ⟨z,hzbuf⟩).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨mem_univ _,hz⟩,hmap z⟩
  refine ⟨K,hKexact,hK,hconn,hp,hchart,hcball,hball,houter,?_⟩
  intro x hx
  have hs := nk.scalar_bounds_on_image_window (image_mono hslab hx)
  rw [← N.scale_scalar] at hs
  constructor <;> nlinarith [N.scale_pos]

end DifferentialGeometry.Geometry.Neck
