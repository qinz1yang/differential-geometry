module

public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.RelativeBallReplacement
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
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
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreGeometry
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.SmoothUncapping
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.SlabGluing
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import DifferentialGeometry.Topology.Covering.ImmersionLift
public import DifferentialGeometry.Geometry.Neck.RelativeNeckPath
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutBandCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.SphericalCapping

open Set _root_.Metric

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.Surgery.Topology

local instance CylindricalCoreCapping.cellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance cellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem capCore_cap_and_frontier (b : T.Boundary) :
    Nonempty (CapCore (range (C.cap b))) ∧
      frontier (range (C.cap b)) = range (C.coreInclusion.comp (T.coreBoundarySphere b)) := by
  obtain ⟨B, hB, hBf⟩ := Manifold.exists_partialDiffeomorph_extension_closedCell
    (C.cap b) (C.cap_embedding b)
  have hball : B '' Metric.closedBall (0 : ThreeSpace) 1 = range (C.cap b) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.mp hz⟩, (hBf _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, mem_closedBall_zero_iff.mpr z.property, hBf z⟩
  refine ⟨⟨CapCore.ball B hB hball⟩, ?_⟩
  rw [← hball, ← B.image_frontier_of_isCompact (isCompact_closedBall _ _) hB,
    frontier_closedBall _ one_ne_zero]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    let q : Sphere 2 := ⟨z, hz⟩
    refine ⟨C.attaching b q, ?_⟩
    exact (C.boundary_eq b q).symm.trans (hBf (sphereToClosedCell q)).symm
  · rintro ⟨q, rfl⟩
    refine ⟨((C.attaching b).symm q).val, ((C.attaching b).symm q).property, ?_⟩
    exact (hBf (sphereToClosedCell ((C.attaching b).symm q))).trans
      ((C.boundary_eq b _).trans (by simp))

theorem isPoincareStandard_component_of_cylindrical_core_boundary_ranges
    (x : T.core) (U : PartialDiffeomorph Geometry.Neck.CylinderModel (𝓡 3) ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M.Carrier ∞)
    (hU : univ ×ˢ Icc (0 : ℝ) 1 ⊆ U.source)
    (hcore : U '' (univ ×ˢ Icc (0 : ℝ) 1) = Subtype.val '' connectedComponent x)
    (b₀ b₁ : T.Boundary)
    (hzero : range (fun z : Sphere 2 => U (z, 0)) = range (T.boundarySphere b₀))
    (hone : range (fun z : Sphere 2 => U (z, 1)) = range (T.boundarySphere b₁))
    (hboundary : ∀ b : T.Boundary,
      (∃ z : Sphere 2, T.coreBoundarySphere b z ∈ connectedComponent x) →
        b = b₀ ∨ b = b₁) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  have hUcore {z : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ)} (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) : U z ∈ T.core := by
    obtain ⟨w, _, hw⟩ := hcore ▸ mem_image_of_mem U hz
    exact hw ▸ w.property
  have hend (b : T.Boundary) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (he : range (fun z : Sphere 2 => U (z, t)) = range (T.boundarySphere b))
      (z : Sphere 2) :
      T.coreBoundarySphere b z ∈ connectedComponent x := by
    have hz : T.boundarySphere b z ∈ Subtype.val '' connectedComponent x := by
      rw [← hcore]
      obtain ⟨w, hw⟩ := he.symm ▸ mem_range_self z
      exact ⟨(w, t), ⟨mem_univ _, ht⟩, hw⟩
    obtain ⟨w, hw, hwz⟩ := hz
    exact (Subtype.ext hwz : w = T.coreBoundarySphere b z) ▸ hw
  have hb₀ := hend b₀ 0 (by norm_num) hzero
  have hb₁ := hend b₁ 1 (by norm_num) hone
  have hcover : (C.coreInclusion '' connectedComponent x ∪ range (C.cap b₀)) ∪
      range (C.cap b₁) = connectedComponent (C.coreInclusion x) := by
    have hh := C.image_coreComponent_union_caps_eq_connectedComponent x {b₀, b₁}
      (by
        intro b hb
        rcases hb with rfl | hb
        · exact hb₀
        · exact mem_singleton_iff.mp hb ▸ hb₁)
      (by intro b hb; simpa only [mem_insert_iff, mem_singleton_iff] using hboundary b hb)
    simpa only [biUnion_insert, biUnion_singleton, union_assoc] using hh
  obtain ⟨F, hFs, _, hF, _⟩ := C.exists_core_neighborhood_partialDiffeomorph x
  let V := U.trans F
  have hV : univ ×ˢ Icc (0 : ℝ) 1 ⊆ V.source := by
    intro z hz
    exact ⟨hU hz, hFs (hUcore hz)⟩
  have hVe (z : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ)) (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      V z = C.coreInclusion ⟨U z, hUcore hz⟩ := hF ⟨U z, hUcore hz⟩
  have himage : V '' (univ ×ˢ Icc (0 : ℝ) 1) = C.coreInclusion '' connectedComponent x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hcore ▸ mem_image_of_mem U hz
      exact ⟨w, hw, (congrArg C.coreInclusion (Subtype.ext hwz)).trans (hVe z hz).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hzw⟩ := hcore.symm ▸ mem_image_of_mem Subtype.val hw
      exact ⟨z, hz, (hVe z hz).trans (congrArg C.coreInclusion (Subtype.ext hzw))⟩
  obtain ⟨⟨cap₀⟩, hfront₀⟩ := C.capCore_cap_and_frontier b₀
  have hfront : frontier (range (C.cap b₀)) = range (fun z : Sphere 2 => V (z, 0)) := by
    rw [hfront₀]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := hzero.symm ▸ mem_range_self z
      exact ⟨w, (hVe (w, 0) ⟨mem_univ _, by norm_num⟩).trans
        (congrArg C.coreInclusion (Subtype.ext hw))⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := hzero ▸ mem_range_self z
      exact ⟨w, (congrArg C.coreInclusion (Subtype.ext hw)).trans
        (hVe (z, 0) ⟨mem_univ _, by norm_num⟩).symm⟩
  have hside (z : Sphere 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hcap : V (z, t) ∈ range (C.cap b₀)) : t = 0 := by
    have hzt : (z, t) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, ht⟩
    have hmem : C.coreInclusion ⟨U (z, t), hUcore hzt⟩ ∈
        range C.coreInclusion ∩ range (C.cap b₀) :=
      ⟨mem_range_self _, (hVe (z, t) hzt) ▸ hcap⟩
    rw [C.core_cap_intersection b₀] at hmem
    obtain ⟨w, hw⟩ := hmem
    have heq : T.boundarySphere b₀ w = U (z, t) :=
      congrArg Subtype.val (C.core_embedding.isEmbedding.injective hw)
    obtain ⟨w', hw'⟩ := hzero.symm ▸ mem_range_self w
    have hcoords : (w', (0 : ℝ)) = (z, t) :=
      U.injOn (hU ⟨mem_univ _, by norm_num⟩) (hU hzt) (hw'.trans heq)
    exact (congrArg Prod.snd hcoords).symm
  obtain ⟨capK⟩ := CapCore.nonempty_union_cylinder cap₀ V hV hfront hside
  apply C.isPoincareStandard_component_of_capCore_union_cap capK b₁
    (ConnectedComponents.mk (C.coreInclusion x))
  rw [himage, union_comm (range (C.cap b₀)), hcover, ClosedOrientedManifold.componentSet_mk]

theorem isPoincareStandard_component_of_finite_cylindrical_core
    (x : T.core) (P : ℕ → PartialDiffeomorph Geometry.Neck.CylinderModel (𝓡 3) ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M.Carrier ∞)
    (η : ℕ → Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2) (n : ℕ)
    (hsource : ∀ k ≤ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P k).source)
    (hseam : ∀ k < n, ∀ z : Sphere 2, P (k + 1) (z, 0) = P k (η k z, 1))
    (hmeet : ∀ k < n,
      (⋃ j ≤ k, P j '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          P (k + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) =
        P k '' (univ ×ˢ ({1} : Set ℝ)))
    (hcore : (⋃ k ≤ n, P k '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      Subtype.val '' connectedComponent x)
    (b₀ b₁ : T.Boundary)
    (hzero : ∀ z : Sphere 2, P 0 (z, 0) = T.boundarySphere b₀ z)
    (hone : ∀ z : Sphere 2, P n (z, 1) = T.boundarySphere b₁ z)
    (hboundary : ∀ b : T.Boundary,
      (∃ z : Sphere 2, T.coreBoundarySphere b z ∈ connectedComponent x) →
        b = b₀ ∨ b = b₁) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier := by
  obtain ⟨R, hR, hRi, hR0, hR1⟩ :=
    Manifold.exists_finite_unit_slab_concatenation P η n hsource hseam hmeet
  apply C.isPoincareStandard_component_of_cylindrical_core_boundary_ranges x R hR
    (hRi.trans hcore) b₀ b₁
  · simp only [hR0, hzero]
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      change R (z, 1) ∈ range (T.boundarySphere b₁)
      rw [hR1, hone]
      exact mem_range_self _
    · rintro ⟨z, rfl⟩
      refine ⟨(Manifold.cylinderSeamTransport η n).symm z, ?_⟩
      change R ((Manifold.cylinderSeamTransport η n).symm z, 1) = _
      rw [hR1, Diffeomorph.apply_symm_apply, hone]
  · exact hboundary

theorem isPoincareStandard_component_of_returned_cylinder
    (R : PartialDiffeomorph Geometry.Neck.CylinderModel Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M.Carrier ∞)
    (hR : univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source)
    (b₀ b₁ : T.Boundary)
    (hzero : range (fun z : Sphere 2 => R (z, 0)) = range (T.boundarySphere b₀))
    (hone : range (fun z : Sphere 2 => R (z, 1)) = range (T.boundarySphere b₁))
    (hinter : R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        (⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) =
      range (T.boundarySphere b₀) ∪ range (T.boundarySphere b₁))
    (hfront : frontier ((⋃ a, T.tube a ''
        {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) ∪
        R '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
      ⋃ b : {b : T.Boundary // b ≠ b₀ ∧ b ≠ b₁}, range (T.boundarySphere b.val))
    (x : T.core) (hx : x.val ∈ R '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier := by
  obtain ⟨_, hcomponent⟩ := T.toTopological.cylinder_eq_image_coreComponent_of_return
    R hR b₀ b₁ hinter hfront
  obtain ⟨hcore, hboundary⟩ := hcomponent x hx
  exact C.isPoincareStandard_component_of_cylindrical_core_boundary_ranges
    x R hR hcore b₀ b₁ hzero hone hboundary

end DifferentialGeometry.Topology.SphericalCapping

section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

open DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] (T : TubeSystem M)

omit [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] in
private theorem boundarySphere_subset_closedBands
    (b : T.Boundary) : range (T.boundarySphere b) ⊆
      ⋃ i, T.tube i '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} := by
  rintro z ⟨q,rfl⟩
  apply mem_iUnion.mpr
  exact ⟨b.1,(q,boundaryLevel b.2),by cases b.2 <;> norm_num [boundaryLevel],rfl⟩

omit [CompactSpace M] in
theorem exists_cut_neck_cylinder_stop_or_return_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]
        (T : TubeSystem M) (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (point : T.Index → M)
        (neck : ∀ i, Geometry.Neck.SpatialNeck g eps (point i)),
        (∀ i (q : TubeDomain), T.tube i q = (neck i).map (q.1,q.2.val)) →
        ∀ b : T.Boundary,
          let W := ⋃ i, T.tube i '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}
          (∃ (R : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞) (p : M)
            (nk : Geometry.Neck.SpatialNeck g eps p) (a : ℝ) (κ : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2),
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧ |a| ≤ 4 ∧
            (∀ q : Sphere 2, R (q,0) = T.boundarySphere b q) ∧
            (∀ q : Sphere 2, R (q,1) = nk.map (κ q,a)) ∧
            R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range (T.boundarySphere b) ∧
            Disjoint (range (fun q : Sphere 2 => nk.map (q,a))) W ∧
            closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
              W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
            frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              range (fun q : Sphere 2 => nk.map (q,a)) ∪
                ⋃ c : {c : T.Boundary // c ≠ b}, range (T.boundarySphere c.val) ∧
            ¬ Nonempty (Geometry.Neck.SpatialNeck g eps (nk.map (nk.center,a)))) ∨
          (∃ (c : T.Boundary), c ≠ b ∧ ∃ (ρ : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2)
            (R : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞),
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧
            (∀ q : Sphere 2, R (q,0) = T.boundarySphere b q) ∧
            (∀ q : Sphere 2, R (q,1) = T.boundarySphere c (ρ q)) ∧
            R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W =
              range (T.boundarySphere b) ∪ range (T.boundarySphere c) ∧
            closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
              W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
            frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              ⋃ d : {d : T.Boundary // d ≠ b ∧ d ≠ c}, range (T.boundarySphere d.val)) := by
  obtain ⟨eta,heta,hmain⟩ := Geometry.Neck.exists_spatial_neck_cylinder_stop_or_return_tolerance.{u,0}
  refine ⟨eta,heta,?_⟩
  intro eps heps M _ _ _ _ _ T g point neck hmap b W
  have hsrc (i : T.Index) : univ ×ˢ Icc (-(3/2) : ℝ) (3/2) ⊆ (neck i).map.source := by
    intro q hq
    have hinv : (2 : ℝ) < eps⁻¹ :=
      lt_inv_of_lt_inv₀ (neck i).eps_pos ((neck i).eps_small.trans (by norm_num))
    exact (neck i).domain ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  obtain ⟨hWcompact,hWreg,hWfront,A,hA,_,hA0,hA1,ha,hinter,hout,hreg,hfront⟩ :=
    T.exists_outward_cut_cylinder_of_partialDiffeomorph (fun i => (neck i).map) hsrc hmap b
  let I := {c : T.Boundary // c ≠ b}
  let savedPoint : I → M := fun c => point c.val.1
  let savedNeck : ∀ c : I, Geometry.Neck.SpatialNeck g eps (savedPoint c) := fun c => neck c.val.1
  let savedLevel : I → ℝ := fun c => (boundaryLevel c.val.2).val
  have hs (c : I) (q : Sphere 2) :
      (savedNeck c).map (q,savedLevel c) = T.boundarySphere c.val q :=
    (hmap c.val.1 (q,boundaryLevel c.val.2)).symm
  have hsrange (c : I) : range (fun q : Sphere 2 => (savedNeck c).map (q,savedLevel c)) =
      range (T.boundarySphere c.val) := by congr 1; exact funext (hs c)
  have hlevels (c : I) : |savedLevel c| ≤ 4 := by
    dsimp [savedLevel]
    cases c.val.2 <;> norm_num [boundaryLevel]
  have hsave (c : I) : range (fun q : Sphere 2 => (savedNeck c).map (q,savedLevel c)) ⊆ W := by
    rw [hsrange]
    exact T.boundarySphere_subset_closedBands c.val
  have hpairs : Pairwise fun c d : I =>
      Disjoint (range (fun q : Sphere 2 => (savedNeck c).map (q,savedLevel c)))
        (range (fun q : Sphere 2 => (savedNeck d).map (q,savedLevel d))) := by
    intro c d hcd
    rw [hsrange,hsrange]
    exact T.pairwise_disjoint_range_boundarySphere (fun h => hcd (Subtype.ext h))
  have hlower (c : I) : Disjoint (range (fun q : Sphere 2 => A (q,0)))
      (range (fun q : Sphere 2 => (savedNeck c).map (q,savedLevel c))) := by
    simp only [hA0,hsrange]
    exact T.pairwise_disjoint_range_boundarySphere c.property.symm
  have hfront' : frontier (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      range (fun q : Sphere 2 => (neck b.1).map (q,if b.2 then 3/2 else -(3/2))) ∪
        ⋃ c : I, range (fun q : Sphere 2 => (savedNeck c).map (q,savedLevel c)) := by
    simpa only [hsrange] using hfront
  have hi' : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range (fun q : Sphere 2 => A (q,0)) := by
    simpa only [hA0] using hinter
  rcases hmain eps heps M g I savedPoint savedNeck savedLevel W (isClosed_closure.isCompact)
      hlevels hsave hpairs A hA hlower (point b.1) (neck b.1)
      (if b.2 then 3/2 else -(3/2)) (Diffeomorph.refl SphereModel (Sphere 2) ∞) ha hA1 hi' hout hreg hfront' with hstop | hreturn
  · obtain ⟨R,p,nk,a,κ,hR,ha,hR0,hR1,_,hRW,hRo,hRreg,hRf,hstop⟩ := hstop
    exact Or.inl ⟨R,p,nk,a,κ,hR,ha,fun q => (hR0 q).trans (hA0 q),hR1,
      by simpa only [hA0] using hRW,hRo,hRreg,by simpa only [hsrange] using hRf,hstop⟩
  · obtain ⟨c,ρ,R,hR,hR0,hR1,_,hRW,hRreg,hRf⟩ := hreturn
    refine Or.inr ⟨c.val,c.property,ρ,R,hR,fun q => (hR0 q).trans (hA0 q),
      fun q => (hR1 q).trans (hs c (ρ q)),by simpa only [hA0,hsrange] using hRW,hRreg,?_⟩
    rw [hRf]
    ext z
    simp only [mem_iUnion,hsrange]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨⟨d.val.val,d.val.property,fun he => d.property (Subtype.ext he)⟩,hd⟩
    · rintro ⟨d,hd⟩
      exact ⟨⟨⟨d.val,d.property.1⟩,fun he => d.property.2 (congrArg Subtype.val he)⟩,hd⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

namespace DifferentialGeometry.Topology.SphericalCapping

theorem exists_cut_neck_standard_or_stopped_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M N : ClosedOrientedManifold.{u} 3) (T : SphericalTubeSystem M)
        (C : SphericalCapping M N T) (g : SmoothRiemannianMetric Manifold.ThreeSpaceModel M.Carrier)
        (point : T.Index → M.Carrier) (neck : ∀ i, Geometry.Neck.SpatialNeck g eps (point i)),
        (∀ i (q : TubeDomain), T.tube i q = (neck i).map (q.1,q.2.val)) →
        ∀ b : T.Boundary,
          let W := ⋃ i, T.tube i '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}
          (∀ q : Sphere 2, isPoincareStandard
            (N.component (ConnectedComponents.mk (C.coreInclusion (T.coreBoundarySphere b q)))).Carrier) ∨
          (∃ (R : PartialDiffeomorph Geometry.Neck.CylinderModel Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M.Carrier ∞) (p : M.Carrier)
            (nk : Geometry.Neck.SpatialNeck g eps p) (a : ℝ) (κ : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2),
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧ |a| ≤ 4 ∧
            (∀ q : Sphere 2, R (q,0) = T.boundarySphere b q) ∧
            (∀ q : Sphere 2, R (q,1) = nk.map (κ q,a)) ∧
            R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range (T.boundarySphere b) ∧
            Disjoint (range (fun q : Sphere 2 => nk.map (q,a))) W ∧
            closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
              W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
            frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              range (fun q : Sphere 2 => nk.map (q,a)) ∪
                ⋃ c : {c : T.Boundary // c ≠ b}, range (T.boundarySphere c.val) ∧
            ¬ Nonempty (Geometry.Neck.SpatialNeck g eps (nk.map (nk.center,a)))) := by
  obtain ⟨eta,heta,hpath⟩ := TubeSystem.exists_cut_neck_cylinder_stop_or_return_tolerance.{u}
  refine ⟨eta,heta,?_⟩
  intro eps heps M N T C g point neck hmap b W
  rcases hpath eps heps M.Carrier T.toTopological g point neck hmap b with hstop | hreturn
  · exact Or.inr hstop
  · left
    obtain ⟨c,hcb,ρ,R,hR,hR0,hR1,hRW,_,hfront⟩ := hreturn
    have hlo : range (fun q : Sphere 2 => R (q,0)) = range (T.boundarySphere b) := by
      simp only [hR0]
      rfl
    have hhi : range (fun q : Sphere 2 => R (q,1)) = range (T.boundarySphere c) := by
      ext y
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨ρ q,(hR1 q).symm⟩
      · rintro ⟨q,rfl⟩
        refine ⟨ρ.symm q,?_⟩
        change R (ρ.symm q,1) = _
        rw [hR1,ρ.apply_symm_apply]
        rfl
    intro q
    apply C.isPoincareStandard_component_of_returned_cylinder R hR b c hlo hhi hRW
      (fun z hz => hfront ▸ hz) (T.coreBoundarySphere b q)
    exact ⟨(q,0),⟨mem_univ _,by norm_num⟩,hR0 q⟩

end DifferentialGeometry.Topology.SphericalCapping

end
