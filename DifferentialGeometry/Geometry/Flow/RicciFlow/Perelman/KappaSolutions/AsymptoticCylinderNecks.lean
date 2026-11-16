module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardMetricComparisonNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarFromConnection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylindricalComparisonRestriction
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.DifferentialGeometry.Manifold Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backwardCylinderLimit_eventually_strongNeckWitness
    (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := Topology.Manifold.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hscalar : metricScalarAt L.metric L.basepoint = 1)
    (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.M)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (yStar : SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop,
      ∃ W : StrongNeckWitness F.S yStar (q (phi i)) (-tau (phi i)) epsilon,
        ∀ x : spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : SpatialNeckCylinder)) := by
  let U := spatialNeckBuffer epsilon
  let Kbuffer : Set SpatialNeckCylinder :=
    (univ : Set SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  have hcompact : IsCompact (e '' Kbuffer) := hbuffer.image e.continuous
  obtain ⟨i0, hi0⟩ := Phi.source_subset hcompact
  have hsource : ∀ᶠ i in atTop, e '' Kbuffer ⊆ Phi.source i :=
    eventually_atTop.2 ⟨i0, hi0⟩
  have hlocalMetric (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      strongNeckBackgroundMetric epsilon (1 - theta) =
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e).restrictOpen U := by
    rw [strongNeckBackgroundMetric_of_nonpos epsilon (1 - theta) (sub_nonpos.mpr htheta.1),
      hmetric theta htheta]
  apply canonicalBackwardMetricComparisons_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar e yStar hmarked epsilon hepsilon hepsilon_one
  intro eta heta
  filter_upwards [hsource, hconvergence (e '' Kbuffer) hcompact (Nat.ceil epsilon⁻¹) eta heta]
    with i hsource_i hcomparison_i
  obtain ⟨B⟩ := hcomparison_i
  exact ⟨backwardMetricComparisonCylindricalRestriction F tau htau q Phi e epsilon i B
    ((image_mono hUbuffer).trans hsource_i)
    (fun x => ⟨x, hUbuffer x.property, rfl⟩) hlocalMetric⟩

theorem asymptoticCylinder_eventually_isStrongNeckCenter
    (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := Topology.Manifold.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (yStar : SpatialNeckSphere) (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop, IsStrongNeckCenter F.S yStar (q (phi i)) (-tau (phi i)) epsilon := by
  have hzero : DifferentialGeometry.Diffeomorph.pullbackMetricCross L.metric e =
      Geometry.Metric.Cylinder.doubleSphereCylinderMetric := by
    simpa only [htimeOne, sub_self, Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero] using
      hmetric 1 (by norm_num)
  have hscalar : metricScalarAt L.metric L.basepoint = 1 := by
    have hcross := metricScalar_cross L.metric e (yStar, 0)
    rw [hzero, hmarked, doubleSphereCylinderMetric_scalar_native] at hcross
    exact hcross.symm
  filter_upwards [backwardCylinderLimit_eventually_strongNeckWitness F tau htau q Phi C
    hcanonical hscalar h hconvergence e yStar hmarked hmetric epsilon hepsilon hepsilon_one]
    with i hi
  exact ⟨hi.choose⟩

theorem cylindricalAsymptoticLimit_eventually_strongNecks
    (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := Topology.Manifold.ThreeSpaceModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.M) (htimeOne : h 1 = L.metric)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn h
        (backwardScaledMetric F.S (tau (phi i)) (htau (phi i))) (Phi.map i) K
        (Icc (1 : ℝ) 3) order eta))
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (hmetric : ∀ theta : ℝ, ∀ htheta : theta ∈ Icc (1 : ℝ) 3,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) d =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1))) :
    ∃ yStar : SpatialNeckSphere, ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 →
      ∀ᶠ i in atTop, IsStrongNeckCenter F.S yStar (q (phi i)) (-tau (phi i)) epsilon := by
  let pStar := d.symm L.basepoint
  let e := (Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2).trans d
  have hmarked : e (pStar.1, 0) = L.basepoint := by
    change d (pStar.1, (0 : ℝ) + pStar.2) = L.basepoint
    rw [zero_add]
    exact d.apply_symm_apply L.basepoint
  have hd (y : SpatialNeckSphere) (z : ℝ) (v : TangentSpace (𝓡 2) y) (a : ℝ) :
      mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (y, z) (v, a) =
        mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel d (y, z + pStar.2) (v, a) := by
    change mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel
      ((d : SpatialNeckCylinder → L.M) ∘ Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2) (y, z) (v, a) = _
    have hcomp := mfderiv_comp_apply (y, z)
      (d.mdifferentiable (by decide) (Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2 (y, z)))
      ((Geometry.Metric.Cylinder.cylinderLineTranslation pStar.2).mdifferentiable (by decide) (y, z)) (v, a)
    rw [Geometry.Metric.Cylinder.mfderiv_cylinderLineTranslation, Geometry.Metric.Cylinder.cylinderLineTranslation_apply] at hcomp
    exact hcomp
  have hmetric_e (theta : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) :
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (h theta) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)) := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
    have hh := congrArg (fun g : SmoothRiemannianMetric SpatialNeckCylinderModel
        SpatialNeckCylinder => g.inner (y, z + pStar.2) (v, a) (w, b)) (hmetric theta htheta)
    have htime : 1 - theta < 1 :=
      sub_lt_self 1 (lt_of_lt_of_le zero_lt_one htheta.1)
    have hpull_d := DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
      (h theta) d (y, z + pStar.2) (v, a) (w, b)
    have hmodel_d := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y (z + pStar.2) v w a b
    have hform := hpull_d.symm.trans (hh.trans hmodel_d)
    have hpull_e := DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
      (h theta) e (y, z) (v, a) (w, b)
    have hmodel_e := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner
      (1 - theta) htime y z v w a b
    have hderivs := congrArg₂
      (fun V W : TangentSpace Topology.Manifold.ThreeSpaceModel (d (y, z + pStar.2)) =>
        (h theta).inner (d (y, z + pStar.2)) V W)
      (hd y z v a) (hd y z w b)
    exact hpull_e.trans (hderivs.trans (hform.trans hmodel_e.symm))
  refine ⟨pStar.1, ?_⟩
  intro epsilon hepsilon hepsilon_one
  exact asymptoticCylinder_eventually_isStrongNeckCenter F tau htau q Phi C hcanonical
    h htimeOne hconvergence e pStar.1 hmarked hmetric_e epsilon hepsilon hepsilon_one

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
