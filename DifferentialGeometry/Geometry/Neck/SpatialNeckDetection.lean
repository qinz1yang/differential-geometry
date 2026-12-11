module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
public import DifferentialGeometry.Geometry.Neck.SpatialNeckMetric
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact

open DifferentialGeometry.Geometry.Metric.Convergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Metric.Product
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

local instance neckDetectionLimitTopology : TopologicalSpace L.M := L.topology
local instance neckDetectionLimitCharted : ChartedSpace H L.M := L.charted
local instance neckDetectionLimitSmooth : IsManifold I ∞ L.M := L.smooth
private local instance neckDetectionLimitT2 : T2Space L.M := L.t2
private local instance neckDetectionLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance neckDetectionApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance neckDetectionApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance neckDetectionApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance neckDetectionApproxC1 (k : ℕ) :
    IsManifold I 1 (X.obj k).M := IsManifold.of_le (n := ∞) (by decide)
local instance neckDetectionApproxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
local instance neckDetectionApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
private theorem neckDetection_normalized_reference
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I⟯ L.M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = Geometry.Metric.Cylinder.doubleSphereCylinderMetric) :
    scaleMetric (1 / 2) (by norm_num)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric
          ((Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)).trans e)) =
      unitCylinderMetric := by
  let Psi := Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)
  have hcomp : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e) Psi =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric (Psi.trans e) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    have hd (a : TangentSpace SpatialNeckCylinderModel x) :
        mfderiv SpatialNeckCylinderModel I (Psi.trans e) x a =
          mfderiv SpatialNeckCylinderModel I e (Psi x)
            (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel Psi x a) :=
      mfderiv_comp_apply x (e.mdifferentiable (by decide) (Psi x))
        (Psi.mdifferentiable (by decide) x) a
    rw [hd, hd]
    rfl
  rw [← hcomp, hmetric]
  exact Geometry.Metric.Cylinder.cylinderAxialScale_normalized_doubleSphereCylinderMetric

theorem pointedCylinderLimit_eventually_spatialNeckWitness
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k : ℕ, C.domain k = canonicalSourceData Phi k)
    (hdimension : Module.finrank ℝ E = 3)
    (hcomplete : ∀ k : ℕ, Compactness.CheegerGromov.Pointed.MetricComplete (X.obj k))
    (hscalar : ∀ k : ℕ, metricScalarAt (I := I) (X.obj k).metric (X.obj k).basepoint = 1)
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = Geometry.Metric.Cylinder.doubleSphereCylinderMetric)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∃ W : SpatialNeck.SpatialNeckWitness (X.obj (subseq k)).metric yStar
          (X.obj (subseq k)).basepoint epsilon,
        ∀ x : SpatialNeck.spatialNeckBuffer epsilon,
          W.embedding x = Phi.map k
            (e (Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity) (x : SpatialNeckCylinder))) := by
  let Psi := Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)
  let e' := Psi.trans e
  let U := SpatialNeck.spatialNeckBuffer epsilon
  let Kbuffer : Set SpatialNeckCylinder :=
    (univ : Set SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  let p := Nat.ceil epsilon⁻¹
  let A := metricJetScaleLoss (1 / 2) p
  have hA : 0 < A := metricJetScaleLoss_pos (1 / 2) p
  let gRef := (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e').restrictOpen
    (I := SpatialNeckCylinderModel) U
  have hreference : scaleMetric (1 / 2) (by norm_num) gRef =
      unitCylinderMetric.restrictOpen (I := SpatialNeckCylinderModel) U := by
    have hglobal := neckDetection_normalized_reference e hmetric
    have hrestrict : scaleMetric (1 / 2) (by norm_num) gRef =
        (scaleMetric (1 / 2) (by norm_num)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e')).restrictOpen
            (I := SpatialNeckCylinderModel) U := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rfl
    rw [hrestrict, hglobal]
  obtain ⟨k0, hk0⟩ := Compactness.CheegerGromov.Pointed.Convergence.pointedMaps_eventually_fixedDomain_metric_close Phi C hcanonical e' U
    Kbuffer hbuffer hUbuffer (SpatialNeck.spatialNeckClosedCore epsilon)
    (spatialNeckClosedCore_isCompact epsilon) p (epsilon / A) (div_pos hepsilon hA)
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨f, hf, hfmap, hclose⟩ := hk0 k hk
  have hR : 0 < metricScalarAt (I := I) (X.obj (subseq k)).metric
      (X.obj (subseq k)).basepoint := by rw [hscalar]; norm_num
  have hfmarked : f (SpatialNeck.spatialNeckCentralPoint epsilon hepsilon yStar) =
      (X.obj (subseq k)).basepoint := by
    rw [hfmap]
    change Phi.map k (e (Psi (yStar, 0))) = _
    rw [Geometry.Metric.Cylinder.cylinderAxialScale_central, hmarked]
    exact Phi.basepoint_map k
  let gk := Geometry.Metric.immersionInducedMetric (X.obj (subseq k)).metric hf.isImmersion
  have hnormalized : spatialNeckNormalizedMetric (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint hR hf = scaleMetric (1 / 2) (by norm_num) gk := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [spatialNeckNormalizedMetric_inner, spatialNeckScale_inv_sq _ _ hR, hscalar,
      scaleMetric_inner, Geometry.Metric.immersionInducedMetric_inner]
  have hscaled : metricDerivNormSupOn (I := SpatialNeckCylinderModel)
      (SpatialNeck.spatialNeckClosedCore epsilon) p
      (scaleMetric (1 / 2) (by norm_num) gk)
      (scaleMetric (1 / 2) (by norm_num) gRef)
      (scaleMetric (1 / 2) (by norm_num) gRef) < epsilon := by
    calc
      _ ≤ A * metricDerivNormSupOn (I := SpatialNeckCylinderModel)
          (SpatialNeck.spatialNeckClosedCore epsilon) p gk gRef gRef :=
        metricDerivNormSupOn_scale_all_le (1 / 2) (by norm_num)
          (spatialNeckClosedCore_isCompact epsilon) p gk gRef gRef
      _ < A * (epsilon / A) := mul_lt_mul_of_pos_left hclose hA
      _ = epsilon := by field_simp [hA.ne']
  have hneckclose : metricDerivNormSupOn (I := SpatialNeckCylinderModel)
      (SpatialNeck.spatialNeckClosedCore epsilon) (Nat.ceil epsilon⁻¹)
      (spatialNeckNormalizedMetric (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint hR hf)
      (unitCylinderMetric.restrictOpen U) (unitCylinderMetric.restrictOpen U) < epsilon := by
    simpa only [hnormalized, hreference] using hscaled
  let W := SpatialNeck.SpatialNeckWitness.ofEmbedding (X.obj (subseq k)).metric yStar
    (X.obj (subseq k)).basepoint epsilon hdimension ⟨hcomplete (subseq k)⟩
    hepsilon hR f hf hfmarked hneckclose
  exact ⟨W, hfmap⟩

theorem pointedCylinderLimit_eventually_isSpatialNeckCenter
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k : ℕ, C.domain k = canonicalSourceData Phi k)
    (hdimension : Module.finrank ℝ E = 3)
    (hcomplete : ∀ k : ℕ, Compactness.CheegerGromov.Pointed.MetricComplete (X.obj k))
    (hscalar : ∀ k : ℕ, metricScalarAt (I := I) (X.obj k).metric (X.obj k).basepoint = 1)
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = Geometry.Metric.Cylinder.doubleSphereCylinderMetric)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      SpatialNeck.IsSpatialNeckCenter (X.obj (subseq k)).metric yStar
        (X.obj (subseq k)).basepoint epsilon := by
  obtain ⟨k0, hk0⟩ := pointedCylinderLimit_eventually_spatialNeckWitness
    Phi C hcanonical hdimension hcomplete hscalar yStar e hmarked hmetric epsilon hepsilon
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨W, _⟩ := hk0 k hk
  exact ⟨W⟩

end DifferentialGeometry.Geometry.Neck

end
