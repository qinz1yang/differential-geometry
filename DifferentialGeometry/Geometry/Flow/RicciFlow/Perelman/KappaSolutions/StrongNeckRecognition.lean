module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit

@[expose] public section

section StrongNeckDetection

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood
open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private def cylindricalJet {D : RealTimeInterval}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (U : TopologicalSpace.Opens SpatialNeckCylinder)
    (A : Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := L.M) (n := ∞) 2) :
    Tensor0SField (I := SpatialNeckCylinderModel) (M := U) (n := ∞) 2 :=
  restrictOpen0S (I := SpatialNeckCylinderModel) 2 (V := U)
    (Geometry.Metric.Convergence.pullbackTensor02FieldCross e A)

private theorem cylindricalJet_apply {D : RealTimeInterval}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (U : TopologicalSpace.Opens SpatialNeckCylinder)
    (A : Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := L.M) (n := ∞) 2) (x : U)
    (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
    cylindricalJet (L := L) e U A x v = A (e x)
      (fun j => mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) (v j)) :=
  (Geometry.Metric.Convergence.restrictOpenTensor02Field_apply U (Geometry.Metric.Convergence.pullbackTensor02FieldCross e A) x v).trans
    (Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply e A (x : SpatialNeckCylinder) v)

private theorem cylindricalJet_norm {D : RealTimeInterval}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D}
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (U : TopologicalSpace.Opens SpatialNeckCylinder)
    (A : Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := L.M) (n := ∞) 2)
    (gcov gnorm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.M) (a : ℕ) (x : U) :
    tensor02CovDerivNormWith a (cylindricalJet (L := L) e U A)
        ((DifferentialGeometry.Diffeomorph.pullbackMetricCross gcov e).restrictOpen U)
        ((DifferentialGeometry.Diffeomorph.pullbackMetricCross gnorm e).restrictOpen U) x =
      tensor02CovDerivNormWith a A gcov gnorm (e x) := by
  unfold cylindricalJet
  rw [Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S,
    Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross]

private theorem cylindricalEmbedding_deriv
    {X : PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) X (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (U : TopologicalSpace.Opens SpatialNeckCylinder) (i : ℕ)
    (hU : e '' (U : Set SpatialNeckCylinder) ⊆ (Phi.atTime (L := L) 0).source i)
    (x : U) (v : TangentSpace SpatialNeckCylinderModel x) :
    mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel
        (pointedDomainEmbedding (Phi.atTime (L := L) 0) e U i hU) x v =
      mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (Phi.map i) (e x)
        (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) v) := by
  have he := e.mdifferentiable (by decide) (x : SpatialNeckCylinder)
  have hval : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (Subtype.val : U → SpatialNeckCylinder) x :=
    (contMDiff_subtype_val (I := SpatialNeckCylinderModel) (U := U) (n := ∞)).mdifferentiable
      (by decide) x
  have hmap : MDifferentiableAt Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (Phi.map i) (e x) :=
    ((Phi.atTime (L := L) 0).partialDiffeomorph i).mdifferentiableAt
      (by decide) (hU ⟨x, x.property, rfl⟩)
  have hcomp := mfderiv_comp x hmap (he.comp x hval)
  rw [mfderiv_comp x he hval, mfderiv_subtype_val] at hcomp
  exact DFunLike.congr_fun hcomp v

private theorem cylindricalNormalizedMetric_inner
    {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D)
    (hscalar : F.S.scalar 0 F.basepoint = 1)
    {epsilon : ℝ} {f : C(spatialNeckBuffer epsilon, F.M)}
    (hf : IsSmoothEmbedding SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel ∞ f)
    (hQ : 0 < F.S.scalar 0 F.basepoint) (s : ℝ)
    (x : spatialNeckBuffer epsilon) (v w : TangentSpace SpatialNeckCylinderModel x) :
    (strongNeckNormalizedMetric F.S F.basepoint 0 hQ hf s).inner x v w =
      (F.S.base.metric s).inner (f x) (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x v)
        (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x w) := by
  rw [strongNeckNormalizedMetric_inner, hscalar, zero_add, div_one, one_mul]

private theorem cylindricalComparison_jet_zero
    {D : RealTimeInterval} {F L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D}
    {phi : L.M → F.M} {K : Set L.M} {epsilon eta : ℝ} {order : ℕ}
    (C : Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric F.S.base.metric phi K
      (Icc (-1 : ℝ) 0) order eta)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (hscalar : F.S.scalar 0 F.basepoint = 1) (hQ : 0 < F.S.scalar 0 F.basepoint)
    (f : C(spatialNeckBuffer epsilon, F.M))
    (hf : IsSmoothEmbedding SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel ∞ f)
    (s : ℝ) (x : spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x)
    (hx : e (x : SpatialNeckCylinder) ∈ K) (hfmap : f x = phi (e (x : SpatialNeckCylinder)))
    (hd : ∀ w : TangentSpace SpatialNeckCylinderModel x,
      mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x w =
        mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel phi (e x) (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) w))
    (hmetric : strongNeckBackgroundMetric epsilon s =
      (DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e).restrictOpen
        (spatialNeckBuffer epsilon)) :
    cylindricalJet (L := L) e (spatialNeckBuffer epsilon) (C.jet 0 s) x v =
      (strongNeckNormalizedMetric F.S F.basepoint 0 hQ hf s).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1) := by
  apply (cylindricalJet_apply (L := L) e (spatialNeckBuffer epsilon) (C.jet 0 s) x v).trans
  apply (C.jet_zero s (e x) _).trans
  rw [C.pullback_eq s (e x) hx]
  have hpair :
      ((mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x (v 0),
        mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x (v 1)) : ThreeSpace × ThreeSpace) =
      (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel phi (e x) (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) (v 0)),
        mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel phi (e x) (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) (v 1))) :=
    Prod.ext (hd (v 0)) (hd (v 1))
  have hsource := (cylindricalNormalizedMetric_inner F hscalar hf hQ s x (v 0) (v 1)).trans
    (congrArg₂ (fun (y : F.M) (vw : ThreeSpace × ThreeSpace) =>
      (F.S.base.metric s).inner y vw.1 vw.2) hfmap hpair)
  have hreference := (congrArg (fun g : SmoothRiemannianMetric SpatialNeckCylinderModel
      (spatialNeckBuffer epsilon) => g.inner x (v 0) (v 1)) hmetric).trans
    ((SmoothRiemannianMetric.restrictOpen_inner
      (DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e)
      (spatialNeckBuffer epsilon) x (v 0) (v 1)).trans
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner
          (L.S.base.metric s) e (x : SpatialNeckCylinder) (v 0) (v 1)))
  exact congrArg₂ (fun a b : ℝ => a - b) hsource.symm hreference.symm

private theorem cylindricalComparison_witness
    {X : PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) X (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi)
    (hD : X.D = ancientTimeInterval)
    (hscalar : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ s : ℝ, ∀ hs : s ≤ 0,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (K : Set SpatialNeckCylinder) (hUK : (spatialNeckBuffer epsilon : Set SpatialNeckCylinder) ⊆ K)
    (i : ℕ)
    (C : Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (X.term (phi i)).S.base.metric
      (Phi.map i) (e '' K) (Icc (-1 : ℝ) 0) (Nat.ceil epsilon⁻¹) (epsilon / 2))
    (hU : e '' (spatialNeckBuffer epsilon : Set SpatialNeckCylinder) ⊆
      (Phi.atTime (L := L) 0).source i) :
    ∃ W : StrongNeckWitness (X.term (phi i)).S yStar
        (X.term (phi i)).basepoint 0 epsilon,
      ∀ x : spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : SpatialNeckCylinder)) := by
  let U := spatialNeckBuffer epsilon
  have hcarrier : X.D.carrier = Iic (0 : ℝ) := by rw [hD]; rfl
  have hregular : X.D.regular = Iio (0 : ℝ) := by rw [hD]; rfl
  let PhiR := Phi.atTime (L := L) 0
  let f : C(U, (X.term (phi i)).M) := pointedDomainEmbedding PhiR e U i hU
  have hf : IsSmoothEmbedding SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel ∞ f :=
    pointedMaps_restrict_isSmoothEmbedding PhiR e U i hU
  have hfmap (x : U) : f x = Phi.map i (e (x : SpatialNeckCylinder)) := rfl
  have hpoint (x : U) : e (x : SpatialNeckCylinder) ∈ e '' K :=
    ⟨x, hUK x.property, rfl⟩
  have hd (x : U) (v : TangentSpace SpatialNeckCylinderModel x) :
      mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel f x v =
        mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (Phi.map i) (e x)
          (mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) v) :=
    cylindricalEmbedding_deriv Phi e U i hU x v
  have hQ : 0 < (X.term (phi i)).S.scalar 0 (X.term (phi i)).basepoint := by
    rw [hscalar]; norm_num
  have hfmarked : f (spatialNeckCentralPoint epsilon hepsilon yStar) =
      (X.term (phi i)).basepoint := by
    rw [hfmap]
    change Phi.map i (e (yStar, 0)) = _
    rw [hmarked]
    exact Phi.basepoint_map i
  let jet := fun (b : ℕ) (s : ℝ) => cylindricalJet (L := L) e U (C.jet b s)
  have hjet (b : ℕ) (s : ℝ) (x : U) (v : Fin 2 → TangentSpace SpatialNeckCylinderModel x) :
      jet b s x v = C.jet b s (e x)
        (fun j => mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) (v j)) :=
    cylindricalJet_apply (L := L) e U (C.jet b s) x v
  let W : StrongNeckWitness (X.term (phi i)).S yStar (X.term (phi i)).basepoint 0 epsilon := {
    dimension_three := by simp [ThreeSpace]
    isSolution := (X.term (phi i)).isSolution
    epsilon_pos := hepsilon
    epsilon_lt_one := hepsilon_one
    scalar_pos := hQ
    time_window := by
      rw [hscalar, hcarrier]
      exact fun _ ht => ht.2
    embedding := f
    smooth_embedding := hf
    marked := hfmarked
    jet := jet
    jet_zero := by
      intro s hs x v
      exact cylindricalComparison_jet_zero C e (hscalar (phi i)) hQ f hf
        s x v (hpoint x) (hfmap x) (hd x) (by
          rw [strongNeckBackgroundMetric_of_nonpos epsilon s hs.2, hmetric s hs.2])
    jet_succ := by
      intro b s hs x v
      have ht := metricComparison_hasDerivWithinAt (X.term (phi i)).S
        (X.term (phi i)).isSolution L.S L.isSolution hcarrier hregular C (by norm_num)
        le_rfl b s hs (e x) (hpoint x)
        (fun j => mfderiv SpatialNeckCylinderModel Topology.Manifold.ThreeSpaceModel e (x : SpatialNeckCylinder) (v j))
      simpa only [hjet] using ht
    closeness := by
      refine ⟨epsilon / 2, by positivity, by linarith only [hepsilon], ?_⟩
      intro a b hab s hs x _hx
      rw [strongNeckBackgroundMetric_of_nonpos epsilon s hs.2, ← hmetric s hs.2]
      exact (cylindricalJet_norm (L := L) e U (C.jet b s)
        (L.S.base.metric s) (L.S.base.metric s) a x).le.trans
          (C.close a b hab s hs (e x) (hpoint x)) }
  exact ⟨W, hfmap⟩

theorem pointedCylinderFlowLimit_eventually_strongNeckWitness
    {X : PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) X (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi)
    (hD : X.D = ancientTimeInterval)
    (hscalar : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric
        (X.term (phi i)).S.base.metric (Phi.map i) K (Icc (-1 : ℝ) 0) order eta))
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ s : ℝ, ∀ hs : s ≤ 0,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop, ∃ W : StrongNeckWitness (X.term (phi i)).S yStar
        (X.term (phi i)).basepoint 0 epsilon,
      ∀ x : spatialNeckBuffer epsilon, W.embedding x = Phi.map i (e (x : SpatialNeckCylinder)) := by
  let U := spatialNeckBuffer epsilon
  let Kbuffer : Set SpatialNeckCylinder :=
    (univ : Set SpatialNeckSphere) ×ˢ Icc (-epsilon⁻¹ - 1) (epsilon⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (U : Set SpatialNeckCylinder) ⊆ Kbuffer := by
    intro x hx
    exact ⟨mem_univ _, hx.1.le, hx.2.le⟩
  have himage : IsCompact (e '' Kbuffer) := hbuffer.image e.continuous
  let PhiR := Phi.atTime (L := L) 0
  obtain ⟨i0, hi0⟩ := PhiR.source_subset himage
  have hsource : ∀ᶠ i in atTop, e '' Kbuffer ⊆ PhiR.source i :=
    eventually_atTop.2 ⟨i0, hi0⟩
  have hcomparison := hconvergence (e '' Kbuffer) himage
    (Nat.ceil epsilon⁻¹) (epsilon / 2) (by positivity)
  filter_upwards [hsource, hcomparison] with i hsource_i hcomparison_i
  obtain ⟨C⟩ := hcomparison_i
  have hU : e '' (U : Set SpatialNeckCylinder) ⊆ PhiR.source i :=
    (image_mono hUbuffer).trans hsource_i
  exact cylindricalComparison_witness Phi hD hscalar yStar e hmarked hmetric
    epsilon hepsilon hepsilon_one Kbuffer hUbuffer i C hU

theorem pointedCylinderFlowLimit_eventually_isStrongNeckCenter
    {X : PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) X (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi)
    (hD : X.D = ancientTimeInterval)
    (hscalar : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hconvergence : ∀ K : Set L.M, IsCompact K → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in atTop, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric
        (X.term (phi i)).S.base.metric (Phi.map i) K (Icc (-1 : ℝ) 0) order eta))
    (yStar : SpatialNeckSphere)
    (e : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ L.M)
    (hmarked : e (yStar, 0) = L.basepoint)
    (hmetric : ∀ s : ℝ, ∀ hs : s ≤ 0,
      DifferentialGeometry.Diffeomorph.pullbackMetricCross (L.S.base.metric s) e =
        Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num)))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1) :
    ∀ᶠ i in atTop, IsStrongNeckCenter (X.term (phi i)).S yStar
      (X.term (phi i)).basepoint 0 epsilon := by
  filter_upwards [pointedCylinderFlowLimit_eventually_strongNeckWitness Phi hD hscalar
    hconvergence yStar e hmarked hmetric epsilon hepsilon hepsilon_one] with i hi
  exact ⟨hi.choose⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end StrongNeckDetection

section StrongNeckPartialDiffeomorph

set_option autoImplicit false

noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
  {yStar : SpatialNeckSphere} {p : M} {t epsilon : ℝ}

namespace StrongNeckWitness

theorem exists_partialDiffeomorph (W : StrongNeckWitness S yStar p t epsilon) :
    ∃ F : PartialDiffeomorph SpatialNeckCylinderModel I SpatialNeckCylinder M ∞,
      F.source = spatialNeckBuffer epsilon ∧
      F.target = range W.embedding ∧
      (∀ z : spatialNeckBuffer epsilon, F z.val = W.embedding z) ∧
      F '' (univ ×ˢ ({0} : Set ℝ)) = W.embedding '' spatialNeckCentralDomain epsilon := by
  let U := spatialNeckBuffer epsilon
  have hUne : Nonempty U := ⟨spatialNeckCentralPoint epsilon W.epsilon_pos yStar⟩
  obtain ⟨V, C, hV, hC, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      W.embedding W.smooth_embedding.contMDiff W.smooth_embedding.isEmbedding.injective
      (fun x => Geometry.Metric.immersionAt_mfderiv_injective (W.smooth_embedding.isImmersion.isImmersionAt x))
      (by simpa [Module.finrank_prod] using W.dimension_three.symm)
  have hVne : Nonempty V := ⟨C (spatialNeckCentralPoint epsilon W.epsilon_pos yStar)⟩
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    SpatialNeckCylinderModel U hUne
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I V hVne
  let F := (iU.symm.trans C.toPartialDiffeomorph).trans iV
  have hsource : F.source = U := by
    ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      C (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ, and_true, iU,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  have htarget : F.target = V := by
    ext y
    change (y ∈ iV.target ∧ (iV.symm y ∈ (univ : Set V) ∧
      C.symm (iV.symm y) ∈ (univ : Set U))) ↔ y ∈ V
    simp only [mem_univ, and_self, and_true, iV,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  have hmap (z : spatialNeckBuffer epsilon) : F z.val = W.embedding z := by
    change (C (iU.symm z.val) : M) = W.embedding z
    rw [show iU.symm z.val = z from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
        SpatialNeckCylinderModel U hUne z.property]
    exact hC z
  refine ⟨F, hsource, htarget.trans hV, hmap, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨y, s⟩, hs, rfl⟩
    have hs0 : s = 0 := hs.2
    subst s
    exact ⟨spatialNeckCentralPoint epsilon W.epsilon_pos y, rfl, (hmap _).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, ⟨mem_univ _, hz⟩, hmap z⟩

end StrongNeckWitness

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end StrongNeckPartialDiffeomorph
