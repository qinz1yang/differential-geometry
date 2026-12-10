module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.InverseDistance
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
public import DifferentialGeometry.Geometry.Comparison.DistanceIndex
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor

open DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry
namespace Comparison.Hessian

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped BigOperators ContDiff _root_.Manifold NNReal _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private local instance : NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

namespace IsNormalDiag

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.inv_cov_coord
    (Y : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) Y x) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let B := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    mfderiv 𝓘(Real, E) I
        (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (Compactness.CheegerGromov.NormalCoordinates.Metric.normalTotal (I := I) Y x)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => (B.inv
          (y, expMapDiffeo (I := I) Y.metric x xi)).snd)
        (expMapDiffeo (I := I) Y.metric x z))
        (mfderiv 𝓘(Real, E) I
          (fun u : E => expMapDiffeo (I := I) Y.metric x u) z v) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  dsimp only
  let B := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  let pt : Y.M := expMapDiffeo (I := I) Y.metric x xi
  let y0 : Y.M := expMapDiffeo (I := I) Y.metric x z
  let Vloc : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => Vloc u
  let Zloc : (y : Y.M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let Umod : Set E := (fun u : E => (u, xi)) ⁻¹' e.target
  have hUopen : IsOpen Umod := by
    exact e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hzU : z ∈ Umod := hw
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) Y x (e a) =
        Exponential.Variation.Smoothness.diagExp (I := I) Y.metric (Compactness.CheegerGromov.NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (Compactness.CheegerGromov.NormalCoordinates.Phase.normalTangent (I := I) Y x a) at heData
  have hpair : ContDiffOn Real ∞ (fun u : E => (u, xi)) Umod :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hsymm : ContDiffOn Real ∞ (fun u : E => e.symm (u, xi)) Umod :=
    heData.2.2.2.2.1.comp hpair (by
      intro u hu
      exact hu)
  have hVfun : ContDiffOn Real ∞ Vloc Umod := by
    simpa only [Vloc] using hsymm.snd
  have hVsec : ContMDiffOn 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (T% VTan) Umod := by
    exact contMDiffOn_vectorSpace_iff_contDiffOn.mpr (by simpa only [VTan] using hVfun)
  obtain ⟨Vexts, hVexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := 𝓘(Real, E)) (F := E) (V := TangentSpace 𝓘(Real, E))
    (n := (⊤ : ℕ∞)) (s := fun _ : Unit => VTan)
    (u := Umod) (p := z) (fun _ => hVsec) hUopen hzU
  let Vext : Cₛ^∞⟮𝓘(Real, E); E,
      (TangentSpace 𝓘(Real, E) : E → Type _)⟯ := Vexts ()
  have hVext : (fun u : E => Vext u) =ᶠ[nhds z] Vloc := by
    filter_upwards [hVexts] with u hu using hu ()
  let S : Set Y.M := (fun y : Y.M => (y, pt)) ⁻¹' B.dom
  have hSopen : IsOpen S := by
    change IsOpen ((fun y : Y.M => (y, pt)) ⁻¹' B.hom.target)
    exact B.hom.open_target.preimage (continuous_id.prodMk continuous_const)
  have htransport := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hpairDom : Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) Y x (z, xi) ∈ B.dom := by
    rw [← htransport.2.1]
    refine ⟨(z, xi), hw, ?_⟩
    exact Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.normalPairHome_apply (I := I) Y x (z, xi)
  have hyS : y0 ∈ S := by
    with_unfolding_all
      exact hpairDom
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact hy
  have hZsec : ContMDiffOn I I.tangent ∞
      (T% Zloc) S :=
    B.inv_vector_contMDiffOn_at_fixed_target hdom
  obtain ⟨Zexts, hZexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => Zloc)
    (u := S) (p := y0) (fun _ => hZsec) hSopen hyS
  let Zext : Cₛ^∞⟮I; E, (TangentSpace I : Y.M → Type _)⟯ := Zexts ()
  have hZext : (fun y : Y.M => Zext y) =ᶠ[nhds y0]
      Zloc := by
    filter_upwards [hZexts] with y hy using hy ()
  let UQ := Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) Y x
  let WQ := Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarterImage (I := I) Y x
  let : SigmaCompactSpace UQ := (letI := (Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) Y x).2.locallyCompactSpace;
    sigmaCompactSpace_of_locallyCompact_secondCountable)
  let : SigmaCompactSpace WQ := Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarterImageSigma (I := I) Y x
  let zQ : UQ := ⟨z, hzQ⟩
  let Phi := Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarterDiffeo (I := I) Y x
  have hback : Filter.Tendsto (fun a : WQ => ((Phi.symm a : UQ) : E))
      (nhds (Phi zQ)) (nhds z) := by
    have hc : ContinuousAt (fun a : WQ => ((Phi.symm a : UQ) : E))
        (Phi zQ) :=
      (continuous_subtype_val.comp Phi.symm.continuous).continuousAt
    have hz : ((Phi.symm (Phi zQ) : UQ) : E) = z := by
      simpa only [zQ] using congrArg Subtype.val (Phi.symm_apply_apply zQ)
    rw [← hz]
    exact hc
  have hfront : Filter.Tendsto (fun a : WQ => (a : Y.M))
      (nhds (Phi zQ)) (nhds y0) := by
    have hc : ContinuousAt (fun a : WQ => (a : Y.M)) (Phi zQ) :=
      continuous_subtype_val.continuousAt
    with_unfolding_all
      exact hc
  have hEq :
      (fun a : WQ =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection (I := I) WQ Zext a) =ᶠ[
        nhds (Phi zQ)]
      (fun a : WQ =>
        DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
          (I := 𝓘(Real, E)) (J := I) Phi
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
            (I := 𝓘(Real, E)) UQ Vext) a) := by
    filter_upwards [hfront.eventually hZext, hback.eventually hVext,
      hback.eventually (hUopen.mem_nhds hzU)] with a haZ haV haU
    let u : UQ := Phi.symm a
    have hau : Phi u = a := Phi.apply_symm_apply a
    rw [← hau] at haZ ⊢
    simp only [DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection_apply,
      DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross_apply_at_image]
    rw [haZ, haV]
    have hInv := htransport.2.2 (((u : E), xi)) haU
    have hfst := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.symm_fst_eq (I := I) Y hcomplete hconn x he hf haU
    have hInv' : B.inv (Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) Y x ((u : E), xi)) =
        Compactness.CheegerGromov.NormalCoordinates.Phase.normalTangent (I := I) Y x ((u : E), (e.symm ((u : E), xi)).2) := by
      rw [hInv]
      congr 1
      exact Prod.ext hfst rfl
    change (B.inv (Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) Y x ((u : E), xi))).snd =
      mfderiv 𝓘(Real, E) I (Phi : UQ → WQ) u (Vloc (u : E))
    rw [hInv']
    change mfderiv 𝓘(Real, E) I
        (fun a : E => expMapDiffeo (I := I) Y.metric x a) (u : E)
        (Vloc (u : E)) = _
    exact (Compactness.CheegerGromov.NormalCoordinates.Metric.quarterDiffeo_mfd (I := I) Y x u (Vloc (u : E))).symm
  have hmap := Compactness.CheegerGromov.NormalCoordinates.Metric.normal_cov_map (I := I) Y x Vext Zext zQ v hEq
  have hVlocAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (hVsec.contMDiffAt (hUopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hVextAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E))
      (T% fun u : E => Vext u) z :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsrc := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := 𝓘(Real, E)) (M := E) (Compactness.CheegerGromov.NormalCoordinates.Metric.normalTotal (I := I) Y x)
    hVextAt hVlocAt hVext
  have hZlocAt : MDifferentiableAt I I.tangent
      (T% Zloc) y0 :=
    (hZsec.contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hZextAt : MDifferentiableAt I I.tangent
      (T% fun y : Y.M => Zext y) y0 :=
    Zext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := I) (M := Y.M) Y.metric hZextAt hZlocAt hZext
  rw [hsrc, htgt] at hmap
  with_unfolding_all
    exact hmap

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.hess_inv_coord
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) hcomplete x q δ e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x)
    (v w : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E => expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp w) =
      -Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z)
          (((DifferentialGeometry.Geometry.Curvature.metricCov
            (I := 𝓘(Real, E)) (M := E)
            (Compactness.CheegerGromov.NormalCoordinates.Metric.normalTotal (I := I) (X.obj k) x)).toFun
            (fun u : E => (tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) u).symm (e.symm (u, xi)).2) z)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z).symm v))) w := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let B := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete x hq he
  let pt : (X.obj k).M :=
    expMapDiffeo (I := I) (X.obj k).metric x xi
  let y0 : (X.obj k).M :=
    expMapDiffeo (I := I) (X.obj k).metric x z
  let dExp := mfderiv 𝓘(Real, E) I
    (fun u : E => expMapDiffeo (I := I) (X.obj k).metric x u) z
  let Vloc : (u : E) → TangentSpace 𝓘(Real, E) u := fun u =>
    show TangentSpace 𝓘(Real, E) u from (e.symm (u, xi)).2
  let K : E :=
    ((DifferentialGeometry.Geometry.Curvature.metricCov
      (I := 𝓘(Real, E)) (M := E)
      (Compactness.CheegerGromov.NormalCoordinates.Metric.normalTotal (I := I) (X.obj k) x)).toFun Vloc z) v
  let Z : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((Distance.continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y0 ∈ S := by
    with_unfolding_all
      exact hpairs
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact (Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp (by
        with_unfolding_all
          exact hy)).choose_spec.1
  have hZat : MDifferentiableAt I I.tangent (T% Z) y0 :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt (hSopen.mem_nhds hyS)).mdifferentiableAt
      (by simp)
  have hneg :
      (leviCivitaConnection (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dExp v) =
        -(leviCivitaConnection (I := I) (X.obj k).metric).toFun Z y0 (dExp v) := by
    have hsmul :=
      (leviCivitaConnection (I := I) (X.obj k).metric).isCovariantDerivativeOnUniv.smul_const
        (-1 : Real) hZat
    have happ := congrArg (fun A => A (dExp v)) hsmul
    have hZneg : (-1 : Real) • Z = fun y => -Z y := by
      funext y
      simp
    rw [← hZneg]
    simpa using happ
  have hhess := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.hess_half_inv (I := I) hb k hcomplete hconn x hq he hf
    (dExp v) (dExp w) hρ hρq hρmetric hρexp hpairs
  have hcov := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.inv_cov_coord (I := I) (X.obj k) hcomplete hconn x
    hq he hf hw hzQ v
  have hcov' :
      (leviCivitaConnection (I := I) (X.obj k).metric).toFun Z y0 (dExp v) =
        dExp K := by
    with_unfolding_all
      exact hcov.symm
  have hmain :
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y0 (dExp v) (dExp w) =
      -Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z K w := by
    calc
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) y0 (dExp v) (dExp w) =
        (X.obj k).metric.inner y0
          ((leviCivitaConnection (I := I) (X.obj k).metric).toFun
            (fun y => -Z y) y0 (dExp v)) (dExp w) := by
              simpa only [B, Z, y0, pt] using hhess
      _ = (X.obj k).metric.inner y0
          (-(leviCivitaConnection (I := I) (X.obj k).metric).toFun
            Z y0 (dExp v)) (dExp w) := by rw [hneg]
      _ = -((X.obj k).metric.inner y0
          ((leviCivitaConnection (I := I) (X.obj k).metric).toFun
            Z y0 (dExp v)) (dExp w)) := by
              rw [ContinuousLinearMap.map_neg, neg_apply]
      _ = -((X.obj k).metric.inner y0 (dExp K) (dExp w)) := by
              rw [hcov']
      _ = -Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z K w := by
              rw [Compactness.CheegerGromov.NormalCoordinates.Metric.normal_coord_metric_apply (I := I)]
  with_unfolding_all
    exact hmain

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.inv_cov_expand
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) hcomplete x q δ e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z)
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (Compactness.CheegerGromov.NormalCoordinates.Metric.normalTotal (I := I) (X.obj k) x)).toFun
          (fun u : E => (tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) u).symm (e.symm (u, xi)).2) z)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) z).symm v)) =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        Geodesic.Equation.koszulVec
          ((hb.metric_equiv k x).coercive hzMetric)
          (fderiv Real (Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x) z)
          v (e.symm (z, xi)).2 := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let V : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => V u
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) (X.obj k) x (e a) =
        Exponential.Variation.Smoothness.diagExp (I := I) (X.obj k).metric
          (Compactness.CheegerGromov.NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k))
          (Compactness.CheegerGromov.NormalCoordinates.Phase.normalTangent (I := I) (X.obj k) x a) at heData
  have hInvAt : ContDiffAt Real ∞ (e.symm : E × E → E × E) (z, xi) :=
    (heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)
  have hpair : ContDiffAt Real ∞ (fun u : E => (u, xi)) z :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hVcd : ContDiffAt Real ∞ V z := by
    with_unfolding_all
      exact (hInvAt.comp z hpair).snd
  have hVmd : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by simpa only [VTan] using hVcd)).mdifferentiableAt (by simp)
  have hzQuarter : z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x / 4) := by
    exact hzQ
  have hcov := Compactness.CheegerGromov.NormalCoordinates.Metric.normal_cov_eq_fderiv (I := I) (X.obj k) x z hzQuarter
    ((hb.metric_equiv k x).coercive hzMetric) V hVmd v
  simpa only [V, VTan, DifferentialGeometry.Geometry.Curvature.metricCov] using hcov

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) hcomplete x q δ e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 - 4 * (eta : Real) -
        12 * hb.metricC 1 * (q : Real)) *
        Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let V : E → E := fun u ↦ (e.symm (u, xi)).2
  let A : E →L[Real] E := fderiv Real V z
  let K : E := Geodesic.Equation.koszulVec
    ((hb.metric_equiv k x).coercive hzMetric)
    (fderiv Real (Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x) z)
    v (e.symm (z, xi)).2
  let g : E →L[Real] E →L[Real] Real :=
    Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      Compactness.CheegerGromov.NormalCoordinates.Phase.normalPair (I := I) (X.obj k) x (e a) =
        Exponential.Variation.Smoothness.diagExp (I := I) (X.obj k).metric
          (Compactness.CheegerGromov.NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k))
          (Compactness.CheegerGromov.NormalCoordinates.Phase.normalTangent (I := I) (X.obj k) x a) at heData
  have hInvDiff : DifferentiableAt Real
      (e.symm : E × E → E × E) (z, xi) :=
    ((heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hAop : ‖A + ContinuousLinearMap.id Real E‖ ≤ (eta : Real) := by
    simpa only [A, V] using PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds hw) hInvDiff
  have hAeval :
      ‖(A + ContinuousLinearMap.id Real E) v‖ ≤ (eta : Real) * ‖v‖ :=
    (A + ContinuousLinearMap.id Real E).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hAop (norm_nonneg v))
  have hpre : e.symm (z, xi) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hpreNorm : ‖e.symm (z, xi)‖ < (q : Real) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpre
  have hVnorm : ‖(e.symm (z, xi)).2‖ ≤ (q : Real) :=
    (norm_snd_le (e.symm (z, xi))).trans hpreNorm.le
  have hKnorm : ‖K‖ ≤ 3 * hb.metricC 1 * ‖v‖ * (q : Real) := by
    with_unfolding_all
      refine (hb.koszul_vec_norm_le k x hzMetric v
        (e.symm (z, xi)).2).trans ?_
    exact mul_le_mul_of_nonneg_left hVnorm
      (mul_nonneg
        (mul_nonneg (by norm_num) (hb.metricC_nonneg 1)) (norm_nonneg v))
  have hquad := hb.metric_equiv k x z hzMetric v
  have hg0 : 0 ≤ g v v := by
    dsimp only [g]
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  have hvSq : ‖v‖ ^ 2 ≤ 2 * g v v := by
    dsimp only [g]
    nlinarith [hquad.1]
  have hAabs :
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
        4 * (eta : Real) * g v v := by
    calc
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
          2 * ‖(A + ContinuousLinearMap.id Real E) v‖ * ‖v‖ := by
            dsimp only [g]
            exact Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricEquivOn.abs_apply_le
              (hb.metric_equiv k x) hzMetric _ _
      _ ≤ 2 * ((eta : Real) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ 4 * (eta : Real) * g v v := by
        have heta0 : 0 ≤ (eta : Real) := NNReal.coe_nonneg eta
        nlinarith
  have hKabs : |g K v| ≤ 12 * hb.metricC 1 * (q : Real) * g v v := by
    calc
      |g K v| ≤ 2 * ‖K‖ * ‖v‖ := by
        dsimp only [g]
        exact Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricEquivOn.abs_apply_le
          (hb.metric_equiv k x) hzMetric _ _
      _ ≤ 2 * (3 * hb.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ := by
        gcongr
      _ ≤ 12 * hb.metricC 1 * (q : Real) * g v v := by
        have hC0 := hb.metricC_nonneg 1
        have hq0 : 0 ≤ (q : Real) := NNReal.coe_nonneg q
        calc
          2 * (3 * hb.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ =
              6 * hb.metricC 1 * (q : Real) * ‖v‖ ^ 2 := by ring
          _ ≤ 6 * hb.metricC 1 * (q : Real) * (2 * g v v) := by
            gcongr
          _ = 12 * hb.metricC 1 * (q : Real) * g v v := by ring
  have hdecomp :
      -g (A v + K) v =
        g v v - g ((A + ContinuousLinearMap.id Real E) v) v - g K v := by
    have hAg : g (A v) v =
        g ((A + ContinuousLinearMap.id Real E) v) v - g v v := by
      have hsum : (A + ContinuousLinearMap.id Real E) v = A v + v := by
        simp only [add_apply, ContinuousLinearMap.id_apply]
      rw [hsum, map_add, add_apply]
      ring
    calc
      -g (A v + K) v = -(g (A v) v + g K v) := by
        rw [map_add, add_apply]
      _ = -(g ((A + ContinuousLinearMap.id Real E) v) v -
          g v v + g K v) := by rw [hAg]
      _ = g v v - g ((A + ContinuousLinearMap.id Real E) v) v -
          g K v := by ring
  have hhess := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.hess_inv_coord (I := I) hb k hcomplete hconn x hq he hf
    hw hzQ v v hρ hρq hρmetric hρexp hpairs
  have hcov := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.inv_cov_expand (I := I) hb k hcomplete x he hw hzQ
    hzMetric v
  have hhess' :
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist
            (expMapDiffeo (I := I) (X.obj k).metric x xi))
          (expMapDiffeo (I := I) (X.obj k).metric x z)
          (mfderiv 𝓘(Real, E) I
            (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z v)
          (mfderiv 𝓘(Real, E) I
            (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z v) =
        -g (A v + K) v := by
    rw [hhess, hcov]
  rw [hhess', hdecomp]
  have hAupper : g ((A + ContinuousLinearMap.id Real E) v) v ≤
      4 * (eta : Real) * g v v := (le_abs_self _).trans hAabs
  have hKupper : g K v ≤
      12 * hb.metricC 1 * (q : Real) * g v v :=
    (le_abs_self _).trans hKabs
  nlinarith

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound_one_sixth
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) hcomplete x q δ e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x)) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) (X.obj k).metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius k x →
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) (X.obj k).metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) (X.obj k).metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 / 6 : Real) *
        Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) (X.obj k).metric x xi))
        (expMapDiffeo (I := I) (X.obj k).metric x z)
        (dExp v) (dExp v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  have hlower := Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound (I := I) hb k hcomplete hconn x hq he hf
    happrox hw hzQ hzMetric v hρ hρq hρmetric hρexp hpairs
  have hqReal : 0 < (q : Real) := by exact_mod_cast hq
  have hqCoef : 12 * hb.metricC 1 * (q : Real) ≤ (2 / 3 : Real) := by
    refine le_of_mul_le_mul_right ?_ hqReal
    nlinarith [hqAcc]
  have hetaReal : (eta : Real) < (1 / 24 : Real) := by
    exact_mod_cast heta
  have hcoef : (1 / 6 : Real) ≤
      1 - 4 * (eta : Real) - 12 * hb.metricC 1 * (q : Real) := by
    nlinarith
  have hquad := hb.metric_equiv k x z hzMetric v
  have hg0 : 0 ≤ Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z v v :=
    (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans hlower

end IsNormalDiag

end Comparison.Hessian

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

namespace Comparison.Hessian

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped BigOperators ContDiff _root_.Manifold NNReal _root_.Topology
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def constSeq (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) :
    PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj _ := Y

theorem hessian_halfSqDist_lower_bound
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) (constSeq Y))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q δ e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) Y x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius 0 x)) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius 0 x →
    ρ / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius (I := I) Y.metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 - 4 * (eta : Real) -
        12 * hb.metricC 1 * (q : Real)) *
        Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) Y x z v v ≤
      hessFun (I := I) Y.metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) Y.metric x xi))
        (expMapDiffeo (I := I) Y.metric x z)
        (dExp v) (dExp v) := by
  exact Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound (X := constSeq Y) (k := 0)
    hb hcomplete hconn x hq he hf happrox hw hzQ hzMetric v

theorem hessian_halfSqDist_sixth
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hb : Compactness.CheegerGromov.NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) (constSeq Y))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q δ e)
    (hf : Compactness.CheegerGromov.NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ Compactness.CheegerGromov.NormalCoordinates.Metric.normalQuarter (I := I) Y x)
    (hzMetric : z ∈ Metric.ball (0 : E) (hb.radius 0 x)) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    letI : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    let dExp := mfderiv 𝓘(Real, E) I
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ hb.radius 0 x →
    ρ / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius (I := I) Y.metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 / 6 : Real) * Compactness.CheegerGromov.NormalCoordinates.Metric.normalCoordMetric (I := I) Y x z v v ≤
      hessFun (I := I) Y.metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) Y.metric x xi))
        (expMapDiffeo (I := I) Y.metric x z)
        (dExp v) (dExp v) := by
  exact Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound_one_sixth (X := constSeq Y) (k := 0)
    hb hcomplete hconn x hq he hf happrox heta hqAcc hw hzQ hzMetric v

end Comparison.Hessian

end DifferentialGeometry.Geometry

section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry
namespace Comparison.Hessian


open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem intrinsicJacobi_endpoint_deriv_le_of_nonneg_curvature
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (L : Real)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (huw : g.inner p u w = 0)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      Variation.Curve.arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        Variation.Curve.arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      ∀ Z : TangentSpace I
          (intrinsicGeodesic (I := I) g hEnorm p u t),
        0 ≤ metricRm04StandardAt (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) Z
          (ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t) Z) :
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let J := Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w
    g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) ≤
      g.inner (γ L) (J L) (J L) / L := by
  classical
  let : TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _)) := inferInstance
  dsimp only
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let J := Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u w
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hgeo : Geodesic.Equation.IsGeodesic (I := I) g γ := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hunit0 : g.inner (γ 0) (ParallelTransport.curveVelocity (I := I) γ 0) (ParallelTransport.curveVelocity (I := I) γ 0) = 1 :=
    (Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 0).trans hu
  obtain ⟨F, hFdiff, hFpar, hFON, hFperp, hFbundle⟩ :=
    exists_parallel_perp_frame (I := I) g γ hγ hL (hgeo.isGeodesicOn (Icc 0 L)) hunit0
  let e : Fin (Module.finrank Real E - 1) → ∀ t, TangentSpace I (γ t) := fun i => (F i).toFun
  let c := perpCoeff (I := I) g e J L
  let z : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) := fun t => (t / L) • c
  let dz : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) := fun _ => (1 / L) • c
  have hz : ContDiff Real ∞ z := (contDiff_id.div_const L).smul_const c
  have hdz : deriv z = dz := by
    funext t
    exact (((hasDerivAt_id t).div_const L).smul_const c).deriv
  have hbound := intrinsicJacobi_endpoint_indexForm_le_of_minimizing
    (I := I) g hEnorm p u w L hL hu huw hmin e hFdiff hFpar hFON hFperp hFbundle
    (fun t => t / L) (contDiff_id.div_const L) (by simp) (div_self hL.ne')
  dsimp only at hbound
  have hidx := perpLift_indexForm (I := I) g γ e z z 0 L
    (fun t _ => hz.differentiable (by simp) t) (fun t _ => hz.differentiable (by simp) t)
    (fun i t ht => hFdiff i t (by simpa [uIcc_of_le hL.le] using ht))
    (fun i t ht => hFpar i t (by simpa [uIcc_of_le hL.le] using ht))
    (fun t ht => hFON t (by simpa [uIcc_of_le hL.le] using ht))
  rw [hdz] at hidx
  have hbound' : g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) ≤
      DifferentialGeometry.Analysis.ODE.indexForm (perpCurvOp (I := I) g γ e) 0 L z dz z dz :=
    hbound.trans_eq hidx
  have hnorm : inner Real c c = g.inner (γ L) (J L) (J L) := by
    have hspeed : 0 < g.inner (γ L) (ParallelTransport.curveVelocity (I := I) γ L) (ParallelTransport.curveVelocity (I := I) γ L) := by
      have heq : g.inner (γ L) (ParallelTransport.curveVelocity (I := I) γ L) (ParallelTransport.curveVelocity (I := I) γ L) = 1 :=
        (Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u L).trans hu
      rw [heq]
      exact zero_lt_one
    have hperp : g.inner (γ L) (J L) (ParallelTransport.curveVelocity (I := I) γ L) = 0 := by
      rw [g.symm]
      exact Exponential.Variation.intrinsicJacobi_perp_ne (I := I) g hEnorm p u w hL.ne' huw
    have hlift := perpLift_coeff (I := I) g e J L (by rw [Fintype.card_fin]) hspeed
      (fun i => hFperp L ⟨hL.le, le_rfl⟩ i) hperp
      (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
    have hinner := perpLift_inner (I := I) g e c c L (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
    change g.inner (γ L) (perpFrameLift (I := I) e (perpCoeff (I := I) g e J) L)
      (perpFrameLift (I := I) e (perpCoeff (I := I) g e J) L) = inner Real c c at hinner
    rw [hlift] at hinner
    exact hinner.symm
  have hcurv (t) (ht : t ∈ Icc (0 : Real) L) :
      0 ≤ inner Real (perpCurvOp (I := I) g γ e t (z t)) (z t) := by
    rw [perpCurv_inner (I := I) g γ e (z t) (z t) t]
    have : (leviCivitaConnection (I := I) g).ContMDiffCovariantDerivative ∞ := by
      infer_instance
    change 0 ≤ g.inner (γ t)
      ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
        (perpFrameLift (I := I) e z t) (ParallelTransport.curveVelocity (I := I) γ t) (ParallelTransport.curveVelocity (I := I) γ t))
      (perpFrameLift (I := I) e z t)
    rw [g.symm]
    have hriem := eq_inner_riem (I := I) g (γ t)
      (perpFrameLift (I := I) e z t) (ParallelTransport.curveVelocity (I := I) γ t)
      (ParallelTransport.curveVelocity (I := I) γ t) (perpFrameLift (I := I) e z t)
    rw [← hriem]
    exact hsec t ht _
  have hint : IntervalIntegrable (DifferentialGeometry.Analysis.ODE.indexIntegrand
      (perpCurvOp (I := I) g γ e) z dz z dz) MeasureTheory.volume 0 L :=
    DifferentialGeometry.Analysis.ODE.intInt_indexIntegrand
      (perpCurv_smooth (I := I) g γ hγ e hFbundle).continuous.continuousOn
      hz.continuous.continuousOn continuousOn_const hz.continuous.continuousOn continuousOn_const
  have hmono := intervalIntegral.integral_mono_on hL.le hint
    (intervalIntegrable_const (c := (1 / L) ^ 2 * inner Real c c))
    (fun t ht => by
      dsimp only [DifferentialGeometry.Analysis.ODE.indexIntegrand, dz]
      rw [real_inner_smul_left, real_inner_smul_right]
      rw [pow_two, mul_assoc]
      exact sub_le_self _ (hcurv t ht))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have halg : L * ((1 / L) ^ 2 * inner Real c c) = g.inner (γ L) (J L) (J L) / L := by
    rw [hnorm]
    field_simp
  rw [halg] at hmono
  exact hbound'.trans hmono

theorem bilinear_le_of_orthogonal_decomposition
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    (Q : F →L[Real] F →L[Real] Real)
    (T : F →ₗ[Real] F →ₗ[Real] Real)
    (Y Z V : F) (a L : Real)
    (hY : Y = Z + a • V) (hL : 0 < L)
    (hZZ : T Z Z ≤ Q Z Z / L)
    (hZV : T Z V = 0) (hVZ : T V Z = 0) (hVV : T V V = 0)
    (hQZV : Q Z V = 0) (hQVZ : Q V Z = 0) (hQVV : 0 ≤ Q V V) :
    T Y Y ≤ Q Y Y / L := by
  have hT : T Y Y = T Z Z := by
    rw [hY]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZV, hVZ, hVV, smul_zero, add_zero]
  have hQ : Q Y Y = Q Z Z + a ^ 2 * Q V V := by
    rw [hY]
    simp only [map_add, map_smul, add_apply, smul_apply, hQZV, hQVZ,
      smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [pow_two, mul_assoc]
  have hnorm : Q Z Z ≤ Q Y Y := by
    rw [hQ]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) hQVV)
  exact hT.trans_le (hZZ.trans ((div_le_div_iff_of_pos_right hL).2 hnorm))


end Comparison.Hessian
end DifferentialGeometry.Geometry

end

end

end
