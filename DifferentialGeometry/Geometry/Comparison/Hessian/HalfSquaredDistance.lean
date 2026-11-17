module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.InverseDistance
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle _root_.Manifold Set TopologicalSpace
open scoped BigOperators ContDiff _root_.Manifold NNReal _root_.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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

theorem inv_cov_coord
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : IsNormalDiag (I := I) Y hcomplete hconn x q delta e)
    (hf : NormalDiagFence (I := I) Y x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) Y x) (v : E) :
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
    let B := toBranch (I := I) Y hcomplete hconn x hq he
    mfderiv 𝓘(Real, E) I
        (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (normalTotal (I := I) Y x)).toFun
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
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  dsimp only
  let B := toBranch (I := I) Y hcomplete hconn x hq he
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
      normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x a) at heData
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
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hpairDom : normalPair (I := I) Y x (z, xi) ∈ B.dom := by
    rw [← htransport.2.1]
    refine ⟨(z, xi), hw, ?_⟩
    exact normalPairHome_apply (I := I) Y x (z, xi)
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
  let UQ := normalQuarter (I := I) Y x
  let WQ := normalQuarterImage (I := I) Y x
  let : SigmaCompactSpace UQ := (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
    sigmaCompactSpace_of_locallyCompact_secondCountable)
  let : SigmaCompactSpace WQ := normalQuarterImageSigma (I := I) Y x
  let zQ : UQ := ⟨z, hzQ⟩
  let Phi := normalQuarterDiffeo (I := I) Y x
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
    have hfst := symm_fst_eq (I := I) Y hcomplete hconn x he hf haU
    have hInv' : B.inv (normalPair (I := I) Y x ((u : E), xi)) =
        normalTangent (I := I) Y x ((u : E), (e.symm ((u : E), xi)).2) := by
      rw [hInv]
      congr 1
      exact Prod.ext hfst rfl
    change (B.inv (normalPair (I := I) Y x ((u : E), xi))).snd =
      mfderiv 𝓘(Real, E) I (Phi : UQ → WQ) u (Vloc (u : E))
    rw [hInv']
    change mfderiv 𝓘(Real, E) I
        (fun a : E => expMapDiffeo (I := I) Y.metric x a) (u : E)
        (Vloc (u : E)) = _
    exact (quarterDiffeo_mfd (I := I) Y x u (Vloc (u : E))).symm
  have hmap := normal_cov_map (I := I) Y x Vext Zext zQ v hEq
  have hVlocAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (hVsec.contMDiffAt (hUopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hVextAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E))
      (T% fun u : E => Vext u) z :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsrc := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := 𝓘(Real, E)) (M := E) (normalTotal (I := I) Y x)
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

theorem hess_inv_coord
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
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
      MetricComplete.complete (I := I) (X.obj k) hcomplete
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
      -normalCoordMetric (I := I) (X.obj k) x z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z)
          (((DifferentialGeometry.Geometry.Curvature.metricCov
            (I := 𝓘(Real, E)) (M := E)
            (normalTotal (I := I) (X.obj k) x)).toFun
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
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let B := toBranch (I := I) (X.obj k) hcomplete hconn x hq he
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
      (normalTotal (I := I) (X.obj k) x)).toFun Vloc z) v
  let Z : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y0 ∈ S := by
    with_unfolding_all
      exact hpairs
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    exact (inv_is_min (I := I) hb k hcomplete hconn x hq he hf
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
  have hhess := hess_half_inv (I := I) hb k hcomplete hconn x hq he hf
    (dExp v) (dExp w) hρ hρq hρmetric hρexp hpairs
  have hcov := inv_cov_coord (I := I) (X.obj k) hcomplete hconn x
    hq he hf hw hzQ v
  have hcov' :
      (leviCivitaConnection (I := I) (X.obj k).metric).toFun Z y0 (dExp v) =
        dExp K := by
    with_unfolding_all
      exact hcov.symm
  have hmain :
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y0 (dExp v) (dExp w) =
      -normalCoordMetric (I := I) (X.obj k) x z K w := by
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
      _ = -normalCoordMetric (I := I) (X.obj k) x z K w := by
              rw [normal_coord_metric_apply (I := I)]
  with_unfolding_all
    exact hmain

theorem inv_cov_expand
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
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
          (normalTotal (I := I) (X.obj k) x)).toFun
          (fun u : E => (tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) u).symm (e.symm (u, xi)).2) z)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) z).symm v)) =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        MetricKoszul.koszulVec
          ((hb.metric_equiv k x).coercive hzMetric)
          (fderiv Real (normalCoordMetric (I := I) (X.obj k) x) z)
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
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let V : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => V u
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a) at heData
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
  have hcov := normal_cov_eq_fderiv (I := I) (X.obj k) x z hzQuarter
    ((hb.metric_equiv k x).coercive hzMetric) V hVmd v
  simpa only [V, VTan, DifferentialGeometry.Geometry.Curvature.metricCov] using hcov

theorem halfSqDist_hess_lower_bound
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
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
      MetricComplete.complete (I := I) (X.obj k) hcomplete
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
        normalCoordMetric (I := I) (X.obj k) x z v v ≤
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
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  let V : E → E := fun u ↦ (e.symm (u, xi)).2
  let A : E →L[Real] E := fderiv Real V z
  let K : E := MetricKoszul.koszulVec
    ((hb.metric_equiv k x).coercive hzMetric)
    (fderiv Real (normalCoordMetric (I := I) (X.obj k) x) z)
    v (e.symm (z, xi)).2
  let g : E →L[Real] E →L[Real] Real :=
    normalCoordMetric (I := I) (X.obj k) x z
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a) at heData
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
            exact NormalCoordMetricEquivOn.abs_apply_le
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
        exact NormalCoordMetricEquivOn.abs_apply_le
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
  have hhess := hess_inv_coord (I := I) hb k hcomplete hconn x hq he hf
    hw hzQ v v hρ hρq hρmetric hρexp hpairs
  have hcov := inv_cov_expand (I := I) hb k hcomplete hconn x he hw hzQ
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

theorem halfSqDist_hess_lower_bound_one_sixth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) (X.obj k) x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) (X.obj k) x)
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
      MetricComplete.complete (I := I) (X.obj k) hcomplete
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
        normalCoordMetric (I := I) (X.obj k) x z v v ≤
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
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρ hρq hρmetric hρexp hpairs
  have hlower := halfSqDist_hess_lower_bound (I := I) hb k hcomplete hconn x hq he hf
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
  have hg0 : 0 ≤ normalCoordMetric (I := I) (X.obj k) x z v v :=
    (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans hlower

end IsNormalDiag

end CheegerGromovCompactness

open DifferentialGeometry.CheegerGromovCompactness

namespace Geometry.Riemannian

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped BigOperators ContDiff _root_.Manifold NNReal _root_.Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def constSeq (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) :
    PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj _ := Y

theorem hessian_halfSqDist_lower_bound
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hb : NormalCoordMetricBounds (I := I) (constSeq Y))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) Y x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) Y x)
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
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) Y.metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 - 4 * (eta : Real) -
        12 * hb.metricC 1 * (q : Real)) *
        normalCoordMetric (I := I) Y x z v v ≤
      hessFun (I := I) Y.metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) Y.metric x xi))
        (expMapDiffeo (I := I) Y.metric x z)
        (dExp v) (dExp v) := by
  exact IsNormalDiag.halfSqDist_hess_lower_bound (X := constSeq Y) (k := 0)
    hb hcomplete hconn x hq he hf happrox hw hzQ hzMetric v

theorem hessian_halfSqDist_sixth
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hb : NormalCoordMetricBounds (I := I) (constSeq Y))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (x : Y.M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) Y x q e)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target)
    (hzQ : z ∈ normalQuarter (I := I) Y x)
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
    ρ / 2 ≤ metricCoerciveExpRadius (I := I) Y.metric x →
    max
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x z))
      (riemannianEDist I x
        (expMapDiffeo (I := I) Y.metric x xi)) <
        ENNReal.ofReal (ρ / 2) →
    (1 / 6 : Real) * normalCoordMetric (I := I) Y x z v v ≤
      hessFun (I := I) Y.metric
        (CenterOfMass.halfSqDist
          (expMapDiffeo (I := I) Y.metric x xi))
        (expMapDiffeo (I := I) Y.metric x z)
        (dExp v) (dExp v) := by
  exact IsNormalDiag.halfSqDist_hess_lower_bound_one_sixth (X := constSeq Y) (k := 0)
    hb hcomplete hconn x hq he hf happrox heta hqAcc hw hzQ hzMetric v

end Geometry.Riemannian

end DifferentialGeometry

end
