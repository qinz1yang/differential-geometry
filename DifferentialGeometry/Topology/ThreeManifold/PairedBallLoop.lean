module

public import DifferentialGeometry.Topology.ThreeManifold.PairedBallDistinctLocalMaps
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing
public import DifferentialGeometry.Topology.Manifold.ClosedOrientedPullback
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.CoreOrientationTransport
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Smooth
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Pullback
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.ConnectedSumOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.LocalMaps
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.StandardModel
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.PositiveModel
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.ConnectedSumTopology
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.RetainedChart
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.CollarAbsorption

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric

section mergeSmoothTransport

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
abbrev ThreeManifold.PairedBallLoop.SmoothTransport.E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (c d : OrientedBallChart M.toClosedOrientedManifold) (c' d' : OrientedBallChart N.toClosedOrientedManifold)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (a : BoundaryAttachment) (F : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold N.toClosedOrientedManifold)
  (hc : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.SmoothTransport.E3) 2, F.val (c.chart x) = c'.chart x)
  (hd : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.SmoothTransport.E3) 2, F.val (d.chart x) = d'.chart x)
  (s : SmoothSelfAttachment c' d' hcd' a)

def SmoothSelfAttachment.pullback : SmoothSelfAttachment c d hcd a := by
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.SmoothTransport.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' a.val.toHomeomorph) := s.charts
  let _ : IsManifold (𝓡 3) ∞ (ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' a.val.toHomeomorph) := s.smooth
  let H := ThreeManifold.SelfAttachment.homeomorphOfChartTransport c.toBallChart d.toBallChart c'.toBallChart d'.toBallChart
    hcd hcd' F.val.toHomeomorph hc hd a.val.toHomeomorph
  let Q := s.toConnectedClosedOrientedManifold.pullback H
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.SmoothTransport.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := Q.charts
  let _ : IsManifold (𝓡 3) ∞ (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := Q.smooth
  let hlocal := ThreeManifold.SelfAttachment.local_maps_of_chart_transport c.toBallChart d.toBallChart
    c'.toBallChart d'.toBallChart F.val hc hd hcd hcd' a.val.toHomeomorph
    s.core_localDiffeomorph s.band_localDiffeomorph s.lower_localDiffeomorph s.upper_localDiffeomorph
  let hcore := hlocal.1
  let hband := hlocal.2.1
  let hlower := hlocal.2.2.1
  let hupper := hlocal.2.2.2
  refine {
    charts := Q.charts
    smooth := Q.smooth
    orientation := Q.orientation
    core_localDiffeomorph := hcore
    band_localDiffeomorph := hband
    lower_localDiffeomorph := hlower
    upper_localDiffeomorph := hupper
    core_preserves_orientation := ?_ }
  exact ThreeManifold.SelfAttachment.core_orientation_of_chart_transport c.toBallChart d.toBallChart c'.toBallChart d'.toBallChart
    F.val hc hd hcd hcd' a.val.toHomeomorph M.orientation N.orientation F.property s.orientation
    s.core_localDiffeomorph s.core_preserves_orientation Q.orientation
    (s.toConnectedClosedOrientedManifold.pullbackOrientedDiffeomorph H).property hcore

def SmoothSelfAttachment.pullbackEquiv : ClosedOrientedManifold.OrientedDiffeomorph
    (SmoothSelfAttachment.pullback c d c' d' hcd hcd' a F hc hd s).toConnectedClosedOrientedManifold.toClosedOrientedManifold
    s.toConnectedClosedOrientedManifold.toClosedOrientedManifold := by
  let E := s.toConnectedClosedOrientedManifold.pullbackOrientedDiffeomorph
    (ThreeManifold.SelfAttachment.homeomorphOfChartTransport c.toBallChart d.toBallChart c'.toBallChart d'.toBallChart
      hcd hcd' F.val.toHomeomorph hc hd a.val.toHomeomorph)
  exact ⟨E.val, E.property⟩

end DifferentialGeometry.Topology

end mergeSmoothTransport

section mergeConnectedSumSmooth

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
abbrev ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.PairedBallLoop.ConnectedSumSmooth.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e c d : OrientedBallChart N.toClosedOrientedManifold)
  (a b : BoundaryAttachment)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3) 2, ∃ hx,
    c'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)
  (hd' : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3) 2, ∃ hx,
    d'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩)
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (s : SmoothSelfAttachment c d hcd b)
  (e' : OrientedBallChart s.toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (he' : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd b.val.toHomeomorph ⟨e.chart x, hx⟩)

def smoothSelfAttachmentConnectedSum : SmoothSelfAttachment c' d' hcd' b := by
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd b.val.toHomeomorph) := s.charts
  let t := smoothConnectedSum M s.toConnectedClosedOrientedManifold m e' a
  let T := t.toConnectedClosedOrientedManifold
  let _ := t.charts
  let _ := t.smooth
  let H : ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph ≃ₜ T.Carrier :=
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b.val.toHomeomorph e'.toBallChart he'
  let Q := T.pullback H
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) := Q.charts
  let _ : IsManifold (𝓡 3) ∞ (ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) := Q.smooth
  let G := T.pullbackOrientedDiffeomorph H
  have hcore : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.coreInteriorInclusion c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) :=
    isLocalDiffeomorph_pullback_of_comp H _
      (selfAttachmentConnectedSumHomeomorph_core_localDiffeomorph m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he')
  have hband : IsLocalDiffeomorph ThreeManifold.PairedBallLoop.ConnectedSumSmooth.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.bandInteriorInclusion c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) :=
    isLocalDiffeomorph_pullback_of_comp H _
      (selfAttachmentConnectedSumHomeomorph_band_localDiffeomorph m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he')
  have hlower : ∀ z, IsLocalDiffeomorphAt ThreeManifold.PairedBallLoop.ConnectedSumSmooth.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.lowerCollar c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) (ThreeManifold.SelfAttachment.collarZero z) :=
    fun z => isLocalDiffeomorphAt_pullback_of_comp H _ _
      (selfAttachmentConnectedSumHomeomorph_lower_localDiffeomorph m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he' z)
  have hupper : ∀ z, IsLocalDiffeomorphAt ThreeManifold.PairedBallLoop.ConnectedSumSmooth.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.upperCollar c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) (ThreeManifold.SelfAttachment.collarZero z) :=
    fun z => isLocalDiffeomorphAt_pullback_of_comp H _ _
      (selfAttachmentConnectedSumHomeomorph_upper_localDiffeomorph m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he' z)
  refine {
    charts := Q.charts
    smooth := Q.smooth
    orientation := Q.orientation
    core_localDiffeomorph := hcore
    band_localDiffeomorph := hband
    lower_localDiffeomorph := hlower
    upper_localDiffeomorph := hupper
    core_preserves_orientation := ?_ }
  let S := smoothConnectedSum M N m e a
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3 (ConnectedSumQuotient m.toBallChart e.toBallChart a.val.toHomeomorph) := S.charts
  let _ : IsManifold (𝓡 3) ∞ (ConnectedSumQuotient m.toBallChart e.toBallChart a.val.toHomeomorph) := S.smooth
  have hcomp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (H ∘ ThreeManifold.SelfAttachment.coreInteriorInclusion c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph) :=
    selfAttachmentConnectedSumHomeomorph_core_localDiffeomorph m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he'
  exact ThreeManifold.SelfAttachment.localDiffeomorph_orientation_of_comp_eq
    (ThreeManifold.SelfAttachment.coreInteriorInclusion c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph)
    (H ∘ ThreeManifold.SelfAttachment.coreInteriorInclusion c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph)
    hcore hcomp
    (Diffeomorph.refl (𝓡 3) (ThreeManifold.SelfAttachment.coreInterior c'.toBallChart d'.toBallChart) ∞)
    G.val rfl
    (S.orientation.restrictOpen (ThreeManifold.SelfAttachment.coreInterior c'.toBallChart d'.toBallChart))
    (S.orientation.restrictOpen (ThreeManifold.SelfAttachment.coreInterior c'.toBallChart d'.toBallChart))
    Q.orientation T.orientation
    (Diffeomorph.preservesOrientation_refl _)
    G.property
    (selfAttachmentConnectedSumHomeomorph_core_orientation m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he')

def smoothSelfAttachmentConnectedSumEquiv : ClosedOrientedManifold.OrientedDiffeomorph
    (smoothSelfAttachmentConnectedSum m e c d a b hec hed hcd c' d' hc' hd' hcd' s e' he').toConnectedClosedOrientedManifold.toClosedOrientedManifold
    (smoothConnectedSum M s.toConnectedClosedOrientedManifold m e' a).toConnectedClosedOrientedManifold.toClosedOrientedManifold := by
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.ConnectedSumSmooth.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd b.val.toHomeomorph) := s.charts
  let T := (smoothConnectedSum M s.toConnectedClosedOrientedManifold m e' a).toConnectedClosedOrientedManifold
  let H : ThreeManifold.SelfAttachment.Defs.Quotient c'.toBallChart d'.toBallChart hcd' b.val.toHomeomorph ≃ₜ T.Carrier :=
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b.val.toHomeomorph e'.toBallChart he'
  let E := T.pullbackOrientedDiffeomorph H
  exact ⟨E.val, E.property⟩

end DifferentialGeometry.Topology

end mergeConnectedSumSmooth

section mergeSphereLocalMaps

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

abbrev PairedBallLoop.LocalMaps.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PairedBallLoop.LocalMaps.E4 := EuclideanSpace ℝ (Fin 4)
abbrev PairedBallLoop.LocalMaps.S2 := Metric.sphere (0 : LocalMaps.E3) 1
abbrev PairedBallLoop.LocalMaps.S3 := Metric.sphere (0 : LocalMaps.E4) 1
abbrev PairedBallLoop.LocalMaps.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : PairedBallLoop.LocalMaps.S3) (a : PairedBallLoop.LocalMaps.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PairedBallLoop.LocalMaps.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = SelfAttachment.Sphere.sphereSelfAttachmentMonodromy a)
  (hJ : ContMDiff PairedBallLoop.LocalMaps.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
  (hJi : ContMDiff PairedBallLoop.LocalMaps.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))

include hJ hJi in
theorem sphereSelfAttachmentStandard_bandInterior_isLocalDiffeomorph :
    let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorph PairedBallLoop.LocalMaps.CollarModel (𝓡 3) ∞
      (SelfAttachment.bandInteriorInclusion (SelfAttachment.Sphere.stereographicSmallBallChart P)
        (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph) := by
  let _ := SelfAttachment.Sphere.sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  let F : Diffeomorph PairedBallLoop.LocalMaps.CollarModel ((𝓡 2).prod (𝓡 1)) (SelfAttachment.Sphere.SphereSelfAttachment P a) SphereTwoTimesCircle ∞ :=
    SelfAttachment.Sphere.sphereSelfAttachmentDiffeomorphSphereTwoTimesCircle P a D hI h0 h1 J hJtarget
  have h := SelfAttachment.Sphere.sphereSelfAttachmentBandInterior_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  have h1loc := DifferentialGeometry.isLocalDiffeomorph_comp F.isLocalDiffeomorph h
  have h2loc := DifferentialGeometry.isLocalDiffeomorph_comp
    sphereTwoTimesCircleModelCopy.equiv.isLocalDiffeomorph h1loc
  let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let G : Diffeomorph (𝓡 3) (𝓡 3) (SelfAttachment.Sphere.SphereSelfAttachment P a) sphereTwoTimesCircleLift.Carrier ∞ :=
    SelfAttachment.Sphere.sphereSelfAttachmentStandardDiffeomorph P a D hI h0 h1 J hJtarget
  have h3 := DifferentialGeometry.isLocalDiffeomorph_comp G.symm.isLocalDiffeomorph h2loc
  have heq : G.symm ∘ (sphereTwoTimesCircleModelCopy.equiv ∘ (F ∘ SelfAttachment.Sphere.sphereSelfAttachmentBandInterior P a)) =
      SelfAttachment.Sphere.sphereSelfAttachmentBandInterior P a := by
    funext y
    exact (SelfAttachment.Sphere.sphereSelfAttachmentStandardHomeomorph P a D hI h0 h1 J hJtarget).symm_apply_apply _
  change IsLocalDiffeomorph PairedBallLoop.LocalMaps.CollarModel (𝓡 3) ∞ (SelfAttachment.Sphere.sphereSelfAttachmentBandInterior P a)
  intro x
  exact DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm) (h3 x)

include hJ hJi in
theorem sphereSelfAttachmentStandard_coreInterior_isLocalDiffeomorph :
    let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (SelfAttachment.coreInteriorInclusion (SelfAttachment.Sphere.stereographicSmallBallChart P)
        (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph) := by
  let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let U := SelfAttachment.coreInterior (SelfAttachment.Sphere.stereographicSmallBallChart P) (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
  have hmem (x : U) : x.val ∈ SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI := by
    change x.val ∈ (SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI : Set PairedBallLoop.LocalMaps.S3)
    rw [SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage_eq P D hI h0 h1]
    exact x.property
  let f : U → SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI := fun x => ⟨x.val, hmem x⟩
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x =>
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hmem
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp
    (SelfAttachment.Sphere.sphereSelfAttachmentStandard_core_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi) hf
  have heq : SelfAttachment.Sphere.sphereSelfAttachmentCoreMap P a D hI ∘ f =
      SelfAttachment.coreInteriorInclusion (SelfAttachment.Sphere.stereographicSmallBallChart P)
        (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph := by
    funext x
    obtain ⟨hx, hval⟩ := SelfAttachment.Sphere.sphereSelfAttachmentCoreMap_eq P a D hI (f x)
    exact hval
  rwa [heq] at hcomp

private def collarProductOpen : TopologicalSpace.Opens (PairedBallLoop.LocalMaps.S2 × ℝ) :=
  ⟨univ ×ˢ ConnectedSumQuotient.collarInterval, isOpen_univ.prod ConnectedSumQuotient.collarInterval.isOpen⟩

private def collarProductDiffeomorph :
    Diffeomorph PairedBallLoop.LocalMaps.CollarModel PairedBallLoop.LocalMaps.CollarModel collarProductOpen SelfAttachment.CollarDomain ∞ where
  toFun p := (p.val.1, ⟨p.val.2, p.property.2⟩)
  invFun p := ⟨(p.1, p.2.val), mem_univ _, p.2.property⟩
  left_inv p := rfl
  right_inv p := rfl
  contMDiff_toFun := by
    apply ContMDiff.prodMk
    · exact contMDiff_fst.comp contMDiff_subtype_val
    · apply (ContMDiff.subtypeVal_comp_iff ConnectedSumQuotient.collarInterval _).mp
      exact contMDiff_snd.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff collarProductOpen _).mp
    exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

private def reverseParameter (b : PairedBallLoop.LocalMaps.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PairedBallLoop.LocalMaps.S2)
    (p : Topology.sphereMappingTorusSeamDomain) : SelfAttachment.CollarDomain :=
  (b p.val.1, ⟨-p.val.2, by
    constructor <;> linarith [p.property.2.1, p.property.2.2]⟩)

private theorem reverseParameter_isLocalDiffeomorph (b : PairedBallLoop.LocalMaps.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PairedBallLoop.LocalMaps.S2) :
    IsLocalDiffeomorph PairedBallLoop.LocalMaps.CollarModel PairedBallLoop.LocalMaps.CollarModel ∞ (reverseParameter b) := by
  let F := b.prodCongr (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  have hres := DifferentialGeometry.isLocalDiffeomorph_restrict_open Topology.sphereMappingTorusSeamDomain
    (F.isLocalDiffeomorph.isLocalDiffeomorphOn Topology.sphereMappingTorusSeamDomain)
  have hmem (p : Topology.sphereMappingTorusSeamDomain) : F p.val ∈ collarProductOpen := by
    refine ⟨mem_univ _, ?_⟩
    change -(1 / 2 : ℝ) < -p.val.2 ∧ -p.val.2 < 1 / 2
    constructor <;> linarith [p.property.2.1, p.property.2.2]
  have hloc : IsLocalDiffeomorph PairedBallLoop.LocalMaps.CollarModel PairedBallLoop.LocalMaps.CollarModel ∞
      (fun p : Topology.sphereMappingTorusSeamDomain => (⟨F p.val, hmem p⟩ : collarProductOpen)) := by
    intro p
    exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hmem (hres p)
  exact DifferentialGeometry.isLocalDiffeomorph_comp collarProductDiffeomorph.isLocalDiffeomorph hloc

theorem sphereSelfAttachmentStandard_lower_localDiffeomorph
    (hlow : (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15)) (z : PairedBallLoop.LocalMaps.S2) :
    let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorphAt PairedBallLoop.LocalMaps.CollarModel (𝓡 3) ∞
      (SelfAttachment.lowerCollar (SelfAttachment.Sphere.stereographicSmallBallChart P)
        (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph)
      (SelfAttachment.collarZero z) := by
  let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let p : Topology.sphereMappingTorusSeamDomain := ⟨(z, 0), mem_univ _, by norm_num⟩
  have hparam := reverseParameter_isLocalDiffeomorph (Diffeomorph.refl (𝓡 2) PairedBallLoop.LocalMaps.S2 ∞) p
  have hraw := SelfAttachment.Sphere.sphereSelfAttachmentStandard_lowerCollar_isLocalDiffeomorphAt
    P a D hI h0 h1 J hJtarget hlow z
  have h := DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (f := reverseParameter (Diffeomorph.refl (𝓡 2) PairedBallLoop.LocalMaps.S2 ∞))
    (g := SelfAttachment.lowerCollar (SelfAttachment.Sphere.stereographicSmallBallChart P)
      (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph)
    hraw hparam
  have heq : reverseParameter (Diffeomorph.refl (𝓡 2) PairedBallLoop.LocalMaps.S2 ∞) p = SelfAttachment.collarZero z := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact Subtype.ext (neg_zero)
  rwa [heq] at h

include hJ hJi in
theorem sphereSelfAttachmentStandard_upper_localDiffeomorph
    (hupp : (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15)) (z : PairedBallLoop.LocalMaps.S2) :
    let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorphAt PairedBallLoop.LocalMaps.CollarModel (𝓡 3) ∞
      (SelfAttachment.upperCollar (SelfAttachment.Sphere.stereographicSmallBallChart P)
        (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph)
      (SelfAttachment.collarZero z) := by
  let _ := SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let b := SelfAttachment.Sphere.sphereSelfAttachmentMonodromy a
  let p : Topology.sphereMappingTorusSeamDomain := ⟨(b.symm z, 0), mem_univ _, by norm_num⟩
  have hparam := reverseParameter_isLocalDiffeomorph b p
  have hraw := SelfAttachment.Sphere.sphereSelfAttachmentStandard_upperCollar_isLocalDiffeomorphAt
    P a D hI h0 h1 J hJtarget hJ hJi hupp (b.symm z)
  have h := DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (f := reverseParameter b)
    (g := SelfAttachment.upperCollar (SelfAttachment.Sphere.stereographicSmallBallChart P)
      (SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) (SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) a.toHomeomorph)
    hraw hparam
  have heq : reverseParameter b p = SelfAttachment.collarZero z := by
    refine Prod.ext ?_ ?_
    · exact b.apply_symm_apply z
    · exact Subtype.ext (neg_zero)
  rwa [heq] at h

end DifferentialGeometry.Topology.ThreeManifold

end mergeSphereLocalMaps

section mergePositiveLocalMaps

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

abbrev ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.PairedBallLoop.PositiveLocalMaps.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.PairedBallLoop.PositiveLocalMaps.S2 := Metric.sphere (0 : PositiveLocalMaps.E3) 1
abbrev ThreeManifold.PairedBallLoop.PositiveLocalMaps.S3 := Metric.sphere (0 : PositiveLocalMaps.E4) 1
abbrev ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

private def angularCollarDiffeomorph (B : ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) :
    Diffeomorph ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel ThreeManifold.SelfAttachment.CollarDomain ThreeManifold.SelfAttachment.CollarDomain ∞ :=
  (SphereOrthogonalAction.sphereDiffeo (n := 2) B).prodCongr
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ConnectedSumQuotient.collarInterval ∞)

private def angularBand (B : ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) (p : ThreeManifold.SelfAttachment.bandInterior) :
    ThreeManifold.SelfAttachment.bandInterior :=
  ⟨(SphereOrthogonalAction.sphereDiffeo (n := 2) B p.val.1, p.val.2), mem_univ _, p.property.2⟩

private theorem angularBand_isLocalDiffeomorph (B : ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) :
    IsLocalDiffeomorph ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel ∞ (angularBand B) := by
  let F := (SphereOrthogonalAction.sphereDiffeo (n := 2) B).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hr := DifferentialGeometry.isLocalDiffeomorph_restrict_open ThreeManifold.SelfAttachment.bandInterior
    (F.isLocalDiffeomorph.isLocalDiffeomorphOn ThreeManifold.SelfAttachment.bandInterior)
  intro x
  exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
    (fun p : ThreeManifold.SelfAttachment.bandInterior => show F p.val ∈ ThreeManifold.SelfAttachment.bandInterior from
      ⟨mem_univ _, p.property.2⟩) (hr x)

theorem image_closedBall_common_isometry
    (B : ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) (c c' : BallChart 3 (𝓡 3) ThreeManifold.PairedBallLoop.PositiveLocalMaps.S3)
    (h : ∀ x, c'.chart x = c.chart (B x)) :
    c'.chart '' Metric.closedBall 0 1 = c.chart '' Metric.closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨B x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.norm_map] using hx, (h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨B.symm x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.symm.norm_map] using hx, ?_⟩
    rw [h, B.apply_symm_apply]

variable (P : ThreeManifold.PairedBallLoop.PositiveLocalMaps.S3)
  (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (B : ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3)
  (hc : ∀ x, c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (B x))
  (hd : ∀ x, d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (B x))
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)

private theorem positiveSphereAttachmentHomeomorph_lower (p : ThreeManifold.SelfAttachment.CollarDomain) :
    positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      (ThreeManifold.SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p) =
    ThreeManifold.SelfAttachment.lowerCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularCollarDiffeomorph B p) :=
  ThreeManifold.SelfAttachment.homeomorphOfAngularTransport_lowerCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P)
    (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) c.toBallChart d.toBallChart
    (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) hcd B (fun x _ => hc x) (fun x _ => hd x)
    ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph _ p

private theorem positiveSphereAttachmentHomeomorph_upper (p : ThreeManifold.SelfAttachment.CollarDomain) :
    positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      (ThreeManifold.SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p) =
    ThreeManifold.SelfAttachment.upperCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularCollarDiffeomorph B p) :=
  ThreeManifold.SelfAttachment.homeomorphOfAngularTransport_upperCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P)
    (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) c.toBallChart d.toBallChart
    (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) hcd B (fun x _ => hc x) (fun x _ => hd x)
    ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph _ p

theorem positiveSphereAttachment_lower_localDiffeomorph
    (hlow : (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15)) (z : ThreeManifold.PairedBallLoop.PositiveLocalMaps.S2) :
    let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
      sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
    IsLocalDiffeomorphAt ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
      (ThreeManifold.SelfAttachment.collarZero z) := by
  let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) H
  have hraw := ThreeManifold.sphereSelfAttachmentStandard_lower_localDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target hlow
    (SphereOrthogonalAction.sphereDiffeo (n := 2) B z)
  have hcomp := ((angularCollarDiffeomorph B).isLocalDiffeomorph (ThreeManifold.SelfAttachment.collarZero z)).comp
    (K := 𝓡 3) (P := ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment) hraw
  have hback := hcomp.comp (K := 𝓡 3)
    (P := ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
    (G.symm.isLocalDiffeomorph _)
  refine LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Eventually.of_forall fun p => ?_) hback
  change ThreeManifold.SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p =
    H.symm (ThreeManifold.SelfAttachment.lowerCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularCollarDiffeomorph B p))
  rw [← positiveSphereAttachmentHomeomorph_lower P c d hcd B hc hd p, H.symm_apply_apply]

theorem positiveSphereAttachment_upper_localDiffeomorph
    (hupp : (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15)) (z : ThreeManifold.PairedBallLoop.PositiveLocalMaps.S2) :
    let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
      sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
    IsLocalDiffeomorphAt ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
      (ThreeManifold.SelfAttachment.collarZero z) := by
  let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) H
  have hraw := ThreeManifold.sphereSelfAttachmentStandard_upper_localDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    contMDiff_fst contMDiff_fst hupp (SphereOrthogonalAction.sphereDiffeo (n := 2) B z)
  have hcomp := ((angularCollarDiffeomorph B).isLocalDiffeomorph (ThreeManifold.SelfAttachment.collarZero z)).comp
    (K := 𝓡 3) (P := ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment) hraw
  have hback := hcomp.comp (K := 𝓡 3)
    (P := ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
    (G.symm.isLocalDiffeomorph _)
  refine LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Eventually.of_forall fun p => ?_) hback
  change ThreeManifold.SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p =
    H.symm (ThreeManifold.SelfAttachment.upperCollar (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularCollarDiffeomorph B p))
  rw [← positiveSphereAttachmentHomeomorph_upper P c d hcd B hc hd p, H.symm_apply_apply]

theorem positiveSphereAttachment_band_localDiffeomorph :
    let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
      sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
    IsLocalDiffeomorph ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := by
  let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) H
  have hraw := ThreeManifold.sphereSelfAttachmentStandard_bandInterior_isLocalDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hraw (angularBand_isLocalDiffeomorph B)
  have hback := DifferentialGeometry.isLocalDiffeomorph_comp G.symm.isLocalDiffeomorph hcomp
  change IsLocalDiffeomorph ThreeManifold.PairedBallLoop.PositiveLocalMaps.CollarModel (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
  intro x
  refine LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Eventually.of_forall fun p => ?_) (hback x)
  change ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p =
    H.symm (ThreeManifold.SelfAttachment.bandInteriorInclusion (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularBand B p))
  have heq : H (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p) =
    ThreeManifold.SelfAttachment.bandInteriorInclusion (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (angularBand B p) := rfl
  rw [← heq, H.symm_apply_apply]

include hc hd in
theorem positiveCore_mem_raw (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    x.val ∈ ThreeManifold.SelfAttachment.coreInterior (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) := by
  change x.val ∉ (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
    (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1
  rw [← image_closedBall_common_isometry B (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) c.toBallChart hc,
    ← image_closedBall_common_isometry B (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) d.toBallChart hd]
  exact x.property

def positiveSphereAttachmentCoreToRaw (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    ThreeManifold.SelfAttachment.coreInterior (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) :=
  ⟨x.val, positiveCore_mem_raw P c d B hc hd x⟩

private theorem positiveSphereAttachmentCoreToRaw_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (positiveSphereAttachmentCoreToRaw P c d B hc hd) := by
  let U : TopologicalSpace.Opens ThreeManifold.PairedBallLoop.PositiveLocalMaps.S3 := ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart
  have hmem (x : U) : x.val ∈ ThreeManifold.SelfAttachment.coreInterior
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) :=
    positiveCore_mem_raw P c d B hc hd x
  intro x
  exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hmem
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)

theorem positiveSphereAttachmentHomeomorph_coreInterior
    (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph x) =
    ThreeManifold.SelfAttachment.coreInteriorInclusion (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph
      (positiveSphereAttachmentCoreToRaw P c d B hc hd x) := rfl

theorem positiveSphereAttachment_core_localDiffeomorph :
    let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
      sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := by
  let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := ThreeManifold.PairedBallLoop.PositiveLocalMaps.E3) H
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) H
  have hraw := ThreeManifold.sphereSelfAttachmentStandard_coreInterior_isLocalDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
  have hf := positiveSphereAttachmentCoreToRaw_isLocalDiffeomorph P c d B hc hd
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hraw hf
  have hback := DifferentialGeometry.isLocalDiffeomorph_comp G.symm.isLocalDiffeomorph hcomp
  change IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
  intro x
  refine LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Eventually.of_forall fun p => ?_) (hback x)
  change ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph p =
    H.symm (ThreeManifold.SelfAttachment.coreInteriorInclusion (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P)
      (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (positiveSphereAttachmentCoreToRaw P c d B hc hd p))
  rw [← positiveSphereAttachmentHomeomorph_coreInterior P c d hcd B hc hd p, H.symm_apply_apply]

theorem positiveSphereAttachmentHomeomorph_coreImage
    (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart)
    (hx : x.val ∈ ThreeManifold.SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI) :
    positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph x) =
      ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI ⟨x.val, hx⟩ := by
  obtain ⟨hraw, heq⟩ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap_eq P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI ⟨x.val, hx⟩
  rw [heq]
  rfl

end DifferentialGeometry.Topology

end mergePositiveLocalMaps

section mergePositiveCoreOrientation

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

abbrev ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.PairedBallLoop.PositiveCoreOrientation.S3 := Metric.sphere (0 : PositiveCoreOrientation.E4) 1

variable (P : ThreeManifold.PairedBallLoop.PositiveCoreOrientation.S3)
  (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (B : ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3 ≃ₗᵢ[ℝ] ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3)
  (hc : ∀ x, c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (B x))
  (hd : ∀ x, d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (B x))
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)

private def positiveCoreToImage
    (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    ThreeManifold.SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI :=
  ⟨x.val, by
    change x.val ∈ (ThreeManifold.SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI : Set ThreeManifold.PairedBallLoop.PositiveCoreOrientation.S3)
    rw [ThreeManifold.SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage_eq P D hI h0 h1]
    exact (positiveSphereAttachmentCoreToRaw P c d B hc hd x).property⟩

private theorem positiveCoreToImage_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (positiveCoreToImage P c d B hc hd D hI h0 h1) := by
  let U : TopologicalSpace.Opens ThreeManifold.PairedBallLoop.PositiveCoreOrientation.S3 := ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart
  have hmem (x : U) : x.val ∈ ThreeManifold.SelfAttachment.Sphere.sphereDoublePuncturedInteriorImage P D hI :=
    (positiveCoreToImage P c d B hc hd D hI h0 h1 x).property
  intro x
  exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hmem
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)

private theorem positiveCoreToImage_mfderiv
    (x : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    mfderiv (𝓡 3) (𝓡 3) (positiveCoreToImage P c d B hc hd D hI h0 h1) x =
      ContinuousLinearMap.id ℝ ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3 := by
  rw [← DifferentialGeometry.mfderiv_subtypeVal_comp]
  exact DifferentialGeometry.mfderiv_subtype_val _ x

theorem positiveSphereAttachment_core_preserves_orientation
    (O :
      let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
      ManifoldOrientation (𝓡 3) (ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment) 3)
    (hor :
      let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
      let hraw := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandard_core_isLocalDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
      ∀ x, Orientation.map (Fin 3) (hraw.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (standardThreeSphere.orientation.orientation x.val) =
        O.orientation (ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI x)) :
    let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
      sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
    let Q := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentManifold P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
      ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target O
    let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
    let _ : ChartedSpace ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd
        ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := (Q.pullback H).charts
    let hpos := positiveSphereAttachment_core_localDiffeomorph P c d hcd B hc hd D hI h0 h1
    ∀ x, Orientation.map (Fin 3) (hpos.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (standardThreeSphere.orientation.orientation x.val) =
      (Q.pullback H).orientation.orientation
        (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph x) := by
  let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
  let Q := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentManifold P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
    ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target O
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.PositiveCoreOrientation.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd
        ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := (Q.pullback H).charts
  let G : Diffeomorph (𝓡 3) (𝓡 3)
      (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph)
      (ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment) ∞ := (Q.pullbackOrientedDiffeomorph H).val
  have hGO := (Q.pullbackOrientedDiffeomorph H).property
  let hpos := positiveSphereAttachment_core_localDiffeomorph P c d hcd B hc hd D hI h0 h1
  let hraw := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandard_core_isLocalDiffeomorph P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
  let f : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart →
      ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph :=
    ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph
  let r := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI
  let φ := positiveCoreToImage P c d B hc hd D hI h0 h1
  have hφ := positiveCoreToImage_isLocalDiffeomorph P c d B hc hd D hI h0 h1
  have heq : G ∘ f = r ∘ φ := by
    funext x
    exact positiveSphereAttachmentHomeomorph_coreImage P c d hcd B hc hd D hI x (φ x).property
  change ∀ x, Orientation.map (Fin 3) (hpos.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    (standardThreeSphere.orientation.orientation x.val) = (Q.pullback H).orientation.orientation (f x)
  intro x
  let L := (G.mfderivToContinuousLinearEquiv (by simp) (f x)).toLinearEquiv
  apply (Orientation.map (Fin 3) L).injective
  have hG : Orientation.map (Fin 3) L ((Q.pullback H).orientation.orientation (f x)) =
      O.orientation (G (f x)) := hGO (f x)
  rw [hG]
  have hder : (hpos.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans L =
      (hraw.mfderivToContinuousLinearEquiv (by simp) (φ x)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) G (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) =
      mfderiv (𝓡 3) (𝓡 3) r (φ x) v
    rw [← mfderiv_comp_apply x (G.mdifferentiable (by simp) _) (hpos.mdifferentiable (by simp) _) v,
      heq, mfderiv_comp_apply x (hraw.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) _) v]
    rw [positiveCoreToImage_mfderiv]
    rfl
  erw [DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between, hder]
  have h := hor (φ x)
  rw [show G (f x) = r (φ x) from congrFun heq x]
  exact h

end DifferentialGeometry.Topology

end mergePositiveCoreOrientation

section mergePositiveSmoothModel

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
private abbrev ThreeManifold.PairedBallLoop.PositiveSmoothModel.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.PairedBallLoop.PositiveSmoothModel.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.PairedBallLoop.PositiveSmoothModel.S3 := Metric.sphere (0 : PositiveSmoothModel.E4) 1

theorem exists_positive_sphere_smoothSelfAttachment (P : ThreeManifold.PairedBallLoop.PositiveSmoothModel.S3) :
    ∃ (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
      (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)),
      ∃ s : SmoothSelfAttachment c d hcd boundaryAttachment,
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph s.toConnectedClosedOrientedManifold.toClosedOrientedManifold
          sphereTwoTimesCircleLift.toClosedOrientedManifold) := by
  obtain ⟨B, _, c, d, hc, hd, _, hcd⟩ := exists_oriented_stereographic_small_ballCharts P
  obtain ⟨D, hI, h0, h1, hlow, hupp, O, hor, F₀, _⟩ := ThreeManifold.SelfAttachment.Sphere.exists_antipodalSelfAttachment_oriented_model P
  let R := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentManifold P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target O
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let Q := R.pullback H
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.PositiveSmoothModel.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := Q.charts
  let _ : IsManifold (𝓡 3) ∞ (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph) := Q.smooth
  let s : SmoothSelfAttachment c d hcd boundaryAttachment := {
    charts := Q.charts
    smooth := Q.smooth
    orientation := Q.orientation
    core_localDiffeomorph := positiveSphereAttachment_core_localDiffeomorph P c d hcd B hc hd D hI h0 h1
    band_localDiffeomorph := positiveSphereAttachment_band_localDiffeomorph P c d hcd B hc hd D hI h0 h1
    lower_localDiffeomorph := positiveSphereAttachment_lower_localDiffeomorph P c d hcd B hc hd D hI h0 h1 hlow
    upper_localDiffeomorph := positiveSphereAttachment_upper_localDiffeomorph P c d hcd B hc hd D hI h0 h1 hupp
    core_preserves_orientation := positiveSphereAttachment_core_preserves_orientation P c d hcd B hc hd D hI h0 h1 O hor }
  let F := (R.pullbackOrientedDiffeomorph H).trans F₀
  exact ⟨c, d, hcd, s, ⟨⟨F.val, F.property⟩⟩⟩

end DifferentialGeometry.Topology

end mergePositiveSmoothModel

section mergeConnectedSum

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u
abbrev ThreeManifold.PairedBallLoop.ConnectedSum.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1

variable (M : ConnectedClosedOrientedManifold.{u} 3)
  (p q : OrientedBallChart M.toClosedOrientedManifold)
  (hpq : Disjoint (p.chart '' Metric.closedBall 0 2) (q.chart '' Metric.closedBall 0 2))

theorem exists_smoothSelfAttachment_orientedDiffeomorph :
    ∃ s : SmoothSelfAttachment p q hpq boundaryAttachment,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph s.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum M sphereTwoTimesCircleLift).toClosedOrientedManifold) := by
  let P : S3 := Classical.choice (inferInstance : Nonempty S3)
  obtain ⟨c, d, hcd, s₀, ⟨F₀⟩⟩ := exists_positive_sphere_smoothSelfAttachment P
  let Q := s₀.toConnectedClosedOrientedManifold
  let _ : ChartedSpace ThreeManifold.PairedBallLoop.ConnectedSum.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd boundaryAttachment.val.toHomeomorph) := s₀.charts
  let _ : IsManifold (𝓡 3) ∞ Q.Carrier := Q.smooth
  obtain ⟨e, hec, hed⟩ := exists_orientedBallChart_disjoint_pair standardThreeSphere c d hcd
  have heavoid : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2,
      e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1 := by
    intro x hx h
    rcases h with h | h
    · exact Set.disjoint_left.mp hec ⟨x, hx, rfl⟩
        (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) h)
    · exact Set.disjoint_left.mp hed ⟨x, hx, rfl⟩
        (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) h)
  obtain ⟨eQ, heQcore⟩ := s₀.exists_orientedBallChart_core e heavoid
  let eP := eQ.map F₀
  have heQ (x : ThreeManifold.PairedBallLoop.ConnectedSum.E3) (_hx : x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2) : F₀.val (eQ.chart x) = eP.chart x := rfl
  let m := orientedBallChart M
  obtain ⟨cS, dS, hcS, hdS, hcdS⟩ := ConnectedSumQuotient.exists_orientedBallChart_pair_inr
    m e boundaryAttachment c d
    (hec.symm.mono_right (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))))
    (hed.symm.mono_right (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)))) hcd
  let S := (smoothConnectedSum M standardThreeSphere m e boundaryAttachment).toConnectedClosedOrientedManifold
  obtain ⟨U⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_sphere_right M m e
  let cM := cS.map U
  let dM := dS.map U
  have hcdM := cS.disjoint_map_closedBall dS U hcdS
  obtain ⟨V, hV, hVp, hVq⟩ := exists_oriented_diffeomorph_ballPair p q cM dM hpq hcdM
  let E : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold S.toClosedOrientedManifold :=
    ClosedOrientedManifold.OrientedDiffeomorph.trans
      (⟨V, hV⟩ : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold M.toClosedOrientedManifold) U.symm
  have hEp (x : ThreeManifold.PairedBallLoop.ConnectedSum.E3) (hx : x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2) : E.val (p.chart x) = cS.chart x := by
    change U.val.symm (V (p.chart x)) = _
    rw [hVp x hx]
    exact U.val.symm_apply_apply _
  have hEq (x : ThreeManifold.PairedBallLoop.ConnectedSum.E3) (hx : x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2) : E.val (q.chart x) = dS.chart x := by
    change U.val.symm (V (q.chart x)) = _
    rw [hVq x hx]
    exact U.val.symm_apply_apply _
  let s₁ := smoothSelfAttachmentConnectedSum m e c d boundaryAttachment boundaryAttachment hec hed hcd cS dS hcS hdS hcdS s₀ eQ heQcore
  let s := SmoothSelfAttachment.pullback p q cS dS hpq hcdS boundaryAttachment E hEp hEq s₁
  let H₁ := SmoothSelfAttachment.pullbackEquiv p q cS dS hpq hcdS boundaryAttachment E hEp hEq s₁
  let H₂ := smoothSelfAttachmentConnectedSumEquiv m e c d boundaryAttachment boundaryAttachment hec hed hcd cS dS hcS hdS hcdS s₀ eQ heQcore
  obtain ⟨G⟩ := csTransport_diffeomorph_preservesOrientation m m eQ eP boundaryAttachment
    (Diffeomorph.refl (𝓡 3) M.Carrier ∞) F₀.val (fun _ _ => rfl) heQ
    (Diffeomorph.preservesOrientation_refl M.orientation)
  obtain ⟨K⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_of_charts m (orientedBallChart M)
    eP (orientedBallChart sphereTwoTimesCircleLift) boundaryAttachment
  exact ⟨s, ⟨((H₁.trans H₂).trans G).trans K⟩⟩

theorem exists_smoothSelfAttachment_orientedDiffeomorph_retaining_charts :
    ∃ s : SmoothSelfAttachment p q hpq boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph s.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum M sphereTwoTimesCircleLift).toClosedOrientedManifold,
      ∀ {ι : Type*} (e : ι → OrientedBallChart M.toClosedOrientedManifold),
      (∀ i x, x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2 →
        (e i).chart x ∉ p.chart '' Metric.closedBall 0 1 ∪ q.chart '' Metric.closedBall 0 1) →
      ∃ e' : ι → OrientedBallChart (connectedSum M sphereTwoTimesCircleLift).toClosedOrientedManifold,
        ∀ i x, x ∈ Metric.closedBall (0 : ThreeManifold.PairedBallLoop.ConnectedSum.E3) 2 →
          ∃ hx : (e i).chart x ∈ (p.chart '' Metric.ball 0 1 ∪ q.chart '' Metric.ball 0 1)ᶜ,
            (e' i).chart x = F.val (ThreeManifold.SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hpq boundaryAttachment.val.toHomeomorph
              ⟨(e i).chart x, hx⟩) := by
  obtain ⟨s, ⟨F⟩⟩ := exists_smoothSelfAttachment_orientedDiffeomorph M p q hpq
  refine ⟨s, F, ?_⟩
  intro ι e he
  obtain ⟨e₀, he₀⟩ := s.exists_orientedBallChart_core_image e he
  refine ⟨fun i => (e₀ i).map F, ?_⟩
  intro i x hx
  obtain ⟨hx', hmap⟩ := he₀ i x hx
  exact ⟨hx', congrArg F.val hmap⟩

namespace ThreeManifold

theorem exists_orientedDiffeomorph_selfAttachment_connectedSum_sphereProduct
    (N : ConnectedClosedOrientedManifold 3)
    (B0 B1 : OrientedBallChart N.toClosedOrientedManifold)
    (hdisj : Disjoint (B0.chart '' Metric.closedBall (0 : PairedBallLoop.ConnectedSum.E3) 2)
      (B1.chart '' Metric.closedBall (0 : PairedBallLoop.ConnectedSum.E3) 2)) :
    ∃ S : SmoothSelfAttachment B0 B1 hdisj boundaryAttachment,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum N sphereTwoTimesCircleLift).toClosedOrientedManifold) :=
  exists_smoothSelfAttachment_orientedDiffeomorph N B0 B1 hdisj

end ThreeManifold

end DifferentialGeometry.Topology

end mergeConnectedSum

section mergeFactorBallImage

open Set Metric

namespace DifferentialGeometry.Topology.ThreeManifold

universe u
abbrev PairedBallLoop.FactorBallImage.E3 := EuclideanSpace ℝ (Fin 3)
variable (M : ConnectedClosedOrientedManifold.{u} 3)
  (p q : OrientedBallChart M.toClosedOrientedManifold)
  (hpq : Disjoint (p.chart '' closedBall 0 2) (q.chart '' closedBall 0 2))

theorem exists_orientedBallChart_family_complement_homeomorph {ι : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (hep : ∀ i x, x ∈ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 → (e i).chart x ∉ p.chart '' closedBall 0 2)
    (heq : ∀ i x, x ∈ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 → (e i).chart x ∉ q.chart '' closedBall 0 2)
    (he : Pairwise fun i j => Disjoint ((e i).chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2)
      ((e j).chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2)) :
    ∃ s : SmoothSelfAttachment p q hpq boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
        s.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum M sphereTwoTimesCircleLift).toClosedOrientedManifold,
    ∃ b : ι → OrientedBallChart (connectedSum M sphereTwoTimesCircleLift).toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 →
        ∃ hx : (e i).chart x ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ,
          (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hpq
            boundaryAttachment.val.toHomeomorph ⟨(e i).chart x, hx⟩)) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2)
        ((b j).chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2)) ∧
      ∃ H : Quot (fun x y : {x : p.toBallChart.DoublePunctured q.toBallChart //
          x.val ∉ ⋃ i, (e i).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1} =>
          SelfAttachment.directRel p.toBallChart q.toBallChart hpq boundaryAttachment.val.toHomeomorph x.val
              y.val) ≃ₜ
        {x : (connectedSum M sphereTwoTimesCircleLift).Carrier //
          x ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1},
        (∀ x, (H (Quot.mk _ x)).val = F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hpq
          boundaryAttachment.val.toHomeomorph x.val)) ∧
        (∀ i z (_ : z ∈ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2)
          (hx : (e i).chart z ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ)
          (hu : (e i).chart z ∉ ⋃ j, (e j).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1),
          (H (Quot.mk _ ⟨⟨(e i).chart z, hx⟩, hu⟩)).val = (b i).chart z) := by
  obtain ⟨s, F, hF⟩ := exists_smoothSelfAttachment_orientedDiffeomorph_retaining_charts M p q hpq
  have havoid (i : ι) (x : PairedBallLoop.FactorBallImage.E3) (hx : x ∈ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2) :
      (e i).chart x ∉ p.chart '' closedBall 0 1 ∪ q.chart '' closedBall 0 1 := by
    rintro (hp | hq)
    · exact hep i x hx ((image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num))) hp)
    · exact heq i x hx ((image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num))) hq)
  obtain ⟨b, hb⟩ := hF e havoid
  let U : Set (p.toBallChart.DoublePunctured q.toBallChart) :=
    {x | x.val ∈ ⋃ i, (e i).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1}
  have hU : IsOpen U := (isOpen_iUnion fun i => (e i).toBallChart.isOpen_chart_image_ball).preimage
    continuous_subtype_val
  have hball : ball (0 : PairedBallLoop.FactorBallImage.E3) 1 ⊆ closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 :=
    ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))
  have hUp (x : p.toBallChart.DoublePunctured q.toBallChart) (hx : x ∈ U) :
      x.val ∉ p.chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 := by
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
    exact hzx ▸ hep i z (hball hz)
  have hUq (x : p.toBallChart.DoublePunctured q.toBallChart) (hx : x ∈ U) :
      x.val ∉ q.chart '' closedBall (0 : PairedBallLoop.FactorBallImage.E3) 2 := by
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
    exact hzx ▸ heq i z (hball hz)
  let H₀ := SelfAttachment.directBandComplementHomeomorph p.toBallChart q.toBallChart hpq
    boundaryAttachment.val.toHomeomorph U hU hUp hUq
  have hmem (y : SelfAttachment.Defs.Quotient p.toBallChart q.toBallChart hpq boundaryAttachment.val.toHomeomorph) :
      y ∈ SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hpq boundaryAttachment.val.toHomeomorph '' U ↔
      F.val y ∈ ⋃ i, (b i).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
      obtain ⟨hz', hbz⟩ := hb i z (hball hz)
      refine mem_iUnion.mpr ⟨i, z, hz, ?_⟩
      exact hbz.trans (congrArg F.val (congrArg
        (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hpq boundaryAttachment.val.toHomeomorph)
          (Subtype.ext hzx)))
    · intro hy
      obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.mp hy
      obtain ⟨hz', hbz⟩ := hb i z (hball hz)
      refine ⟨⟨(e i).chart z, hz'⟩, mem_iUnion.mpr ⟨i, z, hz, rfl⟩, ?_⟩
      exact F.val.injective (hbz.symm.trans hzy)
  let H₁ := F.val.toHomeomorph.subtype
    (p := fun y => y ∉ SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hpq
      boundaryAttachment.val.toHomeomorph '' U)
    (q := fun y => y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoop.FactorBallImage.E3) 1)
    (fun y => not_congr (hmem y))
  let H := H₀.trans H₁
  refine ⟨s, F, b, hb, ?_, H, fun _ => rfl, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    rintro x ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
    obtain ⟨hz', hbz⟩ := hb i z hz
    obtain ⟨hw', hbw⟩ := hb j w hw
    have hco := F.val.injective (hbz.symm.trans ((hzx.trans hwx.symm).trans hbw))
    have hev := congrArg Subtype.val
      (SelfAttachment.Defs.coreInclusion_injective p.toBallChart q.toBallChart hpq
          boundaryAttachment.val.toHomeomorph hco)
    exact disjoint_left.mp (he hij) ⟨z, hz, hev⟩ ⟨w, hw, rfl⟩
  · intro i z hz hx hu
    change F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hpq
      boundaryAttachment.val.toHomeomorph ⟨(e i).chart z, hx⟩) = _
    obtain ⟨hx', hbz⟩ := hb i z hz
    exact (congrArg F.val (SelfAttachment.coreToBand_of_not_mem_chart_image p.toBallChart q.toBallChart hpq
      boundaryAttachment.val.toHomeomorph ⟨(e i).chart z, hx⟩ (hep i z hz) (heq i z
          hz))).trans hbz.symm

end DifferentialGeometry.Topology.ThreeManifold

end mergeFactorBallImage


section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallLoop.E3 := EuclideanSpace ℝ (Fin 3)
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)

def loopSecondChart : OrientedBallChart (N (endpoint s false)).toClosedOrientedManifold :=
  PairedBallGluing.incidenceChart N endpoint chart (endpoint s false) ⟨(s, true), hloop⟩

theorem disjoint_loop_charts
    (hdisj : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2)) :
    Disjoint ((chart s false).chart '' closedBall (0 : PairedBallLoop.E3) 2)
      ((loopSecondChart N endpoint chart s hloop).chart '' closedBall (0 : PairedBallLoop.E3) 2) := by
  apply pairwise_disjoint_incidenceChart_image N endpoint chart (endpoint s false) hdisj
    (i := ⟨(s, false), rfl⟩) (j := ⟨(s, true), hloop⟩)
  intro h
  have hh : false = true := congrArg (fun p => p.val.2) h
  cases hh

theorem remainingIncidenceChart_avoids_incidence
    (hdisj : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))
    (v : V) (p : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = v})
    (t : Bool) (ht : endpoint s t = v) (x : PairedBallLoop.E3) (hx : x ∈ closedBall (0 : PairedBallLoop.E3) 2) :
    (PairedBallGluing.remainingIncidenceChart N endpoint chart s v p).chart x ∉
      (PairedBallGluing.incidenceChart N endpoint chart v ⟨(s, t), ht⟩).chart '' closedBall (0 : PairedBallLoop.E3) 2 := by
  intro hm
  apply disjoint_left.mp (pairwise_disjoint_incidenceChart_image N endpoint chart v hdisj
    (i := ⟨p.val, p.property.2⟩) (j := ⟨(s, t), ht⟩) ?_) ⟨x, hx, rfl⟩ hm
  intro h
  exact p.property.1 (congrArg (fun q => q.val.1) h)

theorem loop_holes_iff (x : (N (endpoint s false)).Carrier) :
    Sigma.mk (endpoint s false) x ∈ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoop.E3) 1 ↔
      (x ∈ (chart s false).chart '' ball (0 : PairedBallLoop.E3) 1 ∨
        x ∈ (loopSecondChart N endpoint chart s hloop).chart '' ball (0 : PairedBallLoop.E3) 1) ∨
      x ∈ ⋃ p, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart ''
        ball (0 : PairedBallLoop.E3) 1 := by
  have hinj : Function.Injective (fun x : (N (endpoint s false)).Carrier =>
      (⟨endpoint s false, x⟩ : Σ v, (N v).Carrier)) := by
    intro x y h
    cases h
    rfl
  constructor
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    have hpv : endpoint p.1 p.2 = endpoint s false := congrArg Sigma.fst hyx
    by_cases hps : p.1 = s
    · obtain ⟨e, t⟩ := p
      dsimp at hps
      subst e
      cases t
      · exact Or.inl (Or.inl ⟨y, hy, hinj hyx⟩)
      · refine Or.inl (Or.inr ⟨y, hy, ?_⟩)
        exact hinj ((incidenceChart_sigma_apply N endpoint chart (endpoint s false)
          ⟨(s, true), hloop⟩ y).trans hyx)
    · refine Or.inr (mem_iUnion.mpr ⟨⟨p, hps, hpv⟩, y, hy, ?_⟩)
      exact hinj ((remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s false)
        ⟨p, hps, hpv⟩ y).trans hyx)
  · rintro ((⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩) | hx)
    · exact mem_iUnion.mpr ⟨(s, false), y, hy, congrArg
        (fun x => (⟨endpoint s false, x⟩ : Σ v, (N v).Carrier)) hxy⟩
    · refine mem_iUnion.mpr ⟨(s, true), y, hy, ?_⟩
      exact (incidenceChart_sigma_apply N endpoint chart (endpoint s false)
        ⟨(s, true), hloop⟩ y).symm.trans (congrArg
          (fun x => (⟨endpoint s false, x⟩ : Σ v, (N v).Carrier)) hxy)
    · obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.val, y, hy,
        (remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s false) p y).symm.trans
          (congrArg (fun x => (⟨endpoint s false, x⟩ : Σ v, (N v).Carrier)) hyx)⟩

def loopPuncturedFactorHomeomorph :
    PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) ≃ₜ
      {x : (chart s false).toBallChart.DoublePunctured
        (loopSecondChart N endpoint chart s hloop).toBallChart //
        x.val ∉ ⋃ p, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart ''
          ball (0 : PairedBallLoop.E3) 1} where
  toFun x := ⟨⟨x.val, fun h => x.property
      ((loop_holes_iff N endpoint chart s hloop x.val).mpr (Or.inl h))⟩,
    fun h => x.property ((loop_holes_iff N endpoint chart s hloop x.val).mpr (Or.inr h))⟩
  invFun x := ⟨x.val.val, fun h =>
    ((loop_holes_iff N endpoint chart s hloop x.val.val).mp h).elim
      x.val.property x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem loopPuncturedFactorHomeomorph_val (x : PairedBallGluing.PuncturedFactor N endpoint chart
    (endpoint s false)) :
    (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val.val = x.val := rfl

end DifferentialGeometry.Topology.ThreeManifold

end

section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))

theorem boundary_cast_sigma (e : E) (t : Bool) (v : V)
    (hv : endpoint e t = v) (z : sphere (0 : PairedBallLoop.E3) 1) :
    (⟨v, hv ▸ boundaryPoint N endpoint chart hdisj e t z⟩ :
      Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) =
      ⟨endpoint e t, boundaryPoint N endpoint chart hdisj e t z⟩ := by
  subst v
  rfl

theorem boundary_cast_chart (e : E) (t : Bool) (v : V)
    (hv : endpoint e t = v) (z : sphere (0 : PairedBallLoop.E3) 1) :
    (hv ▸ boundaryPoint N endpoint chart hdisj e t z).val =
      (PairedBallGluing.incidenceChart N endpoint chart v ⟨(e, t), hv⟩).chart z := by
  subst v
  rfl

def loopSeamQuotientHomeomorph (a : BoundaryAttachment) :
    Quot (seamRel N endpoint chart hdisj s a) ≃ₜ
      Quot (fun x y : {x : (chart s false).toBallChart.DoublePunctured
          (loopSecondChart N endpoint chart s hloop).toBallChart //
          x.val ∉ ⋃ p, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart ''
            ball (0 : PairedBallLoop.E3) 1} =>
          SelfAttachment.directRel (chart s false).toBallChart
            (loopSecondChart N endpoint chart s hloop).toBallChart
            (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph x.val y.val) ⊕
      (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val) := by
  let X := PairedBallGluing.PuncturedFactor N endpoint chart
  let i := endpoint s false
  let p := chart s false
  let q := loopSecondChart N endpoint chart s hloop
  let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
  let EL := loopPuncturedFactorHomeomorph N endpoint chart s hloop
  let B := boundaryPoint N endpoint chart hdisj s false
  let D : sphere (0 : PairedBallLoop.E3) 1 → X i := fun z =>
    (show PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) from
      hloop ▸ boundaryPoint N endpoint chart hdisj s true (a.val z))
  let r : X i → X i → Prop := fun x y =>
    ∃ z, (x = B z ∧ y = D z) ∨ (y = B z ∧ x = D z)
  have hBD (z : sphere (0 : PairedBallLoop.E3) 1) : (EL (B z)).val = p.firstBoundaryMap q.toBallChart hd z := rfl
  have hDD (z : sphere (0 : PairedBallLoop.E3) 1) :
      (EL (D z)).val = p.secondBoundaryMap q.toBallChart hd (a.val z) := by
    apply Subtype.ext
    exact boundary_cast_chart N endpoint chart hdisj s true i hloop (a.val z)
  have hρ (x y : Σ v, X v) : seamRel N endpoint chart hdisj s a x y ↔
      ∃ u v, r u v ∧ (⟨i, u⟩ : Σ v, X v) = x ∧ (⟨i, v⟩ : Σ v, X v) = y := by
    have hD (z : sphere (0 : PairedBallLoop.E3) 1) :
        (⟨i, D z⟩ : Σ v, X v) =
          ⟨endpoint s true, boundaryPoint N endpoint chart hdisj s true (a.val z)⟩ :=
      boundary_cast_sigma N endpoint chart hdisj s true i hloop (a.val z)
    constructor
    · rintro ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨B z, D z, ⟨z, Or.inl ⟨rfl, rfl⟩⟩, rfl, hD z⟩
      · exact ⟨D z, B z, ⟨z, Or.inr ⟨rfl, rfl⟩⟩, hD z, rfl⟩
    · rintro ⟨u, v, ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, rfl⟩
      · exact ⟨z, Or.inl ⟨rfl, hD z⟩⟩
      · exact ⟨z, Or.inr ⟨rfl, hD z⟩⟩
  have hrel (x y : X i) : r x y ↔ SelfAttachment.directRel p.toBallChart q.toBallChart hd
      a.val.toHomeomorph (EL x).val (EL y).val := by
    constructor
    · rintro ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨z, Or.inl ⟨hBD z, hDD z⟩⟩
      · exact ⟨z, Or.inr ⟨hBD z, hDD z⟩⟩
    · rintro ⟨z, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · exact ⟨z, Or.inl ⟨EL.injective (Subtype.ext (hx.trans (hBD z).symm)),
          EL.injective (Subtype.ext (hy.trans (hDD z).symm))⟩⟩
      · exact ⟨z, Or.inr ⟨EL.injective (Subtype.ext (hy.trans (hBD z).symm)),
          EL.injective (Subtype.ext (hx.trans (hDD z).symm))⟩⟩
  exact (Homeomorph.Quot.congrRight hρ).trans
    ((Homeomorph.sigmaQuotient X i r).trans
      (Homeomorph.sumCongr (Homeomorph.Quot.congr EL hrel) (Homeomorph.refl _)))

@[simp] theorem loopSeamQuotientHomeomorph_selected (a : BoundaryAttachment)
    (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) :
    loopSeamQuotientHomeomorph N endpoint chart s hloop hdisj a
      (Quot.mk _ ⟨endpoint s false, x⟩) =
        Sum.inl (Quot.mk _ (loopPuncturedFactorHomeomorph N endpoint chart s hloop x)) := by
  unfold loopSeamQuotientHomeomorph
  change Sum.map _ id ((Homeomorph.sigmaQuotient (PairedBallGluing.PuncturedFactor N endpoint chart)
    (endpoint s false) _) (Quot.mk _ ⟨endpoint s false, x⟩)) = _
  rw [Homeomorph.sigmaQuotient_mk_selected]
  rfl

@[simp] theorem loopSeamQuotientHomeomorph_remaining (a : BoundaryAttachment)
    (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val) :
    loopSeamQuotientHomeomorph N endpoint chart s hloop hdisj a
      (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩ := by
  unfold loopSeamQuotientHomeomorph
  change Sum.map _ id ((Homeomorph.sigmaQuotient (PairedBallGluing.PuncturedFactor N endpoint chart)
    (endpoint s false) _) (Quot.mk _ ⟨v.val, x⟩)) = _
  rw [Homeomorph.sigmaQuotient_mk_remaining]
  rfl

end DifferentialGeometry.Topology.ThreeManifold

end

section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))

theorem exists_loop_seam_homeomorph :
    let p := chart s false
    let q := loopSecondChart N endpoint chart s hloop
    let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
    let e := PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)
    ∃ S : SmoothSelfAttachment p q hd boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
      S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
    ∃ b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
      OrientedBallChart
        (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PairedBallLoop.E3) 2 →
        ∃ hx : (e i).chart x ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ,
          (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hd
            boundaryAttachment.val.toHomeomorph ⟨(e i).chart x, hx⟩)) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : PairedBallLoop.E3) 2)
        ((b j).chart '' closedBall (0 : PairedBallLoop.E3) 2)) ∧
      ∃ H : Quot (seamRel N endpoint chart hdisj s boundaryAttachment) ≃ₜ
        {y : (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).Carrier //
          y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoop.E3) 1} ⊕
        (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val),
        (∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
          ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
            y.val = F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hd
              boundaryAttachment.val.toHomeomorph
              (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val)) ∧
        (∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
          H (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩) ∧
        (∀ (i : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false})
          (z : sphere (0 : PairedBallLoop.E3) 1),
          ∃ y, H (Quot.mk _ ⟨endpoint i.val.1 i.val.2,
            boundaryPoint N endpoint chart hdisj i.val.1 i.val.2 z⟩) = Sum.inl y ∧
              y.val = (b i).chart z) := by
  dsimp only
  let p := chart s false
  let q := loopSecondChart N endpoint chart s hloop
  let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
  let e := PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)
  have hep (i) (x : PairedBallLoop.E3) (hx : x ∈ closedBall (0 : PairedBallLoop.E3) 2) :
      (e i).chart x ∉ p.chart '' closedBall (0 : PairedBallLoop.E3) 2 :=
    remainingIncidenceChart_avoids_incidence N endpoint chart s hdisj
      (endpoint s false) i false rfl x hx
  have heq (i) (x : PairedBallLoop.E3) (hx : x ∈ closedBall (0 : PairedBallLoop.E3) 2) :
      (e i).chart x ∉ q.chart '' closedBall (0 : PairedBallLoop.E3) 2 :=
    remainingIncidenceChart_avoids_incidence N endpoint chart s hdisj
      (endpoint s false) i true hloop x hx
  obtain ⟨S, F, b, hb, hbd, H₀, hH₀, hHchart⟩ :=
    ThreeManifold.exists_orientedBallChart_family_complement_homeomorph
      (N (endpoint s false)) p q hd e hep heq
      (pairwise_disjoint_remainingIncidenceChart_image N endpoint chart s (endpoint s false) hdisj)
  let L := loopSeamQuotientHomeomorph N endpoint chart s hloop hdisj boundaryAttachment
  let H := L.trans (Homeomorph.sumCongr H₀ (Homeomorph.refl _))
  have hfirst (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) :
      H (Quot.mk _ ⟨endpoint s false, x⟩) =
        Sum.inl (H₀ (Quot.mk _ (loopPuncturedFactorHomeomorph N endpoint chart s hloop x))) := by
    change (Homeomorph.sumCongr H₀ (Homeomorph.refl _))
      (loopSeamQuotientHomeomorph N endpoint chart s hloop hdisj boundaryAttachment
        (Quot.mk _ ⟨endpoint s false, x⟩)) = _
    rw [loopSeamQuotientHomeomorph_selected]
    rfl
  refine ⟨S, F, b, hb, hbd, H, ?_, ?_, ?_⟩
  · intro x
    exact ⟨_, hfirst x, hH₀ _⟩
  · intro v x
    change (Homeomorph.sumCongr H₀ (Homeomorph.refl _))
      (loopSeamQuotientHomeomorph N endpoint chart s hloop hdisj boundaryAttachment
        (Quot.mk _ ⟨v.val, x⟩)) = _
    rw [loopSeamQuotientHomeomorph_remaining]
    rfl
  · intro i z
    let x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) :=
      i.property.2 ▸ boundaryPoint N endpoint chart hdisj i.val.1 i.val.2 z
    have hxSigma : (⟨endpoint s false, x⟩ : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) =
        ⟨endpoint i.val.1 i.val.2, boundaryPoint N endpoint chart hdisj i.val.1 i.val.2 z⟩ :=
      boundary_cast_sigma N endpoint chart hdisj i.val.1 i.val.2 (endpoint s false) i.property.2 z
    have hxVal : x.val = (e i).chart z :=
      boundary_cast_chart N endpoint chart hdisj i.val.1 i.val.2 (endpoint s false) i.property.2 z
    let x' := loopPuncturedFactorHomeomorph N endpoint chart s hloop x
    have hx' : x'.val.val = (e i).chart z := hxVal
    have hp : (e i).chart z ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ :=
      hxVal ▸ x'.val.property
    have hu : (e i).chart z ∉ ⋃ j, (e j).chart '' ball (0 : PairedBallLoop.E3) 1 := hxVal ▸ x'.property
    refine ⟨H₀ (Quot.mk _ x'), ?_, ?_⟩
    · exact (congrArg (fun w => H (Quot.mk _ w)) hxSigma).symm.trans (hfirst x)
    · have heq' : x' = ⟨⟨(e i).chart z, hp⟩, hu⟩ := Subtype.ext (Subtype.ext hx')
      exact (congrArg (fun x => (H₀ (Quot.mk _ x)).val) heq').trans
        (hHchart i z (sphere_subset_closedBall.trans
          (_root_.Metric.closedBall_subset_closedBall (by norm_num)) z.property) hp hu)

end DifferentialGeometry.Topology.ThreeManifold

end

section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E)

abbrev PairedBallLoop.RemainingVertex := {v // v ≠ endpoint s false}

def loopFactor : Option (PairedBallLoop.RemainingVertex endpoint s) → ConnectedClosedOrientedManifold.{u} 3
  | none => connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift
  | some v => N v.val

def loopVertex (v : V) : Option (PairedBallLoop.RemainingVertex endpoint s) := by
  classical
  exact if hi : v = endpoint s false then none else some ⟨v, hi⟩

@[simp] theorem loopVertex_selected : loopVertex endpoint s (endpoint s false) = none := by
  simp [loopVertex]

@[simp] theorem loopVertex_remaining (v : PairedBallLoop.RemainingVertex endpoint s) :
    loopVertex endpoint s v.val = some v := by
  simp [loopVertex, v.property]

def loopFlag
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (e : {e // e ≠ s}) (t : Bool) :
    Σ v, OrientedBallChart (loopFactor N endpoint s v).toClosedOrientedManifold := by
  classical
  exact if hi : endpoint e.val t = endpoint s false then
    ⟨none, b ⟨(e.val, t), e.property, hi⟩⟩
  else ⟨some ⟨endpoint e.val t, hi⟩, chart e.val t⟩

theorem loopFlag_fst
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (e : {e // e ≠ s}) (t : Bool) :
    (loopFlag N endpoint chart s b e t).fst = loopVertex endpoint s (endpoint e.val t) := by
  classical
  unfold loopFlag loopVertex
  split_ifs <;> rfl

theorem loopFlag_flagMap_selected
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (e : {e // e ≠ s}) (t : Bool) (hi : endpoint e.val t = endpoint s false) (x : PairedBallLoop.E3) :
    PairedBallGluing.flagMap (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) (e, t) x =
      ⟨none, (b ⟨(e.val, t), e.property, hi⟩).chart x⟩ := by
  classical
  have h : loopFlag N endpoint chart s b e t = ⟨none, b ⟨(e.val, t), e.property, hi⟩⟩ := by
    unfold loopFlag
    rw [dite_eq_left hi]
  exact congrArg (fun p : Σ v, OrientedBallChart (loopFactor N endpoint s
      v).toClosedOrientedManifold =>
    (⟨p.fst, p.snd.chart x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) h

theorem loopFlag_flagMap_remaining
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (e : {e // e ≠ s}) (t : Bool) (hi : endpoint e.val t ≠ endpoint s false) (x : PairedBallLoop.E3) :
    PairedBallGluing.flagMap (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) (e, t) x =
      ⟨some ⟨endpoint e.val t, hi⟩, (chart e.val t).chart x⟩ := by
  classical
  have h : loopFlag N endpoint chart s b e t =
      ⟨some ⟨endpoint e.val t, hi⟩, chart e.val t⟩ := by
    unfold loopFlag
    rw [dite_eq_right hi]
  exact congrArg (fun p : Σ v, OrientedBallChart (loopFactor N endpoint s
      v).toClosedOrientedManifold =>
    (⟨p.fst, p.snd.chart x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) h

theorem pairwise_disjoint_loopFlag_image
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (hdisj : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))
    (hb : Pairwise fun p q => Disjoint ((b p).chart '' closedBall (0 : PairedBallLoop.E3) 2)
      ((b q).chart '' closedBall (0 : PairedBallLoop.E3) 2)) :
    Pairwise fun p q : {e // e ≠ s} × Bool =>
      Disjoint (PairedBallGluing.flagMap (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' closedBall (0 : PairedBallLoop.E3) 2)
      (PairedBallGluing.flagMap (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) q '' closedBall (0 : PairedBallLoop.E3) 2) := by
  classical
  let O := {e // e ≠ s} × Bool
  let original : O → E × Bool := fun p => (p.1.val, p.2)
  have horiginal : Function.Injective original := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : E × Bool => p.2) h)
  let F := PairedBallGluing.flagMap (loopFactor N endpoint s)
    (fun e t => (loopFlag N endpoint chart s b e t).fst)
    (fun e t => (loopFlag N endpoint chart s b e t).snd)
  let P : (Σ v, (loopFactor N endpoint s v).Carrier) →
      (loopFactor N endpoint s none).Carrier ⊕ (Σ v, (N v).Carrier) :=
    fun q => match q with
      | ⟨none, x⟩ => Sum.inl x
      | ⟨some v, x⟩ => Sum.inr ⟨v.val, x⟩
  have hclass (p : O) (x : PairedBallLoop.E3) :
      (∃ j : ThreeManifold.LFlag endpoint s, j.val = original p ∧ P (F p x) = Sum.inl ((b j).chart x)) ∨
      P (F p x) = Sum.inr (PairedBallGluing.flagMap N endpoint chart (original p) x) := by
    by_cases hi : endpoint p.1.val p.2 = endpoint s false
    · refine Or.inl ⟨⟨original p, p.1.property, hi⟩, rfl, ?_⟩
      rw [show F p x = _ from loopFlag_flagMap_selected N endpoint chart s b p.1 p.2 hi x]
    · refine Or.inr ?_
      rw [show F p x = _ from loopFlag_flagMap_remaining N endpoint chart s b p.1 p.2 hi x]
      rfl
  intro p q hpq
  rw [disjoint_left]
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have hxy : P (F p x) = P (F q y) := congrArg P (hxz.trans hyz.symm)
  rcases hclass p x with ⟨i, hi, hix⟩ | hix <;>
    rcases hclass q y with ⟨j, hj, hjy⟩ | hjy
  · have hv : (b i).chart x = (b j).chart y := Sum.inl.inj (hix.symm.trans (hxy.trans hjy))
    have hij : i ≠ j := fun h => hpq (horiginal (hi.symm.trans ((congrArg Subtype.val h).trans hj)))
    exact disjoint_left.mp (hb hij) ⟨x, hx, hv⟩ ⟨y, hy, rfl⟩
  · exact Sum.inl_ne_inr (hix.symm.trans (hxy.trans hjy))
  · exact Sum.inr_ne_inl (hix.symm.trans (hxy.trans hjy))
  · have hv := Sum.inr.inj (hix.symm.trans (hxy.trans hjy))
    exact disjoint_left.mp (hdisj (fun h => hpq (horiginal h))) ⟨x, hx, hv⟩ ⟨y, hy, rfl⟩

theorem loopFlag_holes_none
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (S : Set PairedBallLoop.E3) :
    (fun x : (loopFactor N endpoint s none).Carrier =>
      (⟨none, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) ⁻¹'
      (⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' S) =
      ⋃ p, (b p).chart '' S := by
  classical
  let F := PairedBallGluing.flagMap (loopFactor N endpoint s)
    (fun e t => (loopFlag N endpoint chart s b e t).fst)
    (fun e t => (loopFlag N endpoint chart s b e t).snd)
  have hinj : Function.Injective (fun x : (loopFactor N endpoint s none).Carrier =>
      (⟨none, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) := by
    intro x y h
    cases h
    rfl
  ext x
  constructor
  · intro hx
    obtain ⟨⟨e, t⟩, y, hy, hyx⟩ := mem_iUnion.mp hx
    change F (e, t) y = _ at hyx
    by_cases hi : endpoint e.val t = endpoint s false
    · have hf := loopFlag_flagMap_selected N endpoint chart s b e t hi y
      exact mem_iUnion.mpr ⟨⟨(e.val, t), e.property, hi⟩, y, hy, hinj (hf.symm.trans hyx)⟩
    · have hf := loopFlag_flagMap_remaining N endpoint chart s b e t hi y
      have hh := congrArg Sigma.fst (hf.symm.trans hyx)
      exact (Option.some_ne_none _ hh).elim
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨(⟨p.val.1, p.property.1⟩, p.val.2), y, hy, ?_⟩
    exact (loopFlag_flagMap_selected N endpoint chart s b
      ⟨p.val.1, p.property.1⟩ p.val.2 p.property.2 y).trans
      (congrArg (fun x : (loopFactor N endpoint s none).Carrier =>
        (⟨none, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) hyx)

private theorem loop_sigma_some_eq (v v' : PairedBallLoop.RemainingVertex endpoint s)
    (x : (N v.val).Carrier) (y : (N v'.val).Carrier)
    (h : (⟨v.val, x⟩ : Σ v, (N v).Carrier) = ⟨v'.val, y⟩) :
    (⟨some v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) = ⟨some v', y⟩ := by
  have hv : v = v' := Subtype.ext (congrArg Sigma.fst h)
  subst v'
  have hinj : Function.Injective (fun x : (N v.val).Carrier =>
      (⟨v.val, x⟩ : Σ v, (N v).Carrier)) := by
    intro x y h
    cases h
    rfl
  rw [hinj h]

theorem loopFlag_holes_some
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (hloop : endpoint s true = endpoint s false) (v : PairedBallLoop.RemainingVertex endpoint s) (S : Set PairedBallLoop.E3) :
    (fun x : (N v.val).Carrier =>
      (⟨some v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier)) ⁻¹'
      (⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' S) =
      (fun x : (N v.val).Carrier => (⟨v.val, x⟩ : Σ v, (N v).Carrier)) ⁻¹'
        (⋃ p, PairedBallGluing.flagMap N endpoint chart p '' S) := by
  classical
  let F := PairedBallGluing.flagMap (loopFactor N endpoint s)
    (fun e t => (loopFlag N endpoint chart s b e t).fst)
    (fun e t => (loopFlag N endpoint chart s b e t).snd)
  let P : (Σ v, (loopFactor N endpoint s v).Carrier) →
      (loopFactor N endpoint s none).Carrier ⊕ (Σ v, (N v).Carrier) :=
    fun q => match q with
      | ⟨none, x⟩ => Sum.inl x
      | ⟨some v, x⟩ => Sum.inr ⟨v.val, x⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨e, t⟩, y, hy, hyx⟩ := mem_iUnion.mp hx
    change F (e, t) y = _ at hyx
    by_cases hi : endpoint e.val t = endpoint s false
    · have hf := loopFlag_flagMap_selected N endpoint chart s b e t hi y
      have hh := congrArg Sigma.fst (hf.symm.trans hyx)
      exact (Option.some_ne_none _ hh.symm).elim
    · have hf := loopFlag_flagMap_remaining N endpoint chart s b e t hi y
      exact mem_iUnion.mpr ⟨(e.val, t), y, hy, Sum.inr.inj (congrArg P (hf.symm.trans hyx))⟩
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    have hpv : endpoint p.1 p.2 = v.val := congrArg Sigma.fst hyx
    have hi : endpoint p.1 p.2 ≠ endpoint s false := fun h => v.property (hpv.symm.trans h)
    have hps : p.1 ≠ s := by
      intro h
      obtain ⟨e, t⟩ := p
      dsimp at h hi
      subst e
      cases t
      · exact hi rfl
      · exact hi hloop
    refine mem_iUnion.mpr ⟨(⟨p.1, hps⟩, p.2), y, hy, ?_⟩
    exact (loopFlag_flagMap_remaining N endpoint chart s b ⟨p.1, hps⟩ p.2 hi y).trans
      (loop_sigma_some_eq N endpoint s ⟨endpoint p.1 p.2, hi⟩ v ((chart p.1 p.2).chart y) x hyx)

def loopPuncturedFactorHomeomorphSplit
    (b : ThreeManifold.LFlag endpoint s → OrientedBallChart (loopFactor N endpoint s
        none).toClosedOrientedManifold)
    (hloop : endpoint s true = endpoint s false) :
    (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) ≃ₜ
      {q : (loopFactor N endpoint s none).Carrier // q ∉ ⋃ p, (b p).chart '' ball (0 : PairedBallLoop.E3) 1} ⊕
      (Σ v : PairedBallLoop.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val) := by
  let N' := loopFactor N endpoint s
  let ep' := fun e t => (loopFlag N endpoint chart s b e t).fst
  let ch' := fun e t => (loopFlag N endpoint chart s b e t).snd
  let X := PairedBallGluing.PuncturedFactor N' ep' ch'
  let Y : Option (PairedBallLoop.RemainingVertex endpoint s) → Type u := fun v => match v with
    | none => {q : (N' none).Carrier // q ∉ ⋃ p, (b p).chart '' ball (0 : PairedBallLoop.E3) 1}
    | some v => PairedBallGluing.PuncturedFactor N endpoint chart v.val
  letI : ∀ v, TopologicalSpace (Y v) := fun v => by cases v <;> dsimp [Y] <;> infer_instance
  let h : ∀ v, X v ≃ₜ Y v := fun v => by
    cases v with
    | none =>
      apply Homeomorph.setCongr
        (s := {x : (N' none).Carrier |
          Sigma.mk none x ∉ ⋃ p, PairedBallGluing.flagMap N' ep' ch' p '' ball (0 : PairedBallLoop.E3) 1})
        (t := {q : (N' none).Carrier | q ∉ ⋃ p, (b p).chart '' ball (0 : PairedBallLoop.E3) 1})
      ext x
      exact not_congr (Set.ext_iff.mp (loopFlag_holes_none N endpoint chart s b (ball 0 1)) x)
    | some v =>
      apply Homeomorph.setCongr
        (s := {x : (N v.val).Carrier |
          Sigma.mk (some v) x ∉ ⋃ p, PairedBallGluing.flagMap N' ep' ch' p '' ball (0 : PairedBallLoop.E3) 1})
        (t := {x : (N v.val).Carrier |
          Sigma.mk v.val x ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoop.E3) 1})
      ext x
      exact not_congr (Set.ext_iff.mp (loopFlag_holes_some N endpoint chart s b hloop v (ball
          0 1)) x)
  exact (Homeomorph.sigmaCongrRight h).trans (Homeomorph.sigmaOption Y)

end DifferentialGeometry.Topology.ThreeManifold

end

section

namespace DifferentialGeometry.Topology.ThreeManifold
universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (t : Bool) →
    OrientedBallChart (N (endpoint e t)).toClosedOrientedManifold)
  (s : E)

private def loopSplitVal
    (b : ThreeManifold.LFlag endpoint s →
      OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold) :
    ({x : (loopFactor N endpoint s none).Carrier //
        x ∉ ⋃ p, (b p).chart '' ball (0 : PairedBallLoop.E3) 1} ⊕
      (Σ v : PairedBallLoop.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val)) →
        (loopFactor N endpoint s none).Carrier ⊕ (Σ v, (N v).Carrier) :=
  Sum.elim (fun x => Sum.inl x.val) (fun p => Sum.inr ⟨p.fst.val, p.snd.val⟩)

private theorem loopSplitVal_injective
    (b : ThreeManifold.LFlag endpoint s →
      OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold) :
    Function.Injective (loopSplitVal N endpoint chart s b) := by
  rintro (x | ⟨v, x⟩) (y | ⟨w, y⟩) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · have hval := Sum.inr.inj h
    have hv : v = w := Subtype.ext (congrArg Sigma.fst hval)
    subst w
    have hinj : Function.Injective (fun x : (N v.val).Carrier =>
        (⟨v.val, x⟩ : Σ v, (N v).Carrier)) := by
      intro x y h
      cases h
      rfl
    have hxy : x = y := Subtype.ext (hinj hval)
    subst y
    rfl

private def loopAmbientSplit :
    (Σ v, (loopFactor N endpoint s v).Carrier) →
      (loopFactor N endpoint s none).Carrier ⊕ (Σ v, (N v).Carrier)
  | ⟨none, x⟩ => Sum.inl x
  | ⟨some v, x⟩ => Sum.inr ⟨v.val, x⟩

private theorem loopPuncturedFactorHomeomorphSplit_val
    (b : ThreeManifold.LFlag endpoint s →
      OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold)
    (hloop : endpoint s true = endpoint s false)
    (x : Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) :
    loopSplitVal N endpoint chart s b
      (loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop x) =
        loopAmbientSplit N endpoint s ⟨x.fst, x.snd.val⟩ := by
  obtain ⟨v, x⟩ := x
  cases v <;> rfl

variable (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))

theorem exists_loop_homeomorph :
    let p := chart s false
    let q := loopSecondChart N endpoint chart s hloop
    let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
    let e := PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)
    ∃ S : SmoothSelfAttachment p q hd boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
      S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
    ∃ b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
      OrientedBallChart
        (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PairedBallLoop.E3) 2 →
        ∃ hx : (e i).chart x ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ,
          (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hd
            boundaryAttachment.val.toHomeomorph ⟨(e i).chart x, hx⟩)) ∧
      ∃ hb : Pairwise fun p q =>
        Disjoint (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) q '' closedBall (0 : PairedBallLoop.E3) 2),
        ∃ H : Quot (seamRel N endpoint chart hdisj s boundaryAttachment) ≃ₜ
          (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
            (fun e t => (loopFlag N endpoint chart s b e t).fst)
            (fun e t => (loopFlag N endpoint chart s b e t).snd) v),
          (∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
            ∃ y, loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
                (H (Quot.mk _ ⟨endpoint s false, x⟩)) = Sum.inl y ∧
              y.val = F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hd
                boundaryAttachment.val.toHomeomorph
                (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val)) ∧
          (∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
            loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
              (H (Quot.mk _ ⟨v.val, x⟩)) = Sum.inr ⟨v, x⟩) ∧
          ∀ (e : {e // e ≠ s}) (t : Bool) (z : sphere (0 : PairedBallLoop.E3) 1),
            H (Quot.mk _ ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩) =
              ⟨(loopFlag N endpoint chart s b e t).fst,
                boundaryPoint (loopFactor N endpoint s)
                  (fun e t => (loopFlag N endpoint chart s b e t).fst)
                  (fun e t => (loopFlag N endpoint chart s b e t).snd) hb e t z⟩ := by
  dsimp only
  obtain ⟨S, F, b, hb, hbd, H, hfirst, hu, hB⟩ :=
    exists_loop_seam_homeomorph N endpoint chart s hloop hdisj
  have hb' := pairwise_disjoint_loopFlag_image N endpoint chart s b hdisj hbd
  let J := loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
  let H' := H.trans J.symm
  refine ⟨S, F, b, hb, hb', H', ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hyval⟩ := hfirst x
    exact ⟨y, (J.apply_symm_apply _).trans hy, hyval⟩
  · intro v x
    exact (J.apply_symm_apply _).trans (hu v x)
  intro e t z
  apply J.injective
  change J (J.symm (H (Quot.mk _
    ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩))) = _
  refine (J.apply_symm_apply _).trans ?_
  apply loopSplitVal_injective N endpoint chart s b
  refine Eq.trans ?_ (loopPuncturedFactorHomeomorphSplit_val N endpoint chart s b hloop _).symm
  change loopSplitVal N endpoint chart s b
    (H (Quot.mk _ ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩)) =
      loopAmbientSplit N endpoint s
        (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) (e, t) z)
  by_cases hi : endpoint e.val t = endpoint s false
  · obtain ⟨y, hy, hyval⟩ := hB ⟨(e.val, t), e.property, hi⟩ z
    rw [hy, loopFlag_flagMap_selected N endpoint chart s b e t hi z]
    exact congrArg Sum.inl hyval
  · rw [hu ⟨endpoint e.val t, hi⟩, loopFlag_flagMap_remaining N endpoint chart s b e t hi z]
    rfl

end DifferentialGeometry.Topology.ThreeManifold

end

section

namespace DifferentialGeometry.Topology.ThreeManifold
universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (t : Bool) →
    OrientedBallChart (N (endpoint e t)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoop.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoop.E3) 2))
  (attachment : E → BoundaryAttachment) (hs : attachment s = boundaryAttachment)

private theorem map_loopSeamRel_iff
    {V' : Type*} (N' : V' → ConnectedClosedOrientedManifold.{u} 3)
    (endpoint' : {e // e ≠ s} → Bool → V')
    (chart' : (e : {e // e ≠ s}) → (t : Bool) →
      OrientedBallChart (N' (endpoint' e t)).toClosedOrientedManifold)
    (hdisj' : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N' endpoint' chart' p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap N' endpoint' chart' q '' closedBall (0 : PairedBallLoop.E3) 2))
    (F : (Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) →
      (Σ v, PairedBallGluing.PuncturedFactor N' endpoint' chart' v))
    (hF : ∀ (e : {e // e ≠ s}) (t : Bool) (z : sphere (0 : PairedBallLoop.E3) 1),
      F ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩ =
        ⟨endpoint' e t, boundaryPoint N' endpoint' chart' hdisj' e t z⟩)
    (e : {e // e ≠ s}) (x y : Σ v, PairedBallGluing.PuncturedFactor N' endpoint' chart' v) :
    Relation.Map (seamRel N endpoint chart hdisj e.val (attachment e.val)) F F x y ↔
      seamRel N' endpoint' chart' hdisj' e (attachment e.val) x y := by
  constructor
  · rintro ⟨p, q, ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hpx, hqy⟩
    · exact ⟨z, Or.inl ⟨hpx.symm.trans (hF e false z),
        hqy.symm.trans (hF e true ((attachment e.val).1 z))⟩⟩
    · exact ⟨z, Or.inr ⟨hqy.symm.trans (hF e false z),
        hpx.symm.trans (hF e true ((attachment e.val).1 z))⟩⟩
  · rintro ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, ⟨z, Or.inl ⟨rfl, rfl⟩⟩,
        hF e false z, hF e true ((attachment e.val).1 z)⟩
    · exact ⟨_, _, ⟨z, Or.inr ⟨rfl, rfl⟩⟩,
        hF e true ((attachment e.val).1 z), hF e false z⟩

include hs in
theorem exists_quotient_homeomorph_loop :
    let p := chart s false
    let q := loopSecondChart N endpoint chart s hloop
    let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
    let e := PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)
    ∃ S : SmoothSelfAttachment p q hd boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
      S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
    ∃ b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
      OrientedBallChart
        (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PairedBallLoop.E3) 2 →
        ∃ hx : (e i).chart x ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ,
          (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hd
            boundaryAttachment.val.toHomeomorph ⟨(e i).chart x, hx⟩)) ∧
      ∃ hb : Pairwise fun p q =>
        Disjoint (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' closedBall (0 : PairedBallLoop.E3) 2)
        (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) q '' closedBall (0 : PairedBallLoop.E3) 2),
        ∃ H : Quot (seamRel N endpoint chart hdisj s (attachment s)) ≃ₜ
          (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
            (fun e t => (loopFlag N endpoint chart s b e t).fst)
            (fun e t => (loopFlag N endpoint chart s b e t).snd) v),
          (∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
            ∃ y, loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
                (H (Quot.mk _ ⟨endpoint s false, x⟩)) = Sum.inl y ∧
              y.val = F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hd
                boundaryAttachment.val.toHomeomorph
                (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val)) ∧
          (∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
            loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
              (H (Quot.mk _ ⟨v.val, x⟩)) = Sum.inr ⟨v, x⟩) ∧
          (∀ (e : {e // e ≠ s}) (t : Bool) (z : sphere (0 : PairedBallLoop.E3) 1),
            H (Quot.mk _ ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩) =
              ⟨(loopFlag N endpoint chart s b e t).fst,
                boundaryPoint (loopFactor N endpoint s)
                  (fun e t => (loopFlag N endpoint chart s b e t).fst)
                  (fun e t => (loopFlag N endpoint chart s b e t).snd) hb e t z⟩ ) ∧
          ∃ J : Quot (fun x y => ∃ e,
              seamRel N endpoint chart hdisj e (attachment e) x y) ≃ₜ
            Quot (fun x y => ∃ e : {e // e ≠ s},
              seamRel (loopFactor N endpoint s)
                (fun e t => (loopFlag N endpoint chart s b e t).fst)
                (fun e t => (loopFlag N endpoint chart s b e t).snd) hb e (attachment e.val) x y),
            ∀ x, J (Quot.mk _ x) = Quot.mk _ (H (Quot.mk _ x)) := by
  dsimp only
  obtain ⟨S, F, b, hb, hb', H₀, hfirst, hu, hH₀⟩ :=
    exists_loop_homeomorph N endpoint chart s hloop hdisj
  let N' := loopFactor N endpoint s
  let endpoint' := fun e t => (loopFlag N endpoint chart s b e t).fst
  let chart' := fun e t => (loopFlag N endpoint chart s b e t).snd
  have heq (x y) : seamRel N endpoint chart hdisj s (attachment s) x y ↔
      seamRel N endpoint chart hdisj s boundaryAttachment x y := by rw [hs]
  let H := (Homeomorph.Quot.congrRight heq).trans H₀
  have hH : ∀ (e : {e // e ≠ s}) (t : Bool) (z : sphere (0 : PairedBallLoop.E3) 1),
      H (Quot.mk _ ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩) =
        ⟨endpoint' e t, boundaryPoint N' endpoint' chart' hb' e t z⟩ := by
    exact hH₀
  let r := fun e => seamRel N endpoint chart hdisj e (attachment e)
  let K := Homeomorph.Quot.indexedRelationStep r s H
  have hrel (x y : Σ v, PairedBallGluing.PuncturedFactor N' endpoint' chart' v) :
      (∃ e : {e // e ≠ s}, Relation.Map (r e.val)
        (H ∘ Quot.mk (r s)) (H ∘ Quot.mk (r s)) x y) ↔
      ∃ e : {e // e ≠ s}, seamRel N' endpoint' chart' hb' e (attachment e.val) x y := by
    apply exists_congr
    intro e
    exact map_loopSeamRel_iff N endpoint chart s hdisj attachment N' endpoint' chart' hb'
      (H ∘ Quot.mk (r s)) hH e x y
  let J := K.trans (Homeomorph.Quot.congrRight hrel)
  refine ⟨S, F, b, hb, hb', H, ?_, ?_, hH, J, fun _ => rfl⟩
  · exact hfirst
  · exact hu

end DifferentialGeometry.Topology.ThreeManifold

end
