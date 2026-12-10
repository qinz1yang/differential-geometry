module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NestedBoundarySphereTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugCutFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapMarking
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))
  (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
  {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

local notation "Cᵢ" i => E.plugComponentCutCarrier h hlin d hs heq hc hn i
local notation "Bᵢ" i => E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "Kᵢ" i => E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "zᵢ" i => E.plugCutFactorZero h hlin d hs heq hc hn i
local notation "B₀" => E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ

theorem plugPuncturedFactor_sphere_zero (i : Fin 2) (z : ClosureSphere.{u}) :
    (Bᵢ i).sphere 0 (z, halfZero) = (zᵢ i) z := by
  apply Subtype.ext
  have hz := E.plugSideBoundary_sphere_zero h hlin d hs hI heq hc hn hρ hρ1 havρ i z
  change ((Bᵢ i).sphere 0 (z, halfZero)).val = _ at hz
  exact hz.trans (sphereCutFullCollar_zero (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    0 (sphereCutBoundarySide i) z)

theorem plugPuncturedFactor_attaching_antipodal (z : ClosureSphere.{u}) :
    ((Kᵢ (1 : Fin 2)).attaching 0).symm ((Kᵢ (0 : Fin 2)).attaching 0 z) =
      ULift.up (boundaryAttachment.1 z.down) := by
  have ha := sphereCutCapMarking_antipodal (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    (Function.const (Fin 1) hI) (E.toTorus.external.shrink hρ hρ1)
    (E.toTorus.external_exhausted.trans
      (E.toTorus.external.shrink_image hρ hρ1).symm)
    (fun i => Function.const (Fin 1) (havρ i))
  change ((B₀).sphereCapOrientationData.attaching (0 : Fin 2)).symm.trans
    ((B₀).sphereCapOrientationData.attaching (1 : Fin 2)) = sphereCapBoundaryReflection at ha
  let a0 := (Kᵢ (0 : Fin 2)).attaching 0
  let a1 := (Kᵢ (1 : Fin 2)).attaching 0
  change a0.symm.trans a1 = sphereCapBoundaryReflection at ha
  change a1.symm (a0 z) = ULift.up (boundaryAttachment.1 z.down)
  apply a1.injective
  change a1 (a1.symm (a0 z)) = a1 (ULift.up (boundaryAttachment.1 z.down))
  rw [Diffeomorph.apply_symm_apply]
  have hanti : ULift.up (boundaryAttachment.1 z.down) = sphereCapBoundaryReflection z := rfl
  rw [hanti]
  have hp := congrArg (fun a => a (a0 (sphereCapBoundaryReflection z))) ha
  change a1 (a0.symm (a0 (sphereCapBoundaryReflection z))) =
    sphereCapBoundaryReflection (a0 (sphereCapBoundaryReflection z)) at hp
  rw [Diffeomorph.symm_apply_apply] at hp
  rw [hp]
  rcases (B₀).sphereCapOrientationData.choices (0 : Fin 2) with h0 | h0
  · have he0 : a0 = Diffeomorph.refl (𝓡 2) ClosureSphere.{u} ∞ := h0.2
    rw [he0]
    apply ULift.ext
    apply Subtype.ext
    exact (neg_neg _).symm
  · have he0 : a0 = sphereCapBoundaryReflection := h0.2
    rw [he0]
    apply ULift.ext
    apply Subtype.ext
    change -z.down.val = - - -z.down.val
    rw [neg_neg]

section Punctures
variable (M N : ConnectedClosedOrientedManifold.{u} 3)
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d1 : OrientedBallChart N.toClosedOrientedManifold)
  (K0 K1 : CompactCarrier.{u}) (hK0 : K0.kind = .withBoundary)
  (hK1 : K1.kind = .withBoundary)
  (P0 : Geometrization.GraphPresentation.TorusPairing (withBoundarySum K0 (E.plugComponentCutCarrier h hlin d hs heq hc hn
    (0 : Fin 2)) hK0 rfl))
  (P1 : Geometrization.GraphPresentation.TorusPairing (withBoundarySum K1 (E.plugComponentCutCarrier h hlin d hs heq hc hn
    (1 : Fin 2)) hK1 rfl))
  (eL : P0.QuotientSpace ≃ₜ c.toBallChart.Punctured)
  (eR : P1.QuotientSpace ≃ₜ d1.toBallChart.Punctured)
  (heL : ∀ z : ClosureSphere.{u},
    eL (P0.quotientMap (Sum.inr ((E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ (0 :
      Fin 2)).sphere 0
      ((E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ (0 : Fin 2)).attaching 0 z,
      halfZero)))) = c.toBallChart.boundaryMap z.down)
  (heR : ∀ z : ClosureSphere.{u},
    eR (P1.quotientMap (Sum.inr ((E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ (1 :
      Fin 2)).sphere 0
      ((E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ (1 : Fin 2)).attaching 0 z,
      halfZero)))) = d1.toBallChart.boundaryMap z.down)

include heL in
private theorem puncturedLeft_coordinate (z : ClosureSphere.{u}) :
    eL (P0.quotientMap (Sum.inr ((zᵢ(0 : Fin 2)) z))) =
      c.toBallChart.boundaryMap (((Kᵢ (0 : Fin 2)).attaching 0).symm z).down := by
  have hz := heL (((Kᵢ (0 : Fin 2)).attaching 0).symm z)
  rw [Diffeomorph.apply_symm_apply,
    E.plugPuncturedFactor_sphere_zero h hlin d hs hI heq hc hn hρ hρ1 havρ] at hz
  exact hz

include heR in
private theorem puncturedRight_coordinate (z : ClosureSphere.{u}) :
    eR (P1.quotientMap (Sum.inr ((zᵢ(1 : Fin 2)) z))) =
      d1.toBallChart.boundaryMap (((Kᵢ (1 : Fin 2)).attaching 0).symm z).down := by
  have hz := heR (((Kᵢ (1 : Fin 2)).attaching 0).symm z)
  rw [Diffeomorph.apply_symm_apply,
    E.plugPuncturedFactor_sphere_zero h hlin d hs hI heq hc hn hρ hρ1 havρ] at hz
  exact hz

variable {Q : Type u} [TopologicalSpace Q]
  (L : C(P0.QuotientSpace, Q)) (R : C(P1.QuotientSpace, Q))

def plugPuncturedFactorLeft : C(c.toBallChart.Punctured, Q) :=
  L.comp ⟨eL.symm, eL.symm.continuous⟩

def plugPuncturedFactorRight : C(d1.toBallChart.Punctured, Q) :=
  R.comp ⟨eR.symm, eR.symm.continuous⟩

variable {E h hlin d hs hI heq hc hn hρ hρ1 havρ M N c d1 K0 K1 hK0 hK1 P0 P1 eL eR L R}

include heL heR in
theorem plugPuncturedFactor_boundary_cross
    (hcross : ∀ x y, L x = R y ↔ ∃ z : ClosureSphere.{u},
      x = P0.quotientMap (Sum.inr ((zᵢ(0 : Fin 2)) z)) ∧
      y = P1.quotientMap (Sum.inr ((zᵢ(1 : Fin 2)) z))) :
    ∀ {x y}, L (eL.symm x) = R (eR.symm y) ↔ ∃ z,
      c.toBallChart.boundaryMap z = x ∧
      d1.toBallChart.boundaryMap (boundaryAttachment.1 z) = y := by
  let a0 := (Kᵢ (0 : Fin 2)).attaching 0
  let a1 := (Kᵢ (1 : Fin 2)).attaching 0
  have hleft := E.puncturedLeft_coordinate h hlin d hs hI heq hc hn hρ hρ1 havρ
    M c K0 hK0 P0 eL heL
  have hright := E.puncturedRight_coordinate h hlin d hs hI heq hc hn hρ hρ1 havρ
    N d1 K1 hK1 P1 eR heR
  have hanti := E.plugPuncturedFactor_attaching_antipodal
    h hlin d hs hI heq hc hn hρ hρ1 havρ
  intro x y
  constructor
  · intro hxy
    rcases (hcross _ _).mp hxy with ⟨z, hl, hr⟩
    let a := a0.symm z
    refine ⟨a.down, ?_, ?_⟩
    · exact (hleft z).symm.trans
        ((congrArg eL hl).symm.trans (eL.apply_symm_apply x))
    · have ha : a1.symm z = ULift.up (boundaryAttachment.1 a.down) :=
        (congrArg a1.symm (a0.apply_symm_apply z)).symm.trans (hanti a)
      exact (congrArg (fun w : ClosureSphere.{u} => d1.toBallChart.boundaryMap w.down)
        ha).symm.trans ((hright z).symm.trans
          ((congrArg eR hr).symm.trans (eR.apply_symm_apply y)))
  · rintro ⟨z, rfl, rfl⟩
    let raw := a0 (ULift.up z)
    apply (hcross _ _).mpr
    refine ⟨raw, ?_, ?_⟩
    · apply eL.injective
      exact (eL.apply_symm_apply _).trans
        ((congrArg (fun w : ClosureSphere.{u} => c.toBallChart.boundaryMap w.down)
          (a0.symm_apply_apply (ULift.up z))).symm.trans (hleft raw).symm)
    · apply eR.injective
      exact (eR.apply_symm_apply _).trans
        ((congrArg (fun w : ClosureSphere.{u} => d1.toBallChart.boundaryMap w.down)
          (hanti (ULift.up z))).symm.trans (hright raw).symm)

theorem plugPuncturedFactor_transport
    (hiL : Injective L) (hiR : Injective R) (hcover : range L ∪ range R = univ) :
    Continuous (fun x => L (eL.symm x)) ∧ Continuous (fun y => R (eR.symm y)) ∧
      Injective (fun x => L (eL.symm x)) ∧ Injective (fun y => R (eR.symm y)) ∧
      range (fun x => L (eL.symm x)) ∪ range (fun y => R (eR.symm y)) = univ := by
  refine ⟨L.continuous.comp eL.symm.continuous, R.continuous.comp eR.symm.continuous,
    hiL.comp eL.symm.injective, hiR.comp eR.symm.injective, ?_⟩
  have hleft : range (fun x => L (eL.symm x)) = range L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨eL.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨eL x, congrArg L (eL.symm_apply_apply x)⟩
  have hright : range (fun y => R (eR.symm y)) = range R := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨eR.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨eR x, congrArg R (eR.symm_apply_apply x)⟩
  rw [hleft, hright]
  exact hcover

end Punctures

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
end
end

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def plugSphereIndex (C D : CompactCarrier.{u}) (hC : C.kind = .withBoundary)
    (hD : D.kind = .withBoundary) [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]
    (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hcomp : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD) (right : Bool) :
    Fin DK.count := by
  subst K
  cases hcomp
  exact if right then rawBoundaryRightIndex C D hC hD else rawBoundaryLeftIndex C D hC hD

theorem plugSphereIndex_val (C D : CompactCarrier.{u})
    (hC : C.kind = .withBoundary) (hD : D.kind = .withBoundary)
    [ConnectedSpace C.Carrier] [ConnectedSpace D.Carrier]
    (K : CompactCarrier.{u}) (DK : K.Components)
    (hcut : K = C.withBoundarySum D hC hD)
    (hcomp : (hcut ▸ DK) = rawBoundarySumComponents C D hC hD) (right : Bool) :
    (plugSphereIndex C D hC hD K DK hcut hcomp right).val = if right then 1 else 0 := by
  subst K
  cases hcomp
  cases right <;> rfl

variable (K0 W K1 : CompactCarrier.{u})
  (hK0 : K0.kind = .withBoundary) (hW : W.kind = .withBoundary)
  (hK1 : K1.kind = .withBoundary)
  [ConnectedSpace K0.Carrier] [ConnectedSpace W.Carrier] [ConnectedSpace K1.Carrier]
  {N : CompactCarrier.{u}} (hN : N.kind = .withBoundary) [ConnectedSpace N.Carrier]
  (T1 : TorusPresentation N) (hcut1 : T1.cutCarrier = K0.withBoundarySum W hK0 hW)
  (hcomp1 : (hcut1 ▸ T1.components) = rawBoundarySumComponents K0 W hK0 hW)
  (Q : ConnectedClosedOrientedManifold.{u} 3) (T2 : TorusPresentation (Geometrization.carrier Q))
  (hcut2 : T2.cutCarrier = N.withBoundarySum K1 hN hK1)
  (hcomp2 : (hcut2 ▸ T2.components) = rawBoundarySumComponents N K1 hN hK1)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)

def plugSphereLift : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod (𝓘(ℝ)), sphereSignedCollarModel⟯
    (ClosureSphere.{u} × ℝ) :=
  (uliftDiffeomorph (I := 𝓡 2) (M := SphereTwo)).prodCongr (Diffeomorph.refl (𝓘(ℝ)) ℝ ∞)

def plugSphereLiftedChart :=
  nestedBoundarySpherePatch K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
    (plugSphereIndex K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    (plugSphereIndex_val K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    Q T2 hcut2 hcomp2
    (plugSphereIndex N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false)
    (plugSphereIndex_val N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false) d hs hI

def plugSphereCollarChart : PartialDiffeomorph ((𝓡 2).prod (𝓘(ℝ))) (𝓡 3)
    (SphereTwo × ℝ) Q.Carrier ∞ :=
  plugSphereLift.toPartialDiffeomorph.trans
    (plugSphereLiftedChart K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1 Q T2 hcut2 hcomp2 d hs hI)

local notation "qN" => plugSphereCollarChart K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
  Q T2 hcut2 hcomp2 d hs hI

private theorem plugSphereLiftedChart_source :
    (plugSphereLiftedChart K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
      Q T2 hcut2 hcomp2 d hs hI).source = sphereSignedCollarSource :=
  nestedBoundarySpherePatch_full_source K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
    (plugSphereIndex K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    (plugSphereIndex_val K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    Q T2 hcut2 hcomp2
    (plugSphereIndex N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false)
    (plugSphereIndex_val N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false) d hs hI

theorem plugSphereCollarChart_source : (qN).source = univ ×ˢ Ioo (-1) 1 := by
  ext p
  change (p ∈ univ ∧ (ULift.up p.1, p.2) ∈
    (plugSphereLiftedChart K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
      Q T2 hcut2 hcomp2 d hs hI).source) ↔ p ∈ univ ×ˢ Ioo (-1) 1
  rw [plugSphereLiftedChart_source]
  simp only [sphereSignedCollarSource, mem_univ, mem_prod, mem_Ioo, true_and]

theorem plugSphereCollarChart_apply (z : SphereTwo) (s : ℝ) (hs0 : -1 < s) (hs1 : s < 1) :
    qN (z, s) = T2.cutMap (hcut2.symm ▸ (Sum.inl
      (T1.cutMap (hcut1.symm ▸ (Sum.inr (d (ULift.up z, s)) :
        (K0.withBoundarySum W hK0 hW).Carrier))) :
          (N.withBoundarySum K1 hN hK1).Carrier)) := by
  exact nestedBoundarySpherePatch_apply K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
    (plugSphereIndex K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    (plugSphereIndex_val K0 W hK0 hW T1.cutCarrier T1.components hcut1 hcomp1 true)
    Q T2 hcut2 hcomp2
    (plugSphereIndex N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false)
    (plugSphereIndex_val N K1 hN hK1 T2.cutCarrier T2.components hcut2 hcomp2 false)
    d hs hI (ULift.up z, s) ⟨mem_univ _, hs0, hs1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))
  (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
  {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

local notation "Bᵢ" i => E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "Kᵢ" i => E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "uᵢ" i => E.plugCutFactor h hlin d hs heq hc hn i

def plugSphereAttaching (i : Fin 2) : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo :=
  (uliftDiffeomorph (I := 𝓡 2) (M := SphereTwo)).trans ((Kᵢ i).attaching 0) |>.trans
    (uliftDiffeomorph (I := 𝓡 2) (M := SphereTwo)).symm

local notation "aᵢ" i => E.plugSphereAttaching h hlin d hs hI heq hc hn hρ hρ1 havρ i

theorem plugSphereAttaching_antipodal (z : SphereTwo) :
    (aᵢ (1 : Fin 2)) (boundaryAttachment.1 z) = (aᵢ (0 : Fin 2)) z := by
  apply ULift.up_injective
  rw [show ULift.up ((aᵢ (1 : Fin 2)) (boundaryAttachment.1 z)) =
      (Kᵢ (1 : Fin 2)).attaching 0 (ULift.up (boundaryAttachment.1 z)) from ULift.up_down _,
    show ULift.up ((aᵢ (0 : Fin 2)) z) =
      (Kᵢ (0 : Fin 2)).attaching 0 (ULift.up z) from ULift.up_down _]
  have ha := E.plugPuncturedFactor_attaching_antipodal h hlin d hs hI heq hc hn
    hρ hρ1 havρ (ULift.up z)
  exact ((Kᵢ (1 : Fin 2)).attaching 0).apply_symm_apply ((Kᵢ (0 : Fin 2)).attaching 0
    (ULift.up z)) |>.symm.trans (congrArg ((Kᵢ (1 : Fin 2)).attaching 0) ha) |>.symm

private theorem plugSphereHalf_fold (i : Fin 2)
    (p : ClosureSphere.{u} × EuclideanHalfSpace 1) (hp : p ∈ sphereHalfCollarSource) :
    (uᵢ i) ((Bᵢ i).sphere 0 p) = d (sphereCutHalfSigned (sphereCutBoundarySide i) p) := by
  change sphereCutFold (boundedPlugCutCollars d) (((Bᵢ i).sphere 0 p).val) = _
  rw [E.plugSideBoundary_sphere_apply h hlin d hs hI heq hc hn hρ hρ1 havρ i p hp]
  exact sphereCutFullCollar_fold (boundedPlugCutCollars d)
    (boundedPlugCutCollars_source d hs) (Subsingleton.pairwise)
    0 (sphereCutBoundarySide i) p hp

variable (K0 K1 : CompactCarrier.{u}) (hK0 : K0.kind = .withBoundary)
  (hW : W.kind = .withBoundary) (hK1 : K1.kind = .withBoundary)
  [ConnectedSpace K0.Carrier] [ConnectedSpace W.Carrier] [ConnectedSpace K1.Carrier]
  {N : CompactCarrier.{u}} (hN : N.kind = .withBoundary) [ConnectedSpace N.Carrier]
  (T1 : TorusPresentation N) (hcut1 : T1.cutCarrier = K0.withBoundarySum W hK0 hW)
  (hcomp1 : (hcut1 ▸ T1.components) = rawBoundarySumComponents K0 W hK0 hW)
  (Q : ConnectedClosedOrientedManifold.{u} 3) (T2 : TorusPresentation (Geometrization.carrier Q))
  (hcut2 : T2.cutCarrier = N.withBoundarySum K1 hN hK1)
  (hcomp2 : (hcut2 ▸ T2.components) = rawBoundarySumComponents N K1 hN hK1)

local notation "qN" => plugSphereCollarChart K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
  Q T2 hcut2 hcomp2 d hs hI
def plugSphereNestedFold (x : W.Carrier) : Q.Carrier :=
  T2.cutMap (hcut2.symm ▸ (Sum.inl
    (T1.cutMap (hcut1.symm ▸ (Sum.inr x : (K0.withBoundarySum W hK0 hW).Carrier))) :
      (N.withBoundarySum K1 hN hK1).Carrier))

local notation "foldN" => plugSphereNestedFold K0 K1 hK0 hW hK1 hN T1 hcut1 Q T2 hcut2

include heq hc hn havρ in
theorem plugSphereCollarChart_positive (z : SphereTwo) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    qN ((aᵢ (0 : Fin 2)) z, 2 * s) = foldN ((uᵢ (0 : Fin 2))
      ((Bᵢ (0 : Fin 2)).sphere 0
        ((Kᵢ (0 : Fin 2)).attaching 0 (ULift.up z), halfSpacePoint (2 * s) (by positivity)))) := by
  refine (plugSphereCollarChart_apply K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
    Q T2 hcut2 hcomp2 d hs hI ((aᵢ (0 : Fin 2)) z) (2 * s)
    (lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one) (mul_nonneg zero_le_two hs0)) hs1).trans ?_
  exact congrArg (foldN)
    ((congrArg (fun w : ClosureSphere.{u} => d (w, 2 * s))
      (show ULift.up ((aᵢ (0 : Fin 2)) z) =
          (Kᵢ (0 : Fin 2)).attaching 0 (ULift.up z) from ULift.up_down _)).trans
      (E.plugSphereHalf_fold h hlin d hs hI heq hc hn hρ hρ1 havρ (0 : Fin 2)
        ((Kᵢ (0 : Fin 2)).attaching 0 (ULift.up z), halfSpacePoint (2 * s) (mul_nonneg zero_le_two hs0))
        hs1).symm)

include heq hc hn havρ in
theorem plugSphereCollarChart_negative (z : SphereTwo) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    qN ((aᵢ (1 : Fin 2)) z, -(2 * s)) = foldN ((uᵢ (1 : Fin 2))
      ((Bᵢ (1 : Fin 2)).sphere 0
        ((Kᵢ (1 : Fin 2)).attaching 0 (ULift.up z), halfSpacePoint (2 * s) (by positivity)))) := by
  refine (plugSphereCollarChart_apply K0 W K1 hK0 hW hK1 hN T1 hcut1 hcomp1
    Q T2 hcut2 hcomp2 d hs hI ((aᵢ (1 : Fin 2)) z) (-(2 * s))
    (neg_lt_neg hs1)
    (lt_of_le_of_lt (neg_nonpos.mpr (mul_nonneg zero_le_two hs0)) zero_lt_one)).trans ?_
  exact congrArg (foldN)
    ((congrArg (fun w : ClosureSphere.{u} => d (w, -(2 * s)))
      (show ULift.up ((aᵢ (1 : Fin 2)) z) =
          (Kᵢ (1 : Fin 2)).attaching 0 (ULift.up z) from ULift.up_down _)).trans
      (E.plugSphereHalf_fold h hlin d hs hI heq hc hn hρ hρ1 havρ (1 : Fin 2)
        ((Kᵢ (1 : Fin 2)).attaching 0 (ULift.up z), halfSpacePoint (2 * s) (mul_nonneg zero_le_two hs0))
        hs1).symm)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
