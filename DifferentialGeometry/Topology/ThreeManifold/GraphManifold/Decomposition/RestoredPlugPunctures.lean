module

public import DifferentialGeometry.Topology.Manifold.BoundaryCollar.Shrinking
public import DifferentialGeometry.Topology.Manifold.ClosedOrientedProperties
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryCappingCommutation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreMarkedRestoration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MarkedRestorationOrientation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugComponentCapCharts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugCoreCollarTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugMarkedFactorRestoration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugSideCapping
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RestorationPatchTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.TorusPairing
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private theorem germScale_derivative {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanHalfSpace 1) (v : TangentSpace (𝓡∂ 1) x) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfSpaceScale hρ) x v = ρ • v := by
  let A := PiLp.equivOfUnique 2 ℝ (fun k : Fin 1 => ℝ)
  apply A.injective
  have h := (hasMFDerivAt_halfSpaceOneCoordinate x).const_smul ρ
  have he : (fun s : EuclideanHalfSpace 1 => ρ * s.val 0) =
      (fun s : EuclideanHalfSpace 1 => s.val 0) ∘ halfSpaceScale hρ := by
    funext s
    exact (halfSpaceScale_coord hρ s).symm
  change HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ)
    (fun s : EuclideanHalfSpace 1 => ρ * s.val 0) x (ρ • A.toContinuousLinearMap) at h
  rw [he] at h
  have hAx := hasMFDerivAt_halfSpaceOneCoordinate (halfSpaceScale hρ x)
  have hc := mfderiv_comp_apply x hAx.mdifferentiableAt
    ((halfSpaceScale hρ).contMDiff.mdifferentiableAt (by decide)) v
  have hv := congrArg (fun L => L v) h.mfderiv
  have hc' : mfderiv (𝓡∂ 1) 𝓘(ℝ)
      ((fun s : EuclideanHalfSpace 1 => s.val 0) ∘ halfSpaceScale hρ) x v =
      A (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfSpaceScale hρ) x v) := by
    exact hc.trans (congrArg
      (fun L => L (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfSpaceScale hρ) x v))
      hAx.mfderiv)
  exact hc'.symm.trans (hv.trans (A.map_smul ρ v).symm)

private theorem germShrink_positive {ρ : ℝ} (hρ : 0 < ρ) (t : Torus)
    (O : Orientation ℝ (TangentSpace halfCollarModel (t, halfZero)) (Fin 3)) :
    Orientation.map (Fin 3)
      ((DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ).mfderivToContinuousLinearEquiv
        (by simp) (t, halfZero)).toLinearEquiv O = O := by
  let L : TangentSpace halfCollarModel (t, halfZero) ≃ₗ[ℝ]
      TangentSpace halfCollarModel (t, halfZero) :=
    ((DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ).mfderivToContinuousLinearEquiv
      (by decide) (t, halfZero)).toLinearEquiv
  have he : L.toLinearMap =
      LinearMap.prodMap
        (LinearMap.id : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] _)
        (ρ • LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := by
    ext v
    change mfderiv halfCollarModel halfCollarModel
      (Prod.map id (halfSpaceScale hρ)) (t, halfZero) v = _
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((halfSpaceScale hρ).contMDiff.mdifferentiableAt (by decide)), mfderiv_id]
    change (v.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfSpaceScale hρ) halfZero v.2) =
      (v.1, ρ • v.2)
    exact Prod.ext rfl (germScale_derivative hρ halfZero v.2)
  apply (Orientation.map_eq_iff_det_pos O L (by
    change 3 = Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
    simp)).mpr
  erw [he, LinearMap.det_prodMap, LinearMap.det_smul]
  simpa using hρ

private theorem germOrientation_point (C : CompactCarrier.{u})
    (x y : C.Carrier) (hxy : x = y) :
    C.orientation.orientation x = C.orientation.orientation y := by
  subst y
  rfl

private theorem germRight_transfer (C : CompactCarrier.{u})
    (l r : Torus × EuclideanHalfSpace 1 → C.Carrier)
    (R : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hR : R.source = halfCollarSource) {ρ : ℝ} (hρ : 0 < ρ)
    (hgerm : ∀ t : Torus, r =ᶠ[𝓝 (t, halfZero)]
      R ∘ DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ)
    (hrev : ReversesBoundaryOrientation C l r) : ReversesBoundaryOrientation C l R := by
  intro t
  obtain ⟨A, B, hA, hB, hO⟩ := hrev t
  let N : TangentSpace halfCollarModel (t, halfZero) ≃ₗ[ℝ]
      TangentSpace halfCollarModel (t, halfZero) :=
    ((DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ).mfderivToContinuousLinearEquiv
      (by decide) (t, halfZero)).toLinearEquiv
  let B' : TangentSpace halfCollarModel (t, halfZero) ≃ₗ[ℝ]
      TangentSpace C.model (R (t, halfZero)) :=
    carrierSurgeryPatchTangentEquiv R (hR.symm ▸ zero_mem_halfCollarSource t)
  have hfix : DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ (t, halfZero) = (t, halfZero) := by
    exact Prod.ext rfl (halfSpaceScale_halfZero hρ)
  have hzero : r (t, halfZero) = R (t, halfZero) :=
    (hgerm t).eq_of_nhds.trans (congrArg R hfix)
  have hder : B = N.trans B' := by
    apply LinearEquiv.ext
    intro v
    have hd := congrArg (fun D => D v) ((hgerm t).mfderiv_eq (I := halfCollarModel) (I' := C.model))
    have hc := mfderiv_comp_apply (t, halfZero)
      (R.mdifferentiableAt (by decide) (by rw [hfix]; exact hR.symm ▸ zero_mem_halfCollarSource t))
      ((DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ).contMDiff.mdifferentiableAt (by decide)) v
    have hc' : mfderiv halfCollarModel C.model
        (R ∘ DifferentialGeometry.Topology.Manifold.BoundaryCollar.halfSpaceScale (IX := torusModel) hρ) (t, halfZero) v = B' (N v) := by
      exact hc.trans (congrArg (fun D => D (N v))
        (_root_.mfderiv_congr_point (I := halfCollarModel) (I' := C.model) (f := R) hfix))
    exact (hB v).trans (hd.trans hc')
  let o := Orientation.map (Fin 3) B.symm (C.orientation.orientation (r (t, halfZero)))
  have hmap : Orientation.map (Fin 3) B' o = C.orientation.orientation (R (t, halfZero)) := by
    have hn := germShrink_positive hρ t o
    change Orientation.map (Fin 3) N o = o at hn
    have hb : Orientation.map (Fin 3) B o = C.orientation.orientation (r (t, halfZero)) :=
      (Orientation.map (Fin 3) B).apply_symm_apply _
    have ht := DifferentialGeometry.orientation_map_trans N B' o
    have he : Orientation.map (Fin 3) B o =
        Orientation.map (Fin 3) B' (Orientation.map (Fin 3) N o) :=
      (congrArg (fun L : TangentSpace halfCollarModel (t, halfZero) ≃ₗ[ℝ]
        TangentSpace C.model (R (t, halfZero)) => Orientation.map (Fin 3) L o) hder).trans ht
    exact (congrArg (Orientation.map (Fin 3) B') hn).symm.trans
      (he.symm.trans (hb.trans (germOrientation_point C _ _ hzero)))
  have ho : o = Orientation.map (Fin 3) B'.symm
      (C.orientation.orientation (R (t, halfZero))) := by
    exact ((Orientation.map (Fin 3) B').symm_apply_apply o).symm.trans
      (congrArg (Orientation.map (Fin 3) B'.symm) hmap)
  refine ⟨A, B', hA, fun v => rfl, ?_⟩
  exact hO.trans (congrArg Neg.neg ho)

private def germMatched {C : CompactCarrier.{u}}
    (r : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ :=
  (f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans r

private theorem germMatched_source {C : CompactCarrier.{u}}
    (r : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞) (hr : r.source = halfCollarSource)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    (germMatched r f).source = halfCollarSource := by
  ext p
  change (p ∈ univ ∧ (f p.1, p.2) ∈ r.source) ↔ p ∈ halfCollarSource
  rw [hr]
  simp only [mem_univ, true_and]
  rfl

theorem markedCollarGermOrientation
    (K S : CompactCarrier.{u})
    (hK : K.kind = .withBoundary) (hS : S.kind = .withBoundary)
    [Nonempty K.Carrier] [Nonempty S.Carrier]
    (Γ : Geometrization.GraphPresentation.BoundaryTori K 1) (E : Geometrization.GraphPresentation.BoundaryTori S 1)
    (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier)
    (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ)
    (hgerm : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource → p.2.val 0 < δ →
      g (solidCollar.{u} 1 (p.1, halfSpaceScale hρ p.2)) = E.collar 0 (ψ p.1, p.2))
    (ε : Bool)
    (hrev : ReversesBoundaryOrientation (withBoundarySum K S hK hS)
      (boundaryPortLeftCollar K S hK hS Γ)
      (fun p => boundaryPortRightCollar K S hK hS E 0
        (markedRestorationMatching ψ ε p.1, p.2))) :
    ReversesBoundaryOrientation (withBoundarySum K S hK hS)
      (boundaryPortLeftCollar K S hK hS Γ)
      (fun p => boundaryPortRightCollar K S hK hS (markedSolidBoundary S g ψ) 0
        (markedRestorationMatching ψ ε p.1, p.2)) := by
  let f := markedRestorationMatching ψ ε
  let R := germMatched (boundaryPortRightCollar K S hK hS (markedSolidBoundary S g ψ) 0) f
  have hR : R.source = halfCollarSource := germMatched_source _
    (boundaryPortRightCollar_source K S hK hS (markedSolidBoundary S g ψ) 0) f
  apply germRight_transfer (withBoundarySum K S hK hS)
    (boundaryPortLeftCollar K S hK hS Γ)
    (fun p => boundaryPortRightCollar K S hK hS E 0 (f p.1, p.2)) R hR hρ
  · intro t
    have hd : {p : Torus × EuclideanHalfSpace 1 | p.2.val 0 < δ} ∈ 𝓝 (t, halfZero) :=
      (isOpen_lt (contMDiff_halfSpaceOneCoordinate.continuous.comp continuous_snd)
        continuous_const).mem_nhds hδ
    filter_upwards [isOpen_halfCollarSource.mem_nhds
      (zero_mem_halfCollarSource t), hd] with p hp hpδ
    change boundaryPortRightCollar K S hK hS E 0 (f p.1, p.2) =
      boundaryPortRightCollar K S hK hS (markedSolidBoundary S g ψ) 0
        (f p.1, halfSpaceScale hρ p.2)
    rw [boundaryPortRightCollar_apply, boundaryPortRightCollar_apply,
      markedSolidBoundary_collar]
    apply congrArg Sum.inr
    have hg := hgerm (ψ.symm (f p.1), p.2) hp hpδ
    rw [ψ.apply_symm_apply] at hg
    exact hg.symm
  · exact hrev

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RelativeSphereCapping

variable (C1 C2 S : CompactCarrier.{u})
  (hC1 : C1.kind = .withBoundary) (hC2 : C2.kind = .withBoundary)
  (hS : S.kind = .withBoundary)
  [Nonempty C1.Carrier] [Nonempty C2.Carrier] [Nonempty S.Carrier]
  (B : MixedBoundaryCertificate C2) (ht : B.torusCount = 1)
  (K : RelativeSphereCapping C2 S B) (E1 : Geometrization.GraphPresentation.BoundaryTori C1 1)
  (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hr0 : ReversesBoundaryOrientation (withBoundarySum C1 C2 hC1 hC2)
    (boundaryPortLeftCollar C1 C2 hC1 hC2 E1)
    (fun p => boundaryPortRightCollar C1 C2 hC1 hC2 (boundaryCappingTori C2 B ht) 0
      (f p.1, p.2)))
  (hr1 : ReversesBoundaryOrientation (withBoundarySum C1 S hC1 hS)
    (boundaryPortLeftCollar C1 S hC1 hS E1)
    (fun p => boundaryPortRightCollar C1 S hC1 hS
      (boundaryCappingRetained C2 S B ht K) 0 (f p.1, p.2)))

local notation "P0" => boundaryCappingUncappedPairing C1 C2 hC1 hC2 B ht E1 f hr0
local notation "P1" => boundaryCappingCappedPairing C1 C2 S hC1 hS B ht K E1 f hr1
local notation "core" => boundaryCappingCore C1 C2 S hC1 hC2 hS B ht K E1 f hr0 hr1
local notation "cap" => boundaryCappingCap C1 C2 S hC1 hS B ht K E1 f hr1

def boundaryCappingFactorLeftPoint : C1.Carrier :=
  E1.collar 0 (DehnFilling.torusBase, halfSpacePoint (1 / 2) (by norm_num))

omit [Nonempty C1.Carrier] in
theorem boundaryCappingFactorLeftPoint_interior :
    C1.model.IsInteriorPoint (boundaryCappingFactorLeftPoint C1 E1) := by
  let p : Torus × EuclideanHalfSpace 1 := (DehnFilling.torusBase, halfSpacePoint (1 / 2) (by norm_num))
  have hp : p ∈ (E1.collar 0).source := by
    rw [E1.source_eq]
    change (1 / 2 : ℝ) < 1
    norm_num
  have hi : halfCollarModel.IsInteriorPoint p := by
    apply DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.halfCollarModel_isInteriorPoint
    change (0 : ℝ) < 1 / 2
    norm_num
  exact ((E1.collar 0).isLocalDiffeomorphAt halfCollarModel C1.model ∞ hp).isInteriorPoint_iff
    (by simp) |>.mp hi

include hC2 hr0 in
theorem boundaryCappingLeftInterior_avoidsClosedCaps (x : C1.Carrier)
    (hx : C1.model.IsInteriorPoint x) :
    (P1).quotientMap (Sum.inl x) ∉ ⋃ i, range (cap i) := by
  intro hm
  obtain ⟨i, a, ha⟩ := mem_iUnion.mp hm
  have hmem : core ((P0).quotientMap (Sum.inl x)) ∈ range core ∩ range (cap i) :=
    ⟨⟨_, rfl⟩, ⟨a, ha⟩⟩
  rw [boundaryCapping_core_cap_intersection] at hmem
  obtain ⟨z, hz⟩ := hmem
  have he := (boundaryCappingCore_isEmbedding C1 C2 S hC1 hC2 hS B ht K E1 f hr0 hr1).injective hz
  have hr := Quotient.exact he
  change (P0).gluing.rel
    (Sum.inr (B.sphere i (z, halfZero))) (Sum.inl x) at hr
  have hr' := (Geometrization.GraphPresentation.TorusPairing.gluing_rel_iff (P0)
    (Sum.inr (B.sphere i (z, halfZero))) (Sum.inl x)).mp hr
  rcases hr' with he | ⟨j, t, h | h⟩
  · exact Sum.inr_ne_inl he
  · have he : Sum.inr (B.sphere i (z, halfZero)) = Sum.inl (E1.torusMap 0 t) := h.1
    exact Sum.inr_ne_inl he
  · have he : Sum.inl x = Sum.inl (E1.torusMap 0 t) := h.1
    have hx' : x = E1.torusMap 0 t := Sum.inl_injective he
    have hb : C1.model.IsBoundaryPoint x := hx'.symm ▸ E1.boundary_zero 0 t
    exact (C1.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb

include hC2 hr0 in
theorem boundaryCappingFactorLeftPoint_avoidsClosedCaps :
    (P1).quotientMap (Sum.inl (boundaryCappingFactorLeftPoint C1 E1)) ∉ ⋃ i, range (cap i) :=
  boundaryCappingLeftInterior_avoidsClosedCaps C1 C2 S hC1 hC2 hS B ht K E1 f hr0 hr1
    (boundaryCappingFactorLeftPoint C1 E1) (boundaryCappingFactorLeftPoint_interior C1 E1)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RelativeSphereCapping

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
  (i : Fin 2) (M : ConnectedClosedOrientedManifold.{u} 3)
  (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
    (PlaneLift.{u} × Circle) M.Carrier ∞)
  (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)

variable (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1
  havρ i).model⟯ (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier) (ε :
  Bool)

include h3 g in
theorem exists_restoredPlugCapBallChart :
    ∃ c : BallChart 3 (𝓡 3) M.Carrier,
      c.chart.source = Metric.ball 0 (5 / 2) ∧
      (∀ x, c.chart x = regularFibreRestorationFill M φ ((markedRestorationSolidMap
        (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) g ε).symm
        ((E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i).chart x))) ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin 3)), c.chart '' A =
        (regularFibreRestorationFill M φ ∘ (markedRestorationSolidMap (E.plugComponentCapCarrier h
          hlin d hs hI heq hc hn hρ hρ1 havρ i) g ε).symm) '' ((E.plugComponentCapBallChart h hlin
          d hs hI heq hc hn hρ hρ1 havρ i).chart '' A)) ∧
      ∀ t : Torus, φ (ULift.up ((5 / 4 : ℝ) • (t.1 : ℂ)), t.2) ∈ c.interior := by
  let C := E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let a := E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let G := markedRestorationSolidMap C g ε
  have hx : (0 : EuclideanSpace ℝ (Fin 3)) ∈ a.chart.source :=
    a.closedBall_subset_source (by simp)
  obtain ⟨q, hq, ht, he⟩ :=
    exists_restorationTransportedPatch M φ h3 C G a.chart 0 hx
  let c : BallChart 3 (𝓡 3) M.Carrier :=
    { chart := q
      closedBall_subset_source := hq.symm ▸ a.closedBall_subset_source }
  refine ⟨c, hq.trans
    (E.plugComponentCapChart_source h hlin d hs hI heq hc hn hρ hρ1 havρ i), he, ?_, ?_⟩
  · intro A
    rw [← Set.image_comp]
    exact Set.image_congr (fun x hx => he x)
  · intro t hm
    obtain ⟨x, hx, hpoint⟩ := hm
    let p0 : PlaneLift.{u} × Circle := (ULift.up ((5 / 4 : ℝ) • (t.1 : ℂ)), t.2)
    have hnorm : ‖p0.1.down‖ = 5 / 4 := by
      change ‖(5 / 4 : ℝ) • (t.1 : ℂ)‖ = 5 / 4
      rw [norm_smul]
      norm_num
    have hsrc : p0 ∈ φ.source := h3 (by change ‖p0.1.down‖ ≤ 3; rw [hnorm]; norm_num)
    have himg : φ p0 ∈ range (regularFibreRestorationFill M φ) :=
      ⟨G.symm (a.chart x), (he x).symm.trans hpoint⟩
    rw [regularFibreRestorationFill_range] at himg
    obtain ⟨p, hp, hpeq⟩ := himg
    have hps : p ∈ φ.source := by
      apply h3
      change ‖p.1.down‖ ≤ 3
      change ‖p.1.down‖ ≤ 1 at hp
      linarith
    have hpp : p = p0 := φ.injOn hps hsrc hpeq
    have hn0 : ‖p0.1.down‖ ≤ 1 := hpp ▸ hp
    rw [hnorm] at hn0
    norm_num at hn0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.GraphManifold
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
  (i : Fin 2) (M : ConnectedClosedOrientedManifold.{u} 3)
  (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
    (PlaneLift.{u} × Circle) M.Carrier ∞)
  (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)

local notation "Sᵢ" => E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "Pᵢ" => E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i

variable (K : CompactCarrier.{u}) (hK : K.kind = .withBoundary)
  (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
  (hι : ContMDiff K.model (𝓡 3) ∞ ι)
  (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
    ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
  (hO : ∀ x, ∃ H : TangentSpace K.model x ≃L[ℝ] TangentSpace (𝓡 3) (ι x),
    H.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι x ∧
    Orientation.map (Fin 3) H.toLinearEquiv (K.orientation.orientation x) =
      M.orientation.orientation (ι x))
  (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ
    i).model⟯ (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier)
  (ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (ε : Bool)

variable (hrev :
  let : Nonempty K.Carrier := ⟨Γ.collar 0 (DehnFilling.torusBase, halfZero)⟩
  let : Nonempty (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier :=
    ⟨(E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i).chart 0⟩
  ReversesBoundaryOrientation (withBoundarySum K (E.plugComponentCapCarrier h hlin d hs hI heq
    hc hn hρ hρ1 havρ i) hK rfl)
    (boundaryPortLeftCollar K (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i)
    hK rfl Γ)
    (fun p => boundaryPortRightCollar K (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ
    hρ1 havρ i) hK rfl (markedSolidBoundary (E.plugComponentCapCarrier h hlin d hs hI heq hc hn
    hρ hρ1 havρ i) g ψ) 0
      (markedRestorationMatching ψ ε p.1, p.2)))

private theorem restoredPlugOrientation_map
    (L K H : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (o o' p q q' : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3))
    (hL : L = K.trans H) (ho : o = o')
    (hK : Orientation.map (Fin 3) K o' = p)
    (hH : Orientation.map (Fin 3) H p = q) (hq : q = q') :
    Orientation.map (Fin 3) L o = q' := by
  rw [ho, hL, DifferentialGeometry.orientation_map_trans, hK, hH, hq]

include h3 hι hΓ hO hrev in
theorem exists_restoredPlugOrientedBallChart :
    ∃ c : OrientedBallChart M.toClosedOrientedManifold,
      c.chart.source = Metric.ball 0 (5 / 2) ∧
      (∀ x, c.chart x = regularFibreRestorationFill M φ
        ((markedRestorationSolidMap (Sᵢ) g ε).symm ((Pᵢ).chart x))) ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin 3)), c.chart '' A =
        (regularFibreRestorationFill M φ ∘ (markedRestorationSolidMap (Sᵢ) g ε).symm) ''
          ((Pᵢ).chart '' A)) ∧
      ∀ t : Torus, φ (ULift.up ((5 / 4 : ℝ) • (t.1 : ℂ)), t.2) ∈ c.toBallChart.interior := by
  let : Nonempty K.Carrier := ⟨Γ.collar 0 (DehnFilling.torusBase, halfZero)⟩
  let : Nonempty (Sᵢ).Carrier := ⟨(E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1
    havρ i).chart 0⟩
  obtain ⟨c, hcs, hcx, hcimage, hrad⟩ := E.exists_restoredPlugCapBallChart
    h hlin d hs hI heq hc hn hρ hρ1 havρ i M φ h3 g ε
  have hpositive : ∀ x, ∀ hx : x ∈ c.chart.source,
      Orientation.map (Fin 3) (Manifold.carrierSurgeryPatchTangentEquiv c.chart hx)
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation) =
        M.orientation.orientation (c.chart x) := by
    intro x hx
    have hp : x ∈ (Pᵢ).chart.source :=
      (E.plugComponentCapChart_source h hlin d hs hI heq hc hn hρ hρ1 havρ i).symm.subset
        (hcs.subset hx)
    let f := markedRestorationFill M φ (Sᵢ) g ε
    obtain ⟨H, hH, hHO⟩ := markedRestorationFill_positive M φ h3 K (Sᵢ) hK rfl
      ι Γ hι hΓ hO g ψ ε hrev ((Pᵢ).chart x)
    have hf : (c.chart : EuclideanSpace ℝ (Fin 3) → M.Carrier) = f ∘ (Pᵢ).chart :=
      funext hcx
    have hd : mfderiv (𝓡 3) (𝓡 3) c.chart x =
        (mfderiv (Sᵢ).model (𝓡 3) f ((Pᵢ).chart x)).comp
          (mfderiv (𝓡 3) (Sᵢ).model (Pᵢ).chart x) := by
      rw [hf]
      exact mfderiv_comp x
        ((markedRestorationFill_smooth M φ h3 (Sᵢ) g ε).mdifferentiableAt (by simp))
        ((Pᵢ).chart.mdifferentiableAt (by simp) hp)
    let H' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := H.toLinearEquiv
    have hchain : Manifold.carrierSurgeryPatchTangentEquiv c.chart hx =
        (Manifold.carrierSurgeryPatchTangentEquiv (Pᵢ).chart hp).trans H' := by
      apply LinearEquiv.ext
      intro v
      change mfderiv (𝓡 3) (𝓡 3) c.chart x v =
        H.toContinuousLinearMap (mfderiv (𝓡 3) (Sᵢ).model (Pᵢ).chart x v)
      rw [hH]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) hd
    have hstd : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
        (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation =
        sphereCapEuclideanOrientation := by
      have hb : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace x).symm.toLinearEquiv =
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
        ext k
        rfl
      exact congrArg Module.Basis.orientation hb
    have hP := E.plugComponentCapChart_positive h hlin d hs hI heq hc hn hρ hρ1 havρ i x hp
    have hH'O : Orientation.map (Fin 3) H' ((Sᵢ).orientation.orientation ((Pᵢ).chart x)) =
        M.orientation.orientation (f ((Pᵢ).chart x)) := hHO
    have ht : M.orientation.orientation (f ((Pᵢ).chart x)) =
        M.orientation.orientation (c.chart x) := by
      have hpoint : f ((Pᵢ).chart x) = c.chart x := (hcx x).symm
      exact DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.orientation_apply_eq_of_eq M _ _ hpoint
    exact restoredPlugOrientation_map _ _ _ _ _ _ _ _ hchain hstd hP hH'O ht
  let c' : OrientedBallChart M.toClosedOrientedManifold :=
    { toBallChart := c
      preserves_orientation := hpositive }
  exact ⟨c', hcs, hcx, hcimage, hrad⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end
end

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RelativeSphereCapping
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
  (i : Fin 2)

local notation "Cᵢ" => E.plugComponentCutCarrier h hlin d hs heq hc hn i
local notation "Sᵢ" => E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "Bᵢ" => E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "Kᵢ" => E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "pᵢ" => E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i

theorem plugCapChart_closedUnit_image :
    (pᵢ).chart '' Metric.closedBall 0 1 = range ((Kᵢ).cap 0) := by
  apply (Set.image_injective.mpr Subtype.val_injective)
  have he : (fun x => ((Kᵢ).cap 0 x).val) =
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapReparameterizedCap i := by
    funext x
    exact E.plugSideCapping_cap h hlin d hs hI heq hc hn hρ hρ1 havρ i x
  exact (E.plugComponentCapChart_closedUnit_image
    h hlin d hs hI heq hc hn hρ hρ1 havρ i).trans
      ((congrArg Set.range he).symm.trans (Set.range_comp' Subtype.val ((Kᵢ).cap 0)))

theorem plugCapChart_openUnit_image :
    (pᵢ).chart '' Metric.ball 0 1 = (Kᵢ).cap 0 '' {x : ClosedCell 3 | ‖x.val‖ < 1} := by
  apply (Set.image_injective.mpr Subtype.val_injective)
  have he : (fun x => ((Kᵢ).cap 0 x).val) =
      (E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapReparameterizedCap i := by
    funext x
    exact E.plugSideCapping_cap h hlin d hs hI heq hc hn hρ hρ1 havρ i x
  exact (E.plugComponentCapChart_openUnit_image
    h hlin d hs hI heq hc hn hρ hρ1 havρ i).trans
      ((congrArg (fun f => f '' {x : ClosedCell 3 | ‖x.val‖ < 1}) he).symm.trans
        (Set.image_image Subtype.val ((Kᵢ).cap 0) {x : ClosedCell 3 | ‖x.val‖ < 1}).symm)

theorem plugCapChart_boundary_cap (z : ClosureSphere.{u}) :
    (pᵢ).chart z.down.val = (Kᵢ).cap 0 (closureSphereToBall z) := by
  apply Subtype.ext
  exact (E.plugComponentCapChart_boundary h hlin d hs hI heq hc hn hρ hρ1 havρ i z).trans
    (((E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ).sphereCapReparameterizedCap_boundary i
      z).symm.trans
      (E.plugSideCapping_cap h hlin d hs hI heq hc hn hρ hρ1 havρ i
        (closureSphereToBall z)).symm)

variable (C1 : CompactCarrier.{u}) (hC1 : C1.kind = .withBoundary)
  [Nonempty C1.Carrier] [Nonempty (E.plugComponentCutCarrier h hlin d hs heq hc hn i).Carrier]
    [Nonempty (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier]
  (E1 : Geometrization.GraphPresentation.BoundaryTori C1 1) (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  (hr0 : ReversesBoundaryOrientation (withBoundarySum C1 (E.plugComponentCutCarrier h hlin d hs
    heq hc hn i) hC1 rfl)
    (boundaryPortLeftCollar C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i) hC1 rfl E1)
    (fun p => boundaryPortRightCollar C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i) hC1 rfl
      (boundaryCappingTori (E.plugComponentCutCarrier h hlin d hs heq hc hn i) (E.plugSideBoundary
        h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl) 0 (f p.1, p.2)))
  (hr1 : ReversesBoundaryOrientation (withBoundarySum C1 (E.plugComponentCapCarrier h hlin d hs hI
    heq hc hn hρ hρ1 havρ i) hC1 rfl)
    (boundaryPortLeftCollar C1 (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i)
      hC1 rfl E1)
    (fun p => boundaryPortRightCollar C1 (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ
      hρ1 havρ i) hC1 rfl
      (boundaryCappingRetained (E.plugComponentCutCarrier h hlin d hs heq hc hn i)
        (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) (E.plugSideBoundary h
        hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs hI heq hc hn hρ
        hρ1 havρ i)) 0 (f p.1, p.2)))

local notation "P0" => boundaryCappingUncappedPairing C1 (E.plugComponentCutCarrier h hlin d hs
  heq hc hn i) hC1 rfl (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl E1 f hr0
local notation "P1" => boundaryCappingCappedPairing C1 (E.plugComponentCutCarrier h hlin d hs heq
  hc hn i) (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl
  (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs
  hI heq hc hn hρ hρ1 havρ i) E1 f hr1
local notation "core" => boundaryCappingCore C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn
  i) (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl rfl
  (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs
  hI heq hc hn hρ hρ1 havρ i) E1 f hr0 hr1
local notation "qcap" => boundaryCappingCap C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i)
  (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl (E.plugSideBoundary h
  hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1
  havρ i) E1 f hr1
local notation "qopen" => boundaryCappingOpenCaps C1 (E.plugComponentCutCarrier h hlin d hs heq hc
  hn i) (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl
  (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs
  hI heq hc hn hρ hρ1 havρ i) E1 f hr1

variable (M : ConnectedClosedOrientedManifold.{u} 3)
  (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
    (PlaneLift.{u} × Circle) M.Carrier ∞)
  (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
  (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ
    i).model⟯ (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier) (ε : Bool)
  (H : (boundaryCappingCappedPairing C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i)
    (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl (E.plugSideBoundary
    h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1
    havρ i) E1 f hr1).QuotientSpace ≃ₜ M.Carrier)
  (hH : ∀ y : (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i).Carrier, H
    ((boundaryCappingCappedPairing C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i)
    (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i) hC1 rfl (E.plugSideBoundary
    h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl (E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1
    havρ i) E1 f hr1).quotientMap (Sum.inr y)) =
    regularFibreRestorationFill M φ ((markedRestorationSolidMap (E.plugComponentCapCarrier h hlin
      d hs hI heq hc hn hρ hρ1 havρ i) g ε).symm y))

include h3 g hr0 hH in
theorem exists_restoredPlugPuncture :
    ∃ c : BallChart 3 (𝓡 3) M.Carrier,
      c.chart.source = Metric.ball 0 (5 / 2) ∧
      (∀ x, c.chart x = regularFibreRestorationFill M φ
        ((markedRestorationSolidMap (E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1
          havρ i) g ε).symm ((E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ
          i).chart x))) ∧
      ∃ e : (boundaryCappingUncappedPairing C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i)
        hC1 rfl (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl E1 f
        hr0).QuotientSpace ≃ₜ c.Punctured,
        (∀ x, (e x).val = H (core x)) ∧
        ∀ z : ClosureSphere.{u},
          e ((boundaryCappingUncappedPairing C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn
            i) hC1 rfl (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i) rfl E1 f
            hr0).quotientMap (Sum.inr ((E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ
            i).sphere 0 ((E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i).attaching 0 z,
            halfZero)))) =
            c.boundaryMap z.down := by
  obtain ⟨c, hcs, hcx, hcimage, _⟩ := E.exists_restoredPlugCapBallChart
    h hlin d hs hI heq hc hn hρ hρ1 havρ i M φ h3 g ε
  have hsingle : qopen = qcap 0 '' {a : ClosedCell 3 | ‖a.val‖ < 1} := by
    change (⋃ k : Fin 1, _) = _
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      have hk0 : k = 0 := Subsingleton.elim k 0
      exact hk0 ▸ hk
    · intro hx
      exact mem_iUnion.mpr ⟨0, hx⟩
  let R : (Sᵢ).Carrier → M.Carrier :=
    regularFibreRestorationFill M φ ∘ (markedRestorationSolidMap (Sᵢ) g ε).symm
  have hi : c.chart '' Metric.ball 0 1 = H '' qopen := by
    calc
      c.chart '' Metric.ball 0 1 = R '' ((pᵢ).chart '' Metric.ball 0 1) := hcimage _
      _ = R '' ((Kᵢ).cap 0 '' {a : ClosedCell 3 | ‖a.val‖ < 1}) :=
        congrArg (fun A => R '' A)
          (E.plugCapChart_openUnit_image h hlin d hs hI heq hc hn hρ hρ1 havρ i)
      _ = H '' (qcap 0 '' {a : ClosedCell 3 | ‖a.val‖ < 1}) :=
        (Set.image_image R ((Kᵢ).cap 0) _).trans
          ((Set.image_congr (fun a _ => (hH ((Kᵢ).cap 0 a)).symm)).trans
            (Set.image_image H (qcap 0) _).symm)
      _ = H '' qopen := congrArg (fun A => H '' A) hsingle.symm
  let e0 := boundaryCappingCorePunctureHomeomorph
    C1 (E.plugComponentCutCarrier h hlin d hs heq hc hn i) (E.plugComponentCapCarrier h hlin d hs
      hI heq hc hn hρ hρ1 havρ i) hC1 rfl rfl (E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1
      havρ i) rfl (E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i) E1 f hr0 hr1
  let e1 : ↥(qopen)ᶜ ≃ₜ c.Punctured := H.subtype (fun x => by
    change x ∉ qopen ↔ H x ∉ c.chart '' Metric.ball 0 1
    rw [hi, H.injective.mem_set_image])
  let e := e0.trans e1
  have he : ∀ x, (e x).val = H (core x) := by
    intro x
    exact congrArg H (boundaryCappingCorePunctureHomeomorph_apply
      C1 (Cᵢ) (Sᵢ) hC1 rfl rfl (Bᵢ) rfl (Kᵢ) E1 f hr0 hr1 x)
  refine ⟨c, hcs, hcx, e, he, ?_⟩
  intro z
  apply Subtype.ext
  exact (he _).trans
    ((congrArg H (boundaryCappingCore_right
      C1 (Cᵢ) (Sᵢ) hC1 rfl rfl (Bᵢ) rfl (Kᵢ) E1 f hr0 hr1 _)).trans
      ((congrArg (fun y => H ((P1).quotientMap (Sum.inr y)))
        ((Kᵢ).boundary_eq 0 z).symm).trans
        ((hH ((Kᵢ).cap 0 (closureSphereToBall z))).trans
          ((congrArg R (E.plugCapChart_boundary_cap
            h hlin d hs hI heq hc hn hρ hρ1 havρ i z)).symm.trans
            (hcx z.down.val).symm))))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
end

section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RelativeSphereCapping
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
  (t : Bool)

variable (M : ConnectedClosedOrientedManifold.{u} 3)
  (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
    (PlaneLift.{u} × Circle) M.Carrier ∞)
  (h3 : {p | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
  (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier)
  (Γ : Geometrization.GraphPresentation.BoundaryTori K 1) (hK : K.kind = .withBoundary)
  (hι : IsSmoothEmbedding K.model (𝓡 3) ∞ ι)
  (hr : range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ)
  (hΓ : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
    ι (Γ.collar 0 p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
  (hb : K.model.boundary K.Carrier = Γ.image)
  (hbij : ∀ x, Bijective (mfderiv K.model (𝓡 3) ι x))
  (hO : ∀ x, ∃ H : TangentSpace K.model x ≃L[ℝ] TangentSpace (𝓡 3) (ι x),
    H.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι x ∧
    Orientation.map (Fin 3) H.toLinearEquiv (K.orientation.orientation x) =
      M.orientation.orientation (ι x))

local notation "Sₜ" => E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ
  (fibrePlugCutSideEquiv.symm t)
local notation "Kₜ" => E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ
  (fibrePlugCutSideEquiv.symm t)
local notation "Eₜ" => RelativeSphereCapping.retained
  (E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ (fibrePlugCutSideEquiv.symm t))

local notation "Cₜ" => E.plugComponentCutCarrier h hlin d hs heq hc hn
  (fibrePlugCutSideEquiv.symm t)
local notation "Bₜ" => E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ
  (fibrePlugCutSideEquiv.symm t)

include h3 hι hr hΓ hb hbij hO in
omit hbij in
theorem exists_canonicalRestoredPlugPuncture :
    let S := E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ
      (fibrePlugCutSideEquiv.symm t)
    let C := E.plugComponentCutCarrier h hlin d hs heq hc hn (fibrePlugCutSideEquiv.symm t)
    let B := E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ
      (fibrePlugCutSideEquiv.symm t)
    let Ki := E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ
      (fibrePlugCutSideEquiv.symm t)
    let : Nonempty K.Carrier := ⟨Γ.collar 0 (DehnFilling.torusBase, halfZero)⟩
    let : Nonempty S.Carrier := E.plugCoreCapNonempty
      h hlin d hs hI heq hc hn hρ hρ1 havρ (fibrePlugCutSideEquiv.symm t)
    let : Nonempty C.Carrier := E.plugCoreCutNonempty
      h hlin d hs heq hc hn (fibrePlugCutSideEquiv.symm t)
    ∃ (εs : Bool) (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier) (ε : Bool),
    let ψ := E.boundedPlugMeridionalMarking h hlin εs
    let f := markedRestorationMatching ψ ε
    ∃ hr1 : ReversesBoundaryOrientation (withBoundarySum K S hK rfl)
      (boundaryPortLeftCollar K S hK rfl Γ)
      (fun p => boundaryPortRightCollar K S hK rfl Ki.retained 0 (f p.1, p.2)),
    ∃ hr0 : ReversesBoundaryOrientation (withBoundarySum K C hK rfl)
      (boundaryPortLeftCollar K C hK rfl Γ)
      (fun p => boundaryPortRightCollar K C hK rfl B.tori 0 (f p.1, p.2)),
    let P0 := boundaryCappingUncappedPairing K C hK rfl B rfl Γ f hr0
    let P1 := boundaryCappingCappedPairing K C S hK rfl B rfl Ki Γ f hr1
    ∃ (H : P1.QuotientSpace ≃ₜ M.Carrier)
      (c : OrientedBallChart M.toClosedOrientedManifold) (e : P0.QuotientSpace ≃ₜ c.Punctured),
      c.chart.source = Metric.ball 0 (5 / 2) ∧
      (∀ x, c.chart x = regularFibreRestorationFill M φ
        ((markedRestorationSolidMap S g ε).symm
          ((E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ
            (fibrePlugCutSideEquiv.symm t)).chart x))) ∧
      (∀ x : K.Carrier, H (P1.quotientMap (Sum.inl x)) = ι x) ∧
      (∀ y : S.Carrier, H (P1.quotientMap (Sum.inr y)) = regularFibreRestorationFill M φ
        ((markedRestorationSolidMap S g ε).symm y)) ∧
      (∀ x, (e x).val = H (boundaryCappingCore K C S hK rfl rfl B rfl Ki Γ f hr0 hr1 x)) ∧
      (∀ z : ClosureSphere.{u}, e (P0.quotientMap
        (Sum.inr (B.sphere 0 (Ki.attaching 0 z, halfZero)))) = c.boundaryMap z.down) ∧
      (∀ q : Torus, φ (ULift.up ((5 / 4 : ℝ) • (q.1 : ℂ)), q.2) ∈ c.toBallChart.interior) ∧
      ∀ θ : Circle, f (θ, 1) = (1, θ ^ (E.boundedSplitCharts h hlin).e₁)
 := by
  let : Nonempty K.Carrier := ⟨Γ.collar 0 (DehnFilling.torusBase, halfZero)⟩
  let : Nonempty (Sₜ).Carrier := E.plugCoreCapNonempty
    h hlin d hs hI heq hc hn hρ hρ1 havρ (fibrePlugCutSideEquiv.symm t)
  let : Nonempty (Cₜ).Carrier := E.plugCoreCutNonempty
    h hlin d hs heq hc hn (fibrePlugCutSideEquiv.symm t)
  obtain ⟨εs, g, hg, σ, hσ, hσ1, hgc, hz, ε, hr1, H, hleft, hright, hm⟩ :=
    E.exists_plugMarkedFactorRestoration h hlin d hs hI heq hc hn hρ hρ1 havρ t
      M φ h3 K ι Γ hK hι hr hΓ hb hO
  let ψ := E.boundedPlugMeridionalMarking h hlin εs
  let f := markedRestorationMatching ψ ε
  have hr0 := (plugCoreCollarTransport_reversal_iff (E := E) (h := h) (hlin := hlin)
    (d := d) (hs := hs) (hI := hI) (heq := heq) (hc := hc) (hn := hn) (hρ := hρ)
    (hρ1 := hρ1) (havρ := havρ) (i := fibrePlugCutSideEquiv.symm t) (C1 := K)
    (hC1 := hK) (l := Γ.collar 0) (f := f) (Γ.source_eq 0)).mpr hr1
  have hgu : ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource → p.2.val 0 < σ →
      g (solidCollar 1 (p.1, halfSpaceScale (by norm_num : (0 : ℝ) < 1) p.2)) =
        (Eₜ).collar 0 (ψ p.1, p.2) := by
    intro p hp hpσ
    let q := (p.1, (halfSpaceScale hσ).symm p.2)
    have hqs : q ∈ halfCollarSource := by
      change ((halfSpaceScale hσ).symm p.2).val 0 < 1
      have hcq := halfSpaceScale_coord hσ ((halfSpaceScale hσ).symm p.2)
      rw [(halfSpaceScale hσ).apply_symm_apply] at hcq
      nlinarith
    have hq := hgc q hqs
    change g (solidCollar 1 (p.1, halfSpaceScale hσ ((halfSpaceScale hσ).symm p.2))) =
      (Eₜ).collar 0 (ψ p.1, halfSpaceScale hσ ((halfSpaceScale hσ).symm p.2)) at hq
    rw [(halfSpaceScale hσ).apply_symm_apply] at hq
    have hscale : halfSpaceScale (by norm_num : (0 : ℝ) < 1) p.2 = p.2 := by
      apply Subtype.ext
      ext k
      have hk : k = 0 := Subsingleton.elim k 0
      subst k
      simpa only [one_mul] using halfSpaceScale_coord (by norm_num : (0 : ℝ) < 1) p.2
    simpa only [hscale] using hq
  have hrmodel := markedCollarGermOrientation K (Sₜ) hK rfl Γ (Eₜ) g ψ
    1 (by norm_num) σ hσ hgu ε hr1
  obtain ⟨c, hcs, hcx, hcimage, hrad⟩ := E.exists_restoredPlugOrientedBallChart
    h hlin d hs hI heq hc hn hρ hρ1 havρ (fibrePlugCutSideEquiv.symm t) M φ h3
      K hK ι Γ hι.contMDiff hΓ hO g ψ ε hrmodel
  obtain ⟨c0, hc0s, hc0x, e0, he0, hbound⟩ := E.exists_restoredPlugPuncture
    h hlin d hs hI heq hc hn hρ hρ1 havρ (fibrePlugCutSideEquiv.symm t) K hK Γ f
      hr0 hr1 M φ h3 g ε H hright
  have hchart : (c0.chart : EuclideanSpace ℝ (Fin 3) → M.Carrier) = c.chart := by
    funext x
    exact (hc0x x).trans (hcx x).symm
  have hpunct : (c0.chart '' Metric.ball 0 1)ᶜ = (c.chart '' Metric.ball 0 1)ᶜ := by
    rw [hchart]
  let e := e0.trans (Homeomorph.setCongr hpunct)
  refine ⟨εs, g, ε, hr1, hr0, H, c, e, hcs, hcx, hleft, hright,
    fun x => he0 x, ?_, hrad, hm⟩
  intro z
  apply Subtype.ext
  change (e0 _).val = c.chart z.down.val
  have hh := congrArg Subtype.val (hbound z)
  change (e0 _).val = c0.chart z.down.val at hh
  exact hh.trans (congrFun hchart z.down.val)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

end
end
