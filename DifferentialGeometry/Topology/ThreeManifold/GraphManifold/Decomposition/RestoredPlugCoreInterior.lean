module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryCappingCommutation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MarkedRestorationOrientation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugCoreCollarTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RestoredPlugPunctures

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open DifferentialGeometry.Topology.ThreeManifold.CompactCarrier DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RelativeSphereCapping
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

include hC2 hr0 in
theorem boundaryCappingLeft_avoidsClosedCaps (x : C1.Carrier) :
    (P1).quotientMap (Sum.inl x) ∉ ⋃ i, range (cap i) := by
  intro hm
  obtain ⟨i, a, ha⟩ := mem_iUnion.mp hm
  have hi : core ((P0).quotientMap (Sum.inl x)) ∈ range core ∩ range (cap i) :=
    ⟨⟨_, rfl⟩, ⟨a, ha⟩⟩
  rw [boundaryCapping_core_cap_intersection] at hi
  obtain ⟨z, hz⟩ := hi
  have he := (boundaryCappingCore_isEmbedding C1 C2 S hC1 hC2 hS B ht K E1 f
    hr0 hr1).injective hz
  have hr := Quotient.exact he
  change (P0).gluing.rel (Sum.inr (B.sphere i (z, halfZero))) (Sum.inl x) at hr
  rcases (Geometrization.GraphPresentation.TorusPairing.gluing_rel_iff (P0)
    (Sum.inr (B.sphere i (z, halfZero))) (Sum.inl x)).mp hr with he | ⟨j, t, h | h⟩
  · exact Sum.inr_ne_inl he
  · exact Sum.inr_ne_inl h.1
  · have he : B.sphere i (z, halfZero) =
        (boundaryCappingTori C2 B ht).torusMap 0 (f t) := Sum.inr_injective h.2
    unfold boundaryCappingTori at he
    rw [Geometrization.GraphPresentation.BoundaryTori.torusMap_cast] at he
    have htor : B.tori.torusMap (Fin.cast ht.symm 0) (f t) ∈
        (B.tori.collar (Fin.cast ht.symm 0)).target :=
      (B.tori.collar (Fin.cast ht.symm 0)).map_source (by
        rw [B.tori.source_eq]
        change (0 : ℝ) < 1
        norm_num)
    have hsphere : B.sphere i (z, halfZero) ∈ (B.sphere i).target :=
      (B.sphere i).map_source (by
        rw [B.sphere_source]
        change (0 : ℝ) < 1
        norm_num)
    exact (B.cross_disjoint (Fin.cast ht.symm 0) i).le_bot ⟨htor, he ▸ hsphere⟩

include hC2 hr0 in
theorem boundaryCappingLeft_memChartInterior
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (H : (P1).QuotientSpace ≃ₜ M.Carrier)
    (c : BallChart 3 (𝓡 3) M.Carrier) (i : Fin B.sphereCount)
    (hcap : c.chart '' Metric.closedBall 0 1 = H '' range (cap i))
    (x : C1.Carrier) : H ((P1).quotientMap (Sum.inl x)) ∈ c.interior := by
  rw [BallChart.mem_interior, hcap]
  rintro ⟨y, hy, he⟩
  have hxy : y = (P1).quotientMap (Sum.inl x) := H.injective he
  have hm : (P1).quotientMap (Sum.inl x) ∈ ⋃ i, range (cap i) :=
    mem_iUnion.mpr ⟨i, hxy ▸ hy⟩
  exact boundaryCappingLeft_avoidsClosedCaps C1 C2 S hC1 hC2 hS B ht K E1 f hr0 hr1 x hm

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
  (i : Fin 2)

theorem restoredPlugCoreInterior
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
      (PlaneLift.{u} × Circle) M.Carrier ∞)
    (K : CompactCarrier.{u}) (hK : K.kind = .withBoundary)
    (ι : K.Carrier → M.Carrier) (Γ : Geometrization.GraphPresentation.BoundaryTori K 1)
    (f : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    let C := E.plugComponentCutCarrier h hlin d hs heq hc hn i
    let S := E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i
    let B := E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
    let Ki := E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i
    let p := E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i
    let : Nonempty K.Carrier := ⟨Γ.collar 0 (torusBase, halfZero)⟩
    let : Nonempty C.Carrier := E.plugCoreCutNonempty h hlin d hs heq hc hn i
    let : Nonempty S.Carrier := E.plugCoreCapNonempty h hlin d hs hI heq hc hn hρ hρ1 havρ i
    ∀ (g : solidSet.{u} ≃ₘ⟮𝓡∂ 3, S.model⟯ S.Carrier) (ε : Bool),
    ∀ hr0 : ReversesBoundaryOrientation (withBoundarySum K C hK rfl)
      (boundaryPortLeftCollar K C hK rfl Γ)
      (fun q => boundaryPortRightCollar K C hK rfl B.tori 0 (f q.1, q.2)),
    ∀ hr1 : ReversesBoundaryOrientation (withBoundarySum K S hK rfl)
      (boundaryPortLeftCollar K S hK rfl Γ)
      (fun q => boundaryPortRightCollar K S hK rfl Ki.retained 0 (f q.1, q.2)),
    let P0 := boundaryCappingUncappedPairing K C hK rfl B rfl Γ f hr0
    let P1 := boundaryCappingCappedPairing K C S hK rfl B rfl Ki Γ f hr1
    ∀ (H : P1.QuotientSpace ≃ₜ M.Carrier)
      (c : OrientedBallChart M.toClosedOrientedManifold)
      (e : P0.QuotientSpace ≃ₜ c.Punctured),
    (∀ k : K.Carrier, H (P1.quotientMap (Sum.inl k)) = ι k) →
    (∀ y : S.Carrier, H (P1.quotientMap (Sum.inr y)) = markedRestorationFill M φ S g ε y) →
    (∀ x, c.chart x = markedRestorationFill M φ S g ε (p.chart x)) →
    (∀ x, (e x).val = H (boundaryCappingCore K C S hK rfl rfl B rfl Ki Γ f hr0 hr1 x)) →
    ∃ hmem : ∀ k : K.Carrier, ι k ∈ c.toBallChart.interior,
      ∀ k : K.Carrier, e (P0.quotientMap (Sum.inl k)) =
        c.toBallChart.interiorToPunctured ⟨ι k, hmem k⟩ := by
  dsimp only
  intro g ε hr0 hr1 H c e hleft hright hcx hcore
  let C := E.plugComponentCutCarrier h hlin d hs heq hc hn i
  let S := E.plugComponentCapCarrier h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let B := E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let Ki := E.plugSideCapping h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let p := E.plugComponentCapBallChart h hlin d hs hI heq hc hn hρ hρ1 havρ i
  let : Nonempty K.Carrier := ⟨Γ.collar 0 (torusBase, halfZero)⟩
  let : Nonempty C.Carrier := E.plugCoreCutNonempty h hlin d hs heq hc hn i
  let : Nonempty S.Carrier := E.plugCoreCapNonempty h hlin d hs hI heq hc hn hρ hρ1 havρ i
  have hcap : c.chart '' Metric.closedBall 0 1 =
      H '' range (boundaryCappingCap K C S hK rfl B rfl Ki Γ f hr1 0) := by
    have hp : p.chart '' Metric.closedBall 0 1 = range (Ki.cap 0) :=
      E.plugCapChart_closedUnit_image h hlin d hs hI heq hc hn hρ hρ1 havρ i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hm : p.chart x ∈ range (Ki.cap 0) := hp ▸ ⟨x, hx, rfl⟩
      obtain ⟨v, hv⟩ := hm
      refine ⟨_, ⟨v, rfl⟩, ?_⟩
      change H ((boundaryCappingCappedPairing K C S hK rfl B rfl Ki Γ f hr1).quotientMap
        (Sum.inr (Ki.cap 0 v))) = c.chart x
      rw [hright, hv]
      exact (hcx x).symm
    · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
      have hm : Ki.cap 0 v ∈ p.chart '' Metric.closedBall 0 1 := hp.symm ▸ ⟨v, rfl⟩
      obtain ⟨x, hx, hpx⟩ := hm
      refine ⟨x, hx, ?_⟩
      change c.chart x =
        H ((boundaryCappingCappedPairing K C S hK rfl B rfl Ki Γ f hr1).quotientMap
          (Sum.inr (Ki.cap 0 v)))
      rw [hright, hcx, hpx]
  have hmem (k : K.Carrier) : ι k ∈ c.toBallChart.interior := by
    have hh := boundaryCappingLeft_memChartInterior K C S hK rfl rfl B rfl Ki Γ f hr0 hr1
      M H c.toBallChart 0 hcap k
    exact (hleft k) ▸ hh
  refine ⟨hmem, ?_⟩
  intro k
  apply Subtype.ext
  change (e ((boundaryCappingUncappedPairing K C hK rfl B rfl Γ f hr0).quotientMap
    (Sum.inl k))).val = ι k
  exact (hcore _).trans ((congrArg H
    (boundaryCappingCore_left K C S hK rfl rfl B rfl Ki Γ f hr0 hr1 k)).trans (hleft k))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
