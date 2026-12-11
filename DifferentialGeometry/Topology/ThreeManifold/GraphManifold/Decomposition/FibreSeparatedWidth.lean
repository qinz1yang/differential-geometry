module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreCollarAvoidance
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawFibre
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutDrillRaw

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation

variable {W : CompactCarrier.{u}} (G : RawGraphPresentation W)
variable (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
  (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
variable (h3 : {p | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
variable (hI : φ.target ⊆ G.cutCarrier.interior)

include h3 in
private theorem fibreSeparatedTube_compact :
    IsCompact (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2}) := by
  have hc : IsCompact {z : PlaneLift.{u} | ‖z.down‖ ≤ 2} := by
    have he : {z : PlaneLift.{u} | ‖z.down‖ ≤ 2} =
        (Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.closedBall 0 2 := by
      ext z
      rcases z with ⟨z⟩
      simp [Metric.mem_closedBall, dist_zero_right, Homeomorph.ulift]
    rw [he]
    exact (isCompact_closedBall (0 : ℂ) 2).image Homeomorph.ulift.symm.continuous
  have hp : IsCompact {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} := by
    have he : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} =
        {z : PlaneLift.{u} | ‖z.down‖ ≤ 2} ×ˢ univ := by ext p; simp
    rw [he]
    exact hc.prod isCompact_univ
  exact hp.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono
    (fun p hp => h3 (by change ‖p.1.down‖ ≤ 2 at hp; change ‖p.1.down‖ ≤ 3; linarith)))

include h3 hI in
theorem exists_fibreSeparatedWidth :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      (∀ j, (shrinkHalfCollar hδ (G.pairing.leftCollar j)).target ⊆
        (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) ∧
      (∀ j, (shrinkHalfCollar hδ (G.pairing.rightCollar j)).target ⊆
        (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) := by
  let c : Fin G.pairing.count × Bool →
      PartialDiffeomorph halfCollarModel G.cutCarrier.model
        (Torus × EuclideanHalfSpace 1) G.cutCarrier.Carrier ∞ :=
    fun a => if a.2 then G.pairing.leftCollar a.1 else G.pairing.rightCollar a.1
  have hc (a : Fin G.pairing.count × Bool) : (c a).source = halfCollarSource := by
    rcases a with ⟨j, b⟩
    cases b
    · exact G.pairing.right_source j
    · exact G.pairing.left_source j
  have hb (a : Fin G.pairing.count × Bool) (t : Torus) :
      G.cutCarrier.model.IsBoundaryPoint (c a (t, halfZero)) := by
    change c a (t, halfZero) ∈ G.cutCarrier.model.boundary G.cutCarrier.Carrier
    rw [G.cut_boundary_exhausted]
    refine Or.inl (mem_iUnion.mpr ⟨a.1, ?_⟩)
    rcases a with ⟨j, b⟩
    cases b
    · change G.pairing.rightCollar j (t, halfZero) ∈ G.pairing.gluing.block j
      rw [G.pairing.right_zero]
      exact Or.inr (G.pairing.rightParam j t).property
    · change G.pairing.leftCollar j (t, halfZero) ∈ G.pairing.gluing.block j
      rw [G.pairing.left_zero]
      exact Or.inl (G.pairing.leftParam j t).property
  have hKI : φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} ⊆ G.cutCarrier.interior := by
    rintro x ⟨p, hp, rfl⟩
    exact hI (φ.map_source (h3 (by
      change ‖p.1.down‖ ≤ 2 at hp
      change ‖p.1.down‖ ≤ 3
      linarith)))
  obtain ⟨δ, hδ, hδ1, ha⟩ := GraphManifold.exists_shrinkHalfCollars_avoiding_compact c hc hb
    (G.fibreSeparatedTube_compact φ h3) hKI
  have htarget (a : Fin G.pairing.count × Bool) :
      (shrinkHalfCollar hδ (c a)).target ⊆
        (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ := by
    intro x hx
    have hp : (shrinkHalfCollar hδ (c a)).symm x ∈ halfCollarSource := by
      have hs : (shrinkHalfCollar hδ (c a)).source = halfCollarSource :=
        shrinkHalfCollar_source hδ hδ1 (hc a)
      exact hs ▸ (shrinkHalfCollar hδ (c a)).map_target hx
    have h := ha a ((shrinkHalfCollar hδ (c a)).symm x) hp
    have hn : x ∉ φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} :=
      (shrinkHalfCollar hδ (c a)).toPartialEquiv.right_inv hx ▸ h
    exact hn
  exact ⟨δ, hδ, hδ1, fun j => htarget (j, true), fun j => htarget (j, false)⟩

end DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation

theorem exists_rawFibreExcision
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (Geometrization.carrier M)) (i : Fin G.components.count) :
    ∃ (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
        (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
      (h3 : {p | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
      (hI : φ.target ⊆ G.cutCarrier.interior)
      (L : CompactCarrier.{u}) (η : L.Carrier → M.Carrier) (R : RawGraphPresentation L),
      φ.target ⊆ G.components.piece i ∧
      L.kind = .withBoundary ∧
      IsSmoothEmbedding L.model (Geometrization.carrier M).model ∞ η ∧
      range η = ((G.transportRegularFibreTube φ h3 hI) ''
        {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
      (∀ x, Bijective (mfderiv L.model (Geometrization.carrier M).model η x)) ∧
      (∀ x, ∃ D : TangentSpace L.model x ≃L[ℝ]
          TangentSpace (Geometrization.carrier M).model (η x),
        D.toContinuousLinearMap = mfderiv L.model (Geometrization.carrier M).model η x ∧
        Orientation.map (Fin 3) D.toLinearEquiv (L.orientation.orientation x) =
          M.orientation.orientation (η x)) ∧
      ∃ (hc : R.components.count = G.components.count)
        (hp : R.pairing.count = G.pairing.count) (he : R.externalCount = 1) (δ : ℝ),
        0 < δ ∧ δ ≤ 1 ∧
        (∀ j, R.pairing.matching (Fin.cast hp.symm j) = G.pairing.matching j) ∧
        (∀ j, R.leftPiece (Fin.cast hp.symm j) = Fin.cast hc.symm (G.leftPiece j)) ∧
        (∀ j, R.rightPiece (Fin.cast hp.symm j) = Fin.cast hc.symm (G.rightPiece j)) ∧
        (∀ j p, p ∈ signedCollarSource →
          η (R.seam (Fin.cast hp.symm j) p) = G.seam j (p.1, δ * p.2)) ∧
        (∀ p, p ∈ halfCollarSource →
          η (R.external.collar (Fin.cast he.symm (0 : Fin 1)) p) =
            G.transportRegularFibreTube φ h3 hI
              (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
 := by
  obtain ⟨β, φ, hβ, hsource, htarget, htube⟩ :=
    (G.fibration i).exists_openSaturatedRegularFibreTube
  have h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source := by
    intro p hp
    rw [hsource]
    exact ⟨hβ hp, mem_univ p.2⟩
  have hI : φ.target ⊆ G.cutCarrier.interior := fun x hx => (htarget hx).2
  have hUi : φ.target ⊆ G.components.piece i := fun x hx => (htarget hx).1
  obtain ⟨K, ι, ΓK, O, hK⟩ :=
    DifferentialGeometry.Topology.exists_compact_manifold_with_boundary_compl_image_tube_of_boundary G.cutCarrier φ h3
  obtain ⟨hι, hrange, hbij, hpositive, hΓKs, hΓKb, hΓK, hbK, hKrest⟩ := hK.2
  obtain ⟨_, hOs, hO, hOt⟩ := hKrest
  have ho := GraphManifold.orientation_map_differentialEquivOfBijective_eq ι hbij hpositive
  obtain ⟨D, ⟨H⟩, hc, hm⟩ := G.exists_rawFibreComponents i β hβ φ hsource htarget
    htube.2.2.2.2 K ι hι hrange O hOs hO
  obtain ⟨δ, hδ, hδ1, haL, haR⟩ := G.exists_fibreSeparatedWidth φ h3 hI
  have hunit : φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} ⊆
      φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} := by
    apply image_mono
    intro p hp
    change ‖p.1.down‖ ≤ 1 at hp
    change ‖p.1.down‖ ≤ 2
    exact le_trans hp (by norm_num)
  have hleft (j : Fin G.pairing.count) :
      (shrinkHalfCollar hδ (G.pairing.leftCollar j)).target ⊆ O.source := by
    rw [hOs]
    intro x hx
    exact fun h => haL j hx (hunit h)
  have hright (j : Fin G.pairing.count) :
      (shrinkHalfCollar hδ (G.pairing.rightCollar j)).target ⊆ O.source := by
    rw [hOs]
    intro x hx
    exact fun h => haR j hx (hunit h)
  obtain ⟨L, η, ΓL, O_L, hLkind, hη, hLrange, hηbij, hηpositive, hΓLs, hΓLb, hΓL,
    hbL, hLrest⟩ := G.exists_rawFibreAmbient φ h3 hI
  obtain ⟨_, hO_Ls, hO_L, _, hcomparison⟩ := hLrest
  obtain ⟨ρ, hρ⟩ := hcomparison K ι hι.isEmbedding hrange
  have hηo := GraphManifold.orientation_map_differentialEquivOfBijective_eq η hηbij hηpositive
  let R : RawGraphPresentation L := G.fibreExcisionRawPresentation i φ h3 hI hUi K ι hι hrange hbij ho
    ΓK hΓKs hΓKb hΓK hbK O hOs hOt hO D H hc hm hδ hδ1 hleft hright haL haR
    L η hη hηbij hηo ΓL hΓLs hΓLb hΓL hbL O_L hO_Ls hO_L ρ hρ
  have hcR : R.components.count = G.components.count := hc
  have hpR : R.pairing.count = G.pairing.count := rfl
  have heR : R.externalCount = 1 := rfl
  have hmatching (j : Fin G.pairing.count) :
      R.pairing.matching (Fin.cast hpR.symm j) = G.pairing.matching j := rfl
  have hleftPiece (j : Fin G.pairing.count) :
      R.leftPiece (Fin.cast hpR.symm j) = Fin.cast hcR.symm (G.leftPiece j) := rfl
  have hrightPiece (j : Fin G.pairing.count) :
      R.rightPiece (Fin.cast hpR.symm j) = Fin.cast hcR.symm (G.rightPiece j) := rfl
  have hseam (j : Fin G.pairing.count) (p : Torus × ℝ) (hp : p ∈ signedCollarSource) :
      η (R.seam (Fin.cast hpR.symm j) p) = G.seam j (p.1, δ * p.2) := by
    change η (G.fibreRetainedSeam L O_L hδ j p) = G.seam j (p.1, δ * p.2)
    exact (G.fibreRetainedSeam_ambient φ h3 hI hδ hδ1 K O hOs hleft hright L O_L
      hO_Ls η hO_L j p hp).trans (shrinkSignedCollar_apply hδ (G.seam j) p)
  have hexternal (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
      η (R.external.collar (Fin.cast heR.symm (0 : Fin 1)) p) =
        G.transportRegularFibreTube φ h3 hI
          (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2) := by
    change η (ΓL p) = _
    exact hΓL p hp
  exact ⟨φ, h3, hI, L, η, R, hUi, hLkind, hη, hLrange, hηbij, hηpositive,
    hcR, hpR, heR, δ, hδ, hδ1, hmatching, hleftPiece, hrightPiece, hseam, hexternal⟩

end DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation
