import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreCollarAvoidance
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreExcisionWithBoundary
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.TubeExcision

set_option autoImplicit false

noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration

variable (C : CompactCarrier.{u})
variable (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model
  (PlaneLift.{u} × Circle) C.Carrier ∞)
variable (hφ : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)

include hφ in
private theorem radiusTwoTube_compact :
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
        {z : PlaneLift.{u} | ‖z.down‖ ≤ 2} ×ˢ univ := by
      ext p
      simp
    rw [he]
    exact hc.prod isCompact_univ
  exact hp.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono
    (fun p hp => hφ (by change ‖p.1.down‖ ≤ 2 at hp; change ‖p.1.down‖ ≤ 3; linarith)))

include hφ in
private theorem radiusTwoTube_interior :
    φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} ⊆ C.interior := by
  rintro x ⟨p, hp, rfl⟩
  have hs : p ∈ φ.source := hφ (by
    change ‖p.1.down‖ ≤ 2 at hp
    change ‖p.1.down‖ ≤ 3
    linarith)
  have hl := φ.isLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model ∞ hs
  exact (hl.isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).mp
    BoundarylessManifold.isInteriorPoint

variable (K : CompactCarrier.{u}) (ι : K.Carrier → C.Carrier)
variable (Γ : PartialDiffeomorph halfCollarModel K.model
  (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
variable (O : PartialDiffeomorph C.model K.model C.Carrier K.Carrier ∞)

private theorem radialCollar_radiusTwo
    (hΓs : Γ.source = halfCollarSource)
    (hΓ : ∀ p, p ∈ halfCollarSource →
      ι (Γ p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) :
    ι '' Γ.target ⊆ φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2} := by
  rintro x ⟨y, hy, rfl⟩
  have hp : Γ.symm y ∈ halfCollarSource := hΓs ▸ Γ.map_target hy
  have he := hΓ (Γ.symm y) hp
  have he := (congrArg ι (Γ.right_inv hy)).symm.trans he
  refine ⟨(ULift.up ((1 + (Γ.symm y).2.val 0 / 2) •
    ((Γ.symm y).1.1 : ℂ)), (Γ.symm y).1.2), ?_, he.symm⟩
  change ‖(1 + (Γ.symm y).2.val 0 / 2) • ((Γ.symm y).1.1 : ℂ)‖ ≤ 2
  have hn := (Γ.symm y).2.property
  change (Γ.symm y).2.val 0 < 1 at hp
  rw [norm_smul, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
  linarith

include hφ in
theorem exists_boundaryTori_of_fibreExcision {n : ℕ}
    (hι : Injective ι) (hΓs : Γ.source = halfCollarSource)
    (hΓb : ∀ t, K.model.IsBoundaryPoint (Γ (t, halfZero)))
    (hΓ : ∀ p, p ∈ halfCollarSource →
      ι (Γ p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2))
    (hb : ι '' K.model.boundary K.Carrier = C.model.boundary C.Carrier ∪
      range (fun t : Torus => φ (ULift.up (t.1 : ℂ), t.2)))
    (hOs : O.source = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1})ᶜ)
    (hO : ∀ x, x ∈ O.source → ι (O x) = x)
    (E : BoundaryTori C n) (hE : C.model.boundary C.Carrier = E.image) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (E' : BoundaryTori K (n + 1)),
      K.model.boundary K.Carrier = E'.image ∧
      (∀ i : Fin n, E'.collar i.castSucc = ((E.shrink hδ hδ1).collar i).trans O) ∧
      E'.collar (Fin.last n) = Γ ∧
      (∀ i : Fin n, ∀ p, p ∈ halfCollarSource →
        ι (E'.collar i.castSucc p) = (E.shrink hδ hδ1).collar i p) ∧
      (∀ p, p ∈ halfCollarSource →
        ι (E'.collar (Fin.last n) p) =
          φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) := by
  exact exists_boundaryTori_of_collar_image C φ hφ K ι Γ O hι hΓs hΓb hΓ hb hOs hO E hE

include hφ in
theorem exists_fibreExcisionBoundaryTori {n : ℕ}
    (E : BoundaryTori C n) (hE : C.model.boundary C.Carrier = E.image) :
    ∃ (K : CompactCarrier.{u}) (ι : K.Carrier → C.Carrier)
      (Γ : PartialDiffeomorph halfCollarModel K.model
        (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
      (O : PartialDiffeomorph C.model K.model C.Carrier K.Carrier ∞)
      (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (E' : BoundaryTori K (n + 1)),
      K.kind = .withBoundary ∧
      IsSmoothEmbedding K.model C.model ∞ ι ∧
      range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
      (∀ x, Bijective (mfderiv K.model C.model ι x)) ∧
      (∀ x, ∃ D : TangentSpace K.model x ≃L[ℝ] TangentSpace C.model (ι x),
        D.toContinuousLinearMap = mfderiv K.model C.model ι x ∧
        Orientation.map (Fin 3) D.toLinearEquiv (K.orientation.orientation x) =
          C.orientation.orientation (ι x)) ∧
      Γ.source = halfCollarSource ∧
      (∀ t, K.model.IsBoundaryPoint (Γ (t, halfZero))) ∧
      (∀ p, p ∈ halfCollarSource →
        ι (Γ p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) ∧
      ι '' K.model.boundary K.Carrier = C.model.boundary C.Carrier ∪
        range (fun t : Torus => φ (ULift.up (t.1 : ℂ), t.2)) ∧
      Disjoint (C.model.boundary C.Carrier)
        (range (fun t : Torus => φ (ULift.up (t.1 : ℂ), t.2))) ∧
      O.source = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1})ᶜ ∧
      (∀ x, x ∈ O.source → ι (O x) = x) ∧
      O.target = ι ⁻¹' (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1})ᶜ ∧
      K.model.boundary K.Carrier = E'.image ∧
      (∀ i : Fin n, E'.collar i.castSucc = ((E.shrink hδ hδ1).collar i).trans O) ∧
      E'.collar (Fin.last n) = Γ ∧
      (∀ i : Fin n, ∀ p, p ∈ halfCollarSource →
        ι (E'.collar i.castSucc p) = (E.shrink hδ hδ1).collar i p) ∧
      (∀ p, p ∈ halfCollarSource →
        ι (E'.collar (Fin.last n) p) =
          φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) := by
  exact DifferentialGeometry.Topology.exists_boundary_tori_of_tube_excision C φ hφ E hE

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration
