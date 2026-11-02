import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapUnitInterval
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusMonodromy
import DifferentialGeometry.Geometry.Collapse.BoundaryProductPresentationApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

def annulusCircleDiffeomorphOfTorusUnit
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞) :
    annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier :=
  torusMonodromyPolarDiffeomorph.{u}.trans D

theorem NearlyCuspidalBoundary.product_or_disjoint [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    (B.count = 2 ∧ ∃ G : RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 2 ∧
      ∃ e' : Fin B.count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e' i)) = B.component i) ∨
    ∀ i j : Fin B.count, i ≠ j →
      Disjoint ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      ∃ Fi Fj : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi ∧
        ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj ∧ (∀ x ∈ B.component i, Fi x ≤ 90) ∧
        (∀ x ∈ B.component j, Fj x ≤ 90) ∧ Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
        ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  rcases B.product_unit_or_separated_collars hK hδ0 hδ with ⟨-, -, -, D, -, -⟩ | hdisj
  · left
    exact ⟨B.count_eq_two_of_torusProduct (annulusCircleDiffeomorphOfTorusUnit D),
      exists_boundary_presentation_of_product B (annulusCircleDiffeomorphOfTorusUnit D)⟩
  · exact Or.inr hdisj

theorem NearlyCuspidalBoundary.exists_boundary_graph_conclusion_of_overlap
    [ConnectedSpace W.Carrier] (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 1000) {i j : Fin B.count} (hij : i ≠ j)
    (hover : ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92} ∩
      (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}).Nonempty) :
    ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ k, Set.range (G.external.torusMap (e k)) = B.component k := by
  obtain ⟨-, -, -, -, -, -, D, -, -, -⟩ := B.product_unit hK hδ0 hδ hij hover
  exact exists_boundary_graph_conclusion_of_product B (annulusCircleDiffeomorphOfTorusUnit D)

end DifferentialGeometry.Geometry.Collapse
