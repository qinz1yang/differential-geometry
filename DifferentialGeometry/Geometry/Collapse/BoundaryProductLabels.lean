import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphPresentationProduct
import DifferentialGeometry.Geometry.Collapse.BoundaryProductPresentation

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem count_eq_two_of_product (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (h : S.LabelledWholeProduct) : S.boundaryCollar.cusp.count = 2 := by
  obtain ⟨-, -, -, D, -, -⟩ := h
  exact _root_.DifferentialGeometry.Geometry.Collapse.NearlyCuspidalBoundary.count_eq_two_of_torusProduct S.boundaryCollar.cusp
    (annulusCircleCarrierDiffeomorphTorusInterval.{0}.trans D)

theorem labels_exhaust_of_product (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (h : S.LabelledWholeProduct) :
    ∃ i j : Fin S.boundaryCollar.cusp.count, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
        (∀ p, D p ∈ S.boundaryCollar.cusp.component i ↔ p.2.1 = 0) ∧
          ∀ p, D p ∈ S.boundaryCollar.cusp.component j ↔ p.2.1 = 1 := by
  have hc := count_eq_two_of_product S h
  obtain ⟨i, j, hij, D, hi, hj⟩ := h
  refine ⟨i, j, hij, fun k => ?_, D, hi, hj⟩
  have hk : (k : ℕ) < 2 := hc ▸ k.2
  have hi2 : (i : ℕ) < 2 := hc ▸ i.2
  have hj2 : (j : ℕ) < 2 := hc ▸ j.2
  have hne : (i : ℕ) ≠ j := fun he => hij (Fin.ext he)
  by_contra hcon
  have hcon' := not_or.mp hcon
  have h1 : (k : ℕ) ≠ i := fun he => hcon'.1 (Fin.ext he)
  have h2 : (k : ℕ) ≠ j := fun he => hcon'.2 (Fin.ext he)
  omega

theorem labelledCertificate_of_product (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (h : S.LabelledWholeProduct) :
    ∃ Et : BoundaryTori W B.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = B.component i := by
  rw [← S.cusp_eq]
  exact DifferentialGeometry.Geometry.Collapse.boundary_graphPresentation_of_product S h

attribute [local instance] BoundaryStandingSequence.conn

theorem labelledCertificate_of_product_member {δs : ℝ}
    (Sq : BoundaryStandingSequence K A δs) (m : ℕ)
    (oM' : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3)
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz θ (Sq.W m) (Sq.g m) (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM')
    (h : S.LabelledWholeProduct) :
    letI := Sq.conn m
    ∃ Et : BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i :=
  labelledCertificate_of_product S h

end DifferentialGeometry.Geometry.Collapse
