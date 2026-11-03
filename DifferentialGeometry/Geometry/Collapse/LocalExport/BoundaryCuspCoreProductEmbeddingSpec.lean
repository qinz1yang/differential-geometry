module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreProductEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem range_eq_and_iccEnd_range_eq {X : Type*} {Cr Bd Fr : Set X} {T : Type*}
    (D : T × Icc (0 : ℝ) 1 ≃ Cr) (hB : Bd ⊆ Cr) (hF : Fr ⊆ Cr)
    (h0 : ∀ p, (D p : X) ∈ Bd ↔ (p.2 : ℝ) = 0) (h1 : ∀ p, (D p : X) ∈ Fr ↔ (p.2 : ℝ) = 1) :
    range (fun p => (D p : X)) = Cr ∧
      (range fun t => (D (t, iccEnd false) : X)) = Bd ∧
      (range fun t => (D (t, iccEnd true) : X)) = Fr := by
  have hr : range (fun p => (D p : X)) = Cr := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (D p).2
    · intro hx
      exact ⟨D.symm ⟨x, hx⟩, by simp⟩
  refine ⟨hr, range_iccEnd_eq hr hB false (fun p => ?_),
    range_iccEnd_eq hr hF true (fun p => ?_)⟩
  · rw [h0 p]
    rfl
  · rw [h1 p]
    rfl

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspCoreSpec_and_productEmbedding_on_chain {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
      S.toBoundarySupplyCore.zeroBall ∧
    ∀ i : Fin S.boundaryCollar.cusp.count, ∃ Φ : Topology.Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧
        range Φ = C.toChain.cuspCore i ∧
        (range fun t => Φ (t, iccEnd false)) = S.boundaryCollar.cusp.component i ∧
        (range fun t => Φ (t, iccEnd true)) = C.toChain.cuspFront i := by
  refine ⟨C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ, fun i => ?_⟩
  obtain ⟨Φ, -, hrange, hB0, hF0⟩ :=
    C.product_embedding_on_chain hrd hrd4 hrdc hprem hθ i
  have hB : S.boundaryCollar.cusp.component i ⊆ C.toChain.cuspCore i := by
    rw [← hB0, ← hrange]
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, iccEnd false), rfl⟩
  have hF : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    rw [← hF0, ← hrange]
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, iccEnd true), rfl⟩
  obtain ⟨cs, -, -, -, D, h0, h1, hemb⟩ :=
    C.labelled_product_embedding_on_chain hrd hrd4 hrdc hprem hθ i
  exact ⟨fun p => (D p : W.Carrier), hemb, range_eq_and_iccEnd_range_eq D.toEquiv hB hF h0 h1⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
