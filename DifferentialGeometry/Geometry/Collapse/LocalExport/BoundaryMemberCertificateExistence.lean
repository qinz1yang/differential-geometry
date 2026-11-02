import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificate
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCertificate
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryDecompositionWithRimInterior

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_boundaryTori_rimProduct_decompositionCertificate {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hT : 1000 * EW.early.Δ ≤ EW.early.T)
    (hσL : (edgeReplacementScale EW.early.Δ)⁻¹ ≤ R.Lmax)
    (hbη : EW.early.b ≤ edgeReplacementCutoff EW.early.Δ)
    (h3b : 3 * EW.early.b ≤ edgeReplacementScale EW.early.Δ)
    (hbH : EW.early.b * (2 * (20 * EW.early.Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * EW.early.Δ * EW.early.Λ < 1 / 100000)
    (hμΔ : EW.early.μ * EW.early.Δ < 1 / 10000)
    {DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg}
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (hrim : ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder) :
    letI := Sq.conn m
    ∃ Et : BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hbA, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  obtain ⟨h3βc, -, hγ0, -, hC⟩ := ea.f1_premises
  obtain ⟨hεr, he⟩ := ea.f3_premises
  have hΔ : 2 ≤ EW.early.Δ := by
    have h1 : (100 : ℝ) / (1 / 100) < 100 / EW.early.β₂ :=
      div_lt_div_of_pos_left (by norm_num) EW.early.β₂_pos EW.early.β₂_lt
    have h2 := EW.early.Δ_gt
    norm_num at h1
    linarith
  have hb' : EW.early.b' < 1 / 1000000 := by
    refine lt_of_lt_of_le EW.early.b'_lt ?_
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact labelledCertificate_of_cuspComponents Sup
    (C.boundary_graph_presentation_of_decomposition hβ2 hγ hd (by omega) mr.index hμ hτ hσc hbA hC hε0 hε
      hγc hγc1 hβc1 hεr he R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      rr.rd_mul (memberPremise hm) EW.θ_lt hΔ EW.early.Λ_pos.le hT EW.early.σs_pos.le
      EW.early.σs_le (by linarith [EW.early.b_lt_s, EW.early.s_lt])
      (by linarith [EW.early.s_lt_b']) hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim)

end DifferentialGeometry.Geometry.Collapse
