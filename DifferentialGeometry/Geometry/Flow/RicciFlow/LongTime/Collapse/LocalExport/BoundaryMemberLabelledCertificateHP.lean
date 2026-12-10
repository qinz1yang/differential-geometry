module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryStrongCertificateHeadHP

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem member_separated_to_labelled_certificate_of_exit_lift {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : Collapse.BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : Collapse.BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hT : 1000 * EW.early.Δ ≤ EW.early.T)
    (hσL : (Collapse.edgeReplacementScale EW.early.Δ)⁻¹ ≤ R.Lmax)
    (hbη : EW.early.b ≤ Collapse.edgeReplacementCutoff EW.early.Δ)
    (h3b : 3 * EW.early.b ≤ Collapse.edgeReplacementScale EW.early.Δ)
    (hbH : EW.early.b * (2 * (20 * EW.early.Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * EW.early.Δ * EW.early.Λ < 1 / 100000)
    (hμΔ : EW.early.μ * EW.early.Δ < 1 / 10000)
    {DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg}
    (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hlift : ∀ (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain)
      (zc : Collapse.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec),
      ∃ X : Collapse.BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    letI := Sq.conn m
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hbA, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  obtain ⟨h3βc, -, hγ0, -, hC⟩ := ea.f1_premises
  obtain ⟨hεr, he⟩ := ea.f3_premises
  have hK5 : 5 ≤ K := by omega
  have hΔ : 2 ≤ EW.early.Δ := by
    have h1 : (100 : ℝ) / (1 / 100) < 100 / EW.early.β₂ :=
      div_lt_div_of_pos_left (by norm_num) EW.early.β₂_pos EW.early.β₂_lt
    exact le_trans (by norm_num : (2 : ℝ) ≤ (100 : ℝ) / (1 / 100))
      (le_of_lt (h1.trans EW.early.Δ_gt))
  have hb' : EW.early.b' < 1 / 1000000 := by
    refine lt_of_lt_of_le EW.early.b'_lt ?_
    refine one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000) ?_
    exact le_trans (by norm_num : (1000000 : ℝ) ≤ 1000000 * 2)
      (mul_le_mul_of_nonneg_left hΔ (by norm_num : (0 : ℝ) ≤ 1000000))
  have hb : EW.early.b < 1 / 1000000 := by
    have h1 : EW.early.s / 100000 < ((1 : ℝ) / 100) / 100000 :=
      div_lt_div_of_pos_right EW.early.s_lt (by norm_num)
    exact (EW.early.b_lt_s.trans h1).trans
      (by norm_num : ((1 : ℝ) / 100) / 100000 < 1 / 1000000)
  have hs : EW.early.s < 1 / 1000000 := by
    have h1 : EW.early.b' / 100000 < ((1 : ℝ) / 1000000) / 100000 :=
      div_lt_div_of_pos_right hb' (by norm_num)
    exact (EW.early.s_lt_b'.trans h1).trans
      (by norm_num : ((1 : ℝ) / 1000000) / 100000 < 1 / 1000000)
  refine Collapse.labelledCertificate_of_cuspComponents Sup.collar Sup.cuspEq ?_
  exact C.boundary_graphPresentation hβ2 hγ hd hK5 mr.index hμ hτ hσc hbA hC hε0 hε
    hγc hγc1 hβc1 hεr he R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    rr.rd_mul (memberPremise hm) EW.θ_lt hΔ EW.early.Λ_pos.le hT EW.early.σs_pos.le
    EW.early.σs_le hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim hlift

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
