module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGeometricExportsWithCircleCornersConstruction
public import DifferentialGeometry.Geometry.Collapse.BoundaryProductLabels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : Collapse.NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem member_separated_to_labelled_certificate {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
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
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    {DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg}
    (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec)
    (Q : ∀ k : Sup.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : (Sq.W m).pieceInterior ⊤ | Sup.zeroRadial k q ≤ 2 / 5})
    (hlift : ∀ zc : Collapse.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : Collapse.BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    letI := Sq.conn m
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i :=
  Collapse.labelledCertificate_of_cuspComponents Sup.collar Sup.cuspEq
    (C.boundary_graphPresentation_of_decomposition dec geom Q R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul
      (memberPremise hm) EW.θ_lt hlift)

theorem member_output_to_labelled_certificate {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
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
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (Q : ∀ k : Sup.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : (Sq.W m).pieceInterior ⊤ | Sup.zeroRadial k q ≤ 2 / 5})
    (hlift : ∀ (DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg)
      (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
      (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain) (zc : Collapse.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec),
      ∃ X : Collapse.BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc)
    (O : Sup.LabelledWholeProduct ∨
      ∃ (DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg)
        (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
        (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain),
        Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec) :
    letI := Sq.conn m
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  rcases O with h | ⟨DP, C, dec, geom⟩
  · exact Collapse.labelledCertificate_of_product Sup h
  · exact member_separated_to_labelled_certificate EW Sq R hm Sup rr C dec geom Q
      (hlift DP C dec)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
