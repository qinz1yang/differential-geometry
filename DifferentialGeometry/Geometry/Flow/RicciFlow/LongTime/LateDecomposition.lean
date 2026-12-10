module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberRowReadiness
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SequenceBindings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterChainPrerequisites
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.MemberLabelledCertificateSeparatedCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRim
public import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Geometry.Collapse.ClosedModelPresentationLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedGraphOrGeometricStructure
public import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileFull
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Incompressibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem exists_boundary_graph_threshold_of_rim (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (hrims : ∀ (Ξ Γ Sg eg c cw : Fin 3 → ℝ)
      (EW : Collapse.BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2))
      (Sq : Collapse.BoundaryStandingSequence K A
        (Collapse.bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
      (V : ℝ) (R : Collapse.BoundaryRegisterOverChainScale EW.early V) (m : ℕ),
      Collapse.BoundaryMemberOutputWithChainScale Sq m R →
      ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3)
      (Sup : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ
        EW.early.σs EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s'
        EW.early.ε EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr
        EW.early.e EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
        (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM),
      Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
        (100 * (Collapse.boundaryDerivBound + 1) *
          (1 + Collapse.boundaryChainCutoffConst + cw 0 / Sg 0)) →
      Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m →
      Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2) →
      ∀ (DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg)
      (C : Collapse.BoundaryStageChainWithBounds DP 0 Ξ c cw Collapse.boundaryChainCutoffConst Collapse.boundaryDerivBound
        Collapse.cutoffKappa 1),
      ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
        Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
        Kc.verticalFace ⊆ Kc.remainder ∧
          Kc.remainder ∩ frontier Kc.M₂ ⊆
            frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
          Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
            Kc.remainder) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : Collapse.NearlyCuspidalBoundary W g K w₀),
        Collapse.boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, -, EW, -, hea, hmain⟩ :=
    Collapse.exists_boundaryChainE_register_stored_ready K hK A hA 0 (cadj := 1) one_pos
  have hδ := (Collapse.bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar_pos
  refine boundary_graph_threshold_of_sequence_binding_rimProduct.{0} K A hδ ?_
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp
  intro W hW g B hcoll
  let Sq : Collapse.BoundaryStandingSequence K A
      (Collapse.bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar :=
    ⟨_, hδ, le_rfl, W, hW, g, B, fun n => (hcoll n).1, fun n => (hcoll n).2⟩
  obtain ⟨V, R, rr, n₀, hR⟩ := hmain Sq
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hm, mr, hsupp⟩ := hR n hn
  obtain ⟨oM⟩ := Collapse.exists_member_orientation (Sq.W n)
  obtain ⟨Et, ⟨Dc, hDc⟩, hEt⟩ := Collapse.LocalExport.member_output_to_labelled_certificate_of_geometric_decomposition EW Sq R hm
    (hm.supply oM).some hea mr rr
    (fun hsep => by
      obtain ⟨DP, C, -⟩ := hsupp oM _ hsep
      exact ⟨DP, ⟨C⟩⟩)
    (hrims Ξ Γ Sg eg c cw EW Sq V R n hm oM _ hea mr rr)
  exact ⟨Et, ⟨Dc, hDc⟩, hEt⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem rim3_of_member_records {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : Collapse.BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (Collapse.bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : Collapse.BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : Collapse.BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    {Sup : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM}
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    {DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg}
    (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder := by
  obtain ⟨-, hγ, -, hμ, -, hσc, -, -, -, -, -, -⟩ := ea.a4_premises
  obtain ⟨hΔ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLΛ, -⟩ := hm.premises.1
  exact C.rim3 R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    rr.rd_mul (Collapse.memberPremise hm) EW.θ_lt (by linarith) EW.early.Λ_pos.le hμ hσc
    EW.early.σs_pos.le EW.early.σs_le (by linarith) hLΛ

theorem exists_boundary_graph_threshold (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : Collapse.NearlyCuspidalBoundary W g K w₀),
        Collapse.boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i :=
  exists_boundary_graph_threshold_of_rim K hK A hA
    fun _ _ _ _ _ _ EW Sq _ R _ hm _ _ ea _ rr _ C =>
      rim3_of_member_records EW Sq R hm ea rr C

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Set
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

universe u

theorem a01_boundary_univ (K : ℕ) (hK : Collapse.staticDerivativeOrder ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : Collapse.NearlyCuspidalBoundary W g K w₀),
        Collapse.boundaryVolumeCollapsed W g w₀ → Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i :=
  Collapse.a01_boundary_lift K A (exists_boundary_graph_threshold K hK A hA)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

universe u

theorem exists_closed_graph_threshold_disj (K : ℕ) (hK : Collapse.staticDerivativeOrder ≤ K)
    (A : ℝ → ℝ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  exact Collapse.exists_closed_graph_threshold_disj_of_finite_scales_disj
    (Collapse.a02_closed_univ.{u} K hK A)

theorem exists_graph_threshold_disj (K : ℕ) (hK : Collapse.staticDerivativeOrder ≤ K)
    (A : ℝ → ℝ) (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  Collapse.exists_graph_threshold_disj_of_closed_disj (exists_closed_graph_threshold_disj K hK A)
    (a01_boundary_univ.{u} K hK A hA)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

end

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def hasExteriorAreaObstructionAfter {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) : Prop :=
  ∀ i : Fin D.boundary.count, ∀ x : DifferentialGeometry.Topology.Torus,
    ¬ Function.Injective
      (FundamentalGroup.map (D.reconstructionAtlas.torusInPrime D.reconstruction i) x) →
    ∃ (T c : ℝ) (W : (t : ℝ) → Set (postStage F.observation t).Carrier)
      (γ : (t : ℝ) → T ≤ t → freeLoop (postStage F.observation t).Carrier),
      0 ≤ T ∧ 0 < c ∧
      ContinuousOn (exteriorDiskArea F.observation W T γ) (Ici T) ∧
      ∀ t ∈ Ici T,
        hasLocalSmoothUpperBarrier (exteriorDiskArea F.observation W T γ) (Ici T) t
          (3 * exteriorDiskArea F.observation W T γ t / (4 * (t + c)) - Real.pi)

def hasAttainedExteriorAreaObstructionAfter {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) : Prop :=
  ∀ i : Fin D.boundary.count, ∀ x : DifferentialGeometry.Topology.Torus,
    ¬ Function.Injective
      (FundamentalGroup.map (D.reconstructionAtlas.torusInPrime D.reconstruction i) x) →
    ∃ (T c : ℝ) (W : (t : ℝ) → Set (postStage F.observation t).Carrier)
      (γ : (t : ℝ) → T ≤ t → freeLoop (postStage F.observation t).Carrier),
      0 ≤ T ∧ 0 < c ∧
      hasExteriorDiskMinimizersAfter F.observation W T γ ∧
      ContinuousOn (exteriorDiskArea F.observation W T γ) (Ici T) ∧
      ∀ t ∈ Ici T,
        hasLocalSmoothUpperBarrier (exteriorDiskArea F.observation W T γ) (Ici T) t
          (3 * exteriorDiskArea F.observation W T γ t / (4 * (t + c)) - Real.pi)

theorem hasAttainedExteriorAreaObstructionAfter.toObstruction
    {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {M : ConnectedClosedOrientedManifold.{u} 3}
    {D : TorusDecomposition M} (h : hasAttainedExteriorAreaObstructionAfter F D) :
    hasExteriorAreaObstructionAfter F D := by
  intro i x hi
  obtain ⟨T, c, W, γ, hT, hc, _, hcont, hb⟩ := h i x hi
  exact ⟨T, c, W, γ, hT, hc, hcont, hb⟩

theorem hasExteriorAreaObstructionAfter_iff
    {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {M : ConnectedClosedOrientedManifold.{u} 3}
    {D : TorusDecomposition M} :
    hasExteriorAreaObstructionAfter F D ↔ D.reconstructionAtlas.Incompressible D.reconstruction := by
  constructor
  · intro h
    apply ThreeManifold.incompressible_of_shifted_area_barriers
    intro i x hi
    obtain ⟨T, c, W, γ, hT, hc, hcont, hb⟩ := h i x hi
    exact ⟨T, c, exteriorDiskArea F.observation W T γ, hT, hc, hcont,
      fun t _ => exteriorDiskArea_nonneg F.observation W T γ t, hb⟩
  · intro h i x hi
    exact False.elim (hi (h i x))

def hasLateSequenceTests {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) : Prop :=
  ∀ slices : ℕ → RegularSlice F.observation,
    (∀ j : ℕ, (j : ℝ) < (slices j).time) →
    (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
    ∃ A : ℝ → ℝ,
      (∀ w : ℝ, 0 < w → w < DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) ∧
      ∀ w₀ : ℝ, 0 < w₀ → w₀ < DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
        ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
          ∀ C : ConnectedComponents (slices j).stage.Carrier,
            ∃ D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
              Nonempty ((i : Fin D.components.count) →
                HyperbolicOrCollapsed ((slices j).componentMetric C) D K A w₀ i) ∧
              hasAttainedExteriorAreaObstructionAfter F D

def ExteriorAreaObstructionStatement : Prop :=
  ∀ {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ) (_ : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ) (_ : hasAnalyticAdmissibility F δ)
    (_ : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (_ : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier),
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C)

def LateSequenceTestsFromEnhancedStatement : Prop :=
  ∀ {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (_ : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (_ : LongTime.hasEnhancedAdmissibilityFull F δ)
    (_ : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε),
    hasLateSequenceTests F K

def AdmissibleLateSequenceExistenceStatement : Prop :=
  ∀ (P : EventData.OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (_ : lateDerivativeOrder ≤ K),
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K

def SurgeryLateSequenceExistenceStatement : Prop :=
  ∀ (P : EventData.OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (_ : lateDerivativeOrder ≤ K),
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ hasLateSequenceTests F K

def GeometrizationFromMetricStatement : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (_ : (EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric),
    Geometrizes M

theorem components_geometrize_of_late_sequence_tests
    {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : staticDerivativeOrder ≤ K)
    (hregions : hasLateSequenceTests F K) :
    ∃ B : ℝ, ∀ s : RegularSlice F.observation,
      B < s.time → Nonempty s.stage.Carrier →
        ComponentsGeometrize s.stage.toClosedOrientedManifold := by
  classical
  by_contra h
  push Not at h
  have bad : ∀ j : ℕ, ∃ s : RegularSlice F.observation,
      (j : ℝ) < s.time ∧ Nonempty s.stage.Carrier ∧
        ¬ ComponentsGeometrize s.stage.toClosedOrientedManifold := fun j => h (j : ℝ)
  choose slices htimes hnonempty hbad using bad
  obtain ⟨A, hA, tests⟩ := hregions slices htimes hnonempty
  obtain ⟨w₀, hw₀, hwupper, collapse⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_graph_threshold_disj K hK A hA
  obtain ⟨N, hN⟩ := tests w₀ hw₀ hwupper
  apply hbad N
  intro C
  obtain ⟨D, ⟨pieces⟩, area⟩ := hN N le_rfl C
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.geometrizes_of_hyperbolicOrCollapsed_disj _ ((slices N).componentMetric C)
    D K A w₀ collapse _ pieces
  exact hasExteriorAreaObstructionAfter_iff.mp area.toObstruction

end DifferentialGeometry.RicciFlow.LongTime

end
