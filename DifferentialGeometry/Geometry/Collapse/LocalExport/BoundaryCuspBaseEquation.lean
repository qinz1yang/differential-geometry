import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWithCarrier
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlim
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedCloudKernel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreChainExistence
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreOnChain
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExit
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPiecesFromProduct
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSplitting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspTaylor
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorBudget
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorLocalModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorRanks
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageMarker
import DifferentialGeometry.Geometry.Collapse.BoundaryJointConstruction
import DifferentialGeometry.Geometry.Collapse.BoundaryRigidityEstimates
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsOfChain
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueOscillation
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryValueEstimates
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainTransport
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModel
import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherenceApplications
import DifferentialGeometry.Geometry.Fibration.StageCloudBudget
import DifferentialGeometry.Geometry.Fibration.StageFirstPruning
import DifferentialGeometry.Geometry.Fibration.StageFirstTest
import DifferentialGeometry.Geometry.Fibration.StageMean
import DifferentialGeometry.Geometry.Fibration.StageMeanInterior
import DifferentialGeometry.Geometry.Fibration.ZeroBlockIsolation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications
import DifferentialGeometry.Topology.VectorBundle.LineOrientedSurfaceRows
import DifferentialGeometry.Topology.VectorBundle.SphereBundleEndsApplications
import DifferentialGeometry.Topology.VectorBundle.UnitOrientation
import DifferentialGeometry.Geometry.Boundary.BoundaryInteriorAnalytic
import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModelApplications
import DifferentialGeometry.Geometry.Fibration.FirstCloudPlaneField

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def chainBoundaryVContinuousLinearMap (b : κ) : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ² ℝ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ : WithLp 2 (ℝ² × ℝ) ≃L[ℝ] ℝ² × ℝ) :
      WithLp 2 (ℝ² × ℝ) →L[ℝ] ℝ² × ℝ).comp
      (PiLp.proj 2 (fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)) (Sum.inr b)))

def cuspBaseCLM (b : κ) : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ :=
  chainBoundaryUContinuousLinearMap b - (40 : ℝ) • chainBoundaryVContinuousLinearMap b

omit [Fintype ι] [Fintype κ] in
theorem cuspBaseCLM_apply (b : κ) (y : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    cuspBaseCLM b y =
      (augmentedBoundaryCoord b y).1 - 40 * (augmentedBoundaryCoord b y).2 :=
  rfl

theorem clm_comp_mfderiv_ne_zero {EM HM M F : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} (L : F →L[ℝ] ℝ)
    {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p) (h : mfderiv I 𝓘(ℝ, ℝ) (L ∘ f) p ≠ 0) :
    L.comp (mfderiv I 𝓘(ℝ, F) f p) ≠ 0 := by
  have h1 := mfderiv_comp p L.mdifferentiableAt hf
  rw [L.mfderiv_eq] at h1
  intro h0
  apply h
  rw [h1]
  exact h0

end Generic

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Chain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

theorem cuspBaseCLM_stageMap (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier) :
    cuspBaseCLM i (C.stageMap st p) =
      chainBoundaryU C.E i p - 40 * chainBoundaryV C.E i p := by
  rw [cuspBaseCLM_apply]
  simp only [augmentedBoundaryCoord, BoundaryStageChain.stageMap, Φ.stageProj_inr]
  rfl

end Chain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem contMDiff_stageMap (st : Fin 3) :
    ContMDiff W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      (C.toChain.stageMap st) :=
  ((actualSlots S).stageProj st).contDiff.comp_contMDiff (C.stage_smooth 3)

theorem cuspBase_front_zero (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) : cuspBaseCLM i (C.toChain.stageMap st p) = 0 := by
  have hfr : chainBoundaryU C.toChain.E i p = 40 * chainBoundaryV C.toChain.E i p :=
    hp.2
  rw [cuspBaseCLM_stageMap C.toChain st i p, hfr, sub_self]

theorem cuspBase_comp_stageMap (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) :
    (cuspBaseCLM i ∘ C.toChain.stageMap st) =
      fun q => chainBoundaryU C.toChain.E i q - 40 * chainBoundaryV C.toChain.E i q :=
  funext (cuspBaseCLM_stageMap C.toChain st i)

theorem cuspBase_differential_ne_zero {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    (cuspBaseCLM i).comp
        (mfderiv W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
          (C.toChain.stageMap st) p) ≠ 0 := by
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hne : mfderiv W.model 𝓘(ℝ, ℝ) (fun q => chainBoundaryU C.toChain.E i q -
      40 * chainBoundaryV C.toChain.E i q) p ≠ 0 :=
    hspec.defining_differential_ne_zero i p hp
  rw [← C.cuspBase_comp_stageMap st i] at hne
  exact clm_comp_mfderiv_ne_zero (cuspBaseCLM i)
    ((C.contMDiff_stageMap st).mdifferentiableAt (by simp)) hne

theorem cuspBase_ratio_near {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    ∀ᶠ q in 𝓝 p, chainBoundaryU C.toChain.E i q / chainBoundaryV C.toChain.E i q -
      40 = cuspBaseCLM i (C.toChain.stageMap st q) := by
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  filter_upwards [hspec.marker_eq_one_near_front i p hp] with q hq
  rw [cuspBaseCLM_stageMap C.toChain st i q, hq, div_one, mul_one]

theorem cuspBase_equation {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) :
    ∀ p ∈ C.toChain.cuspFront i, cuspBaseCLM i (C.toChain.stageMap st p) = 0 ∧
      (cuspBaseCLM i).comp
          (mfderiv W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
            (C.toChain.stageMap st) p) ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, chainBoundaryU C.toChain.E i q / chainBoundaryV C.toChain.E i q -
          40 = cuspBaseCLM i (C.toChain.stageMap st q) := fun _ hp =>
  ⟨C.cuspBase_front_zero st i hp,
    C.cuspBase_differential_ne_zero hrd hrd4 hrdc hprem hθ st i hp,
    C.cuspBase_ratio_near hrd hrd4 hrdc hprem hθ st i hp⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
