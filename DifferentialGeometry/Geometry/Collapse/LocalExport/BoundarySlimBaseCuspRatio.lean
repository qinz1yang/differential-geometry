module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Analysis.Calculus.ManifoldDerivative
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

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

section Rank

variable {EM HM M EF HF F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] {k : ℕ}

theorem fderiv_ne_zero_of_comp_fst {φ : EuclideanSpace ℝ (Fin k) × F → M} {G : M → ℝ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x₀ : EuclideanSpace ℝ (Fin k) × F}
    (hφ : MDifferentiableAt ((𝓡 k).prod IF) IM φ x₀)
    (hφs : Surjective (mfderiv ((𝓡 k).prod IF) IM φ x₀))
    (hG : MDifferentiableAt IM 𝓘(ℝ, ℝ) G (φ x₀)) (hG0 : mfderiv IM 𝓘(ℝ, ℝ) G (φ x₀) ≠ 0)
    (hcomp : ∀ x, G (φ x) = h x.1) : fderiv ℝ h x₀.1 ≠ 0 := by
  exact (fderiv_ne_zero_iff_of_surjective_comp_fst
    (E := EF) (H := HF) (X := F) (E' := EM) (H' := HM) (M := M) (I := IF) (J := IM) (k := k)
    (φ := φ) (G := G) (h := h) (x₀ := x₀) hφ hφs hG hcomp).1 hG0

end Rank

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def cuspRatioBase (b : κ) (y : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) : ℝ :=
  (augmentedBoundaryCoord b y).1 / (augmentedBoundaryCoord b y).2 - 40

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

theorem cuspRatioBase_stageMap (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier) :
    cuspRatioBase i (C.stageMap st p) =
      chainBoundaryU C.E i p / chainBoundaryV C.E i p - 40 := by
  simp only [cuspRatioBase, augmentedBoundaryCoord, BoundaryStageChain.stageMap,
    Φ.stageProj_inr]
  rfl

end Chain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspRatio_regular_at_front {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun q => chainBoundaryU C.toChain.E i q /
        chainBoundaryV C.toChain.E i q - 40) p ∧
      mfderiv W.model 𝓘(ℝ, ℝ) (fun q => chainBoundaryU C.toChain.E i q /
        chainBoundaryV C.toChain.E i q - 40) p ≠ 0 := by
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have heq : (fun q => chainBoundaryU C.toChain.E i q /
      chainBoundaryV C.toChain.E i q - 40) =ᶠ[𝓝 p]
      fun q => chainBoundaryU C.toChain.E i q -
        40 * chainBoundaryV C.toChain.E i q := by
    filter_upwards [hspec.marker_eq_one_near_front i p hp] with q hq
    rw [hq, div_one, mul_one]
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth 3) i
  have hv : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryV C.toChain.E i) :=
    (chainBoundaryVContinuousLinearMap (ι := S.IntTag) i).contDiff.comp_contMDiff
      (C.stage_smooth 3)
  have hsm : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun q => chainBoundaryU C.toChain.E i q -
      40 * chainBoundaryV C.toChain.E i q) p :=
    ((hu.sub (contMDiff_const.mul hv)) p).mdifferentiableAt (by simp)
  refine ⟨hsm.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq]
  exact hspec.defining_differential_ne_zero i p hp

theorem cuspRatio_baseChart_of_chart {EF HF F : Type*} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EF) = Module.finrank ℝ E3)
    {Bs : Bases C.toChain} {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) (hpX : p ∈ Bs.source 2)
    (hch : SmoothProductChartAt W.model IF (F := F) 1 (C.toChain.stageMap 2) (Bs.source 2)
      (Bs.base 2) (C.toChain.stageMap 2 p)) :
    ∃ σ : EuclideanSpace ℝ (Fin 1) → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      σ 0 = C.toChain.stageMap 2 p ∧ ContDiff ℝ ∞ σ ∧ Topology.IsEmbedding σ ∧
      (∀ x, Injective (fderiv ℝ σ x)) ∧
      (∃ O, IsOpen O ∧ range σ = Bs.base 2 ∩ O) ∧ fderiv ℝ (cuspRatioBase i ∘ σ) 0 ≠ 0 := by
  obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hr, hφ, hrφ, hf⟩ := hch
  have hpφ : p ∈ range φ := by
    rw [hrφ]
    exact ⟨hpX, 0, h0⟩
  obtain ⟨x₀, hx₀⟩ := hpφ
  have hx₀1 : x₀.1 = 0 := by
    have h1 : C.toChain.stageMap 2 (φ (x₀.1, x₀.2)) = σ x₀.1 := hf x₀.1 x₀.2
    have h2 : C.toChain.stageMap 2 (φ x₀) = σ 0 := by rw [hx₀, h0]
    exact hσe.injective (h1.symm.trans h2)
  obtain ⟨hGd, hG0⟩ := C.cuspRatio_regular_at_front hrd hrd4 hrdc hprem hθ i hp
  have hcomp : ∀ x, (fun q => chainBoundaryU C.toChain.E i q /
      chainBoundaryV C.toChain.E i q - 40) (φ x) = (cuspRatioBase i ∘ σ) x.1 :=
    fun x => by
      change _ = cuspRatioBase i (σ x.1)
      rw [← hf x.1 x.2, cuspRatioBase_stageMap C.toChain 2 i]
  have hφd : MDifferentiableAt ((𝓡 1).prod IF) W.model φ x₀ :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hφs : Surjective (mfderiv ((𝓡 1).prod IF) W.model φ x₀) :=
    (bijective_mfderiv_of_isImmersionAt ((𝓡 1).prod IF) W.model φ x₀
      (hφ.isImmersion.isImmersionAt x₀) hdim).2
  rw [← hx₀] at hGd hG0
  have hne := fderiv_ne_zero_of_comp_fst hφd hφs hGd hG0 hcomp
  rw [hx₀1] at hne
  exact ⟨σ, h0, hσs, hσe, hσd, ⟨O, hO, hr⟩, hne⟩

theorem cuspRatio_baseChart {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) (hpX : p ∈ Bs.source 2) :
    ∃ σ : EuclideanSpace ℝ (Fin 1) → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      σ 0 = C.toChain.stageMap 2 p ∧ ContDiff ℝ ∞ σ ∧ Topology.IsEmbedding σ ∧
      (∀ x, Injective (fderiv ℝ σ x)) ∧
      (∃ O, IsOpen O ∧ range σ = Bs.base 2 ∩ O) ∧ fderiv ℝ (cuspRatioBase i ∘ σ) 0 ≠ 0 := by
  have hy : C.toChain.stageMap 2 p ∈ Bs.base 2 := by
    rw [← Bs.image_eq 2]
    exact mem_image_of_mem _ hpX
  rcases WF.slim_chart _ hy with hch | hch
  · exact C.cuspRatio_baseChart_of_chart
      (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin])
      hrd hrd4 hrdc hprem hθ i hp hpX hch
  · exact C.cuspRatio_baseChart_of_chart
      (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin])
      hrd hrd4 hrdc hprem hθ i hp hpX hch

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
