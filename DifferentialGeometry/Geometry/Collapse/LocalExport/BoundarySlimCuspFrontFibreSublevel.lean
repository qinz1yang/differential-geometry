module

public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Analysis.Calculus.ManifoldDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspExit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Topology.Maps.Proper.FibreNeighborhood
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base

@[expose] public section

section BoundarySlimBaseCuspEquationBody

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Generic

variable {X Y : Type*} [TopologicalSpace X]

theorem relImage_iff_of_local_sublevel {f : X → Y} {U : Set X} {Bs : Set Y}
    (himg : f '' U = Bs) {A Cs M N : Set X} (hM : M = (interior (A ∪ Cs))ᶜ) (hN : IsOpen N)
    {F : X → ℝ} {φ : Y → ℝ} (hF : ContinuousOn F N) (hpb : ∀ q, φ (f q) = F q)
    (hcore : Cs ∩ N = {x | x ∈ N ∧ F x ≤ 0}) (hlev : {x | x ∈ N ∧ F x = 0} ⊆ M) {O : Set Y}
    (hO : ∀ q ∈ U, f q ∈ O → q ∈ N ∧ q ∉ A) {y : Y} (hy : y ∈ Bs ∩ O) :
    y ∈ f '' (M ∩ U) ↔ 0 ≤ φ y := by
  obtain ⟨hyB, hyO⟩ := hy
  constructor
  · rintro ⟨q, ⟨hqM, hqU⟩, rfl⟩
    rw [hpb]
    by_contra hneg
    push Not at hneg
    have hqN := (hO q hqU hyO).1
    have hopen : IsOpen {x | x ∈ N ∧ F x < 0} := hF.isOpen_inter_preimage hN isOpen_Iio
    have hsub : {x | x ∈ N ∧ F x < 0} ⊆ A ∪ Cs := fun x hx => Or.inr (by
      have h : x ∈ Cs ∩ N := by rw [hcore]; exact ⟨hx.1, hx.2.le⟩
      exact h.1)
    rw [hM] at hqM
    exact hqM (interior_maximal hsub hopen ⟨hqN, hneg⟩)
  · intro hφ
    rw [← himg] at hyB
    obtain ⟨q, hqU, rfl⟩ := hyB
    obtain ⟨hqN, hqA⟩ := hO q hqU hyO
    rw [hpb] at hφ
    refine ⟨q, ⟨?_, hqU⟩, rfl⟩
    rcases hφ.lt_or_eq with hpos | hzero
    · rw [hM]
      intro hint
      rcases interior_subset hint with hA | hC
      · exact hqA hA
      · have h : q ∈ Cs ∩ N := ⟨hC, hqN⟩
        rw [hcore] at h
        exact absurd h.2 (not_le.mpr hpos)
    · exact hlev ⟨hqN, hzero.symm⟩

end Generic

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

theorem removed_split (i : Fin S.boundaryCollar.cusp.count) :
    (⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores =
      ((⋃ k, C.toChain.actualZeroDomain k) ∪ ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) ∪
        C.toChain.cuspCore i := by
  ext x
  simp only [BoundaryStageChain.cuspCores, mem_union, mem_iUnion]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hji : j = i
      · exact Or.inr (hji ▸ hj)
      · exact Or.inl (Or.inr ⟨j, hji, hj⟩)
  · rintro ((h | ⟨j, -, hj⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inr ⟨i, h⟩

theorem cuspFront_subset_sep {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) {near : Set W.Carrier} {F : W.Carrier → ℝ}
    (hfront : C.toChain.cuspFront i = {x | x ∈ near ∧ F x = 0})
    (hcore : C.toChain.cuspCore i ∩ near = {x | x ∈ near ∧ F x ≤ 0}) :
    C.toChain.cuspFront i ⊆ near ∩ ((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j)ᶜ := by
  intro x hx
  have hx' : x ∈ near ∧ F x = 0 := by rw [hfront] at hx; exact hx
  have hxC : x ∈ C.toChain.cuspCore i := by
    have h : x ∈ C.toChain.cuspCore i ∩ near := by rw [hcore]; exact ⟨hx'.1, hx'.2.le⟩
    exact h.1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  refine ⟨hx'.1, ?_⟩
  rintro (hZ | hCj)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hZ
    exact disjoint_left.mp (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k)
      hxC hk
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hCj
    obtain ⟨hji, hxj⟩ := mem_iUnion.mp hj
    exact disjoint_left.mp (hspec.pairwise_disjoint i j (Ne.symm hji)) hxC hxj

theorem isClosed_removed_sep {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    IsClosed ((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) := by
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  exact (isClosed_iUnion_of_finite fun k => (Z.isCompact_domain k).isClosed).union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (hspec.compact_core j).isClosed)

theorem cuspFront_subset_M₁ {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    C.toChain.cuspFront i ⊆ C.toChain.zeroDomainCuspCoreInteriorComplement := by
  intro x hx
  have hfr : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ]
    exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hcl : IsClosed C.toChain.zeroDomainCuspCoreInteriorComplement := isOpen_interior.isClosed_compl
  exact hcl.frontier_subset hfr

theorem slimBaseDomain_cuspEquation {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hX : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y₀ ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y₀ ∧ cuspBaseCLM i y₀ = 0 ∧
      ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y₀ ∈ O ∧ ∀ y ∈ Bs.base 2 ∩ O, (y ∈ Bs.slimBaseDomain ↔ 0 ≤ cuspBaseCLM i y) := by
  obtain ⟨y₀, hy₀, hH⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hX
  obtain ⟨near, -, hsm, -, hfront, hcore⟩ := C.cuspFnLink hrd hrd4 hrdc hprem hθ i
  have hsep := C.cuspFront_subset_sep hrd hrd4 hrdc hprem hθ i hfront hcore
  have hAcl := C.isClosed_removed_sep Z hrd hrd4 hrdc hprem hθ i
  obtain ⟨O, hO, hy₀O, hOsub⟩ := DifferentialGeometry.Topology.exists_isOpen_fibre_subset_of_properOn
    (C.contMDiff_stageMap 2).continuous.continuousOn (Bs.image_eq 2) (Bs.proper 2)
    (near.isOpen.inter hAcl.isOpen_compl) hy₀ (fun q hq => hsep (hH ▸ hq))
  have hzero : cuspBaseCLM i y₀ = 0 := by
    obtain ⟨p, hp, -⟩ := hX
    have hpf : p ∈ Bs.fibre 2 y₀ := hH ▸ hp
    have hpy : C.toChain.stageMap 2 p = y₀ := hpf.2
    rw [← hpy]
    exact C.cuspBase_front_zero 2 i hp
  have hM : C.toChain.zeroDomainCuspCoreInteriorComplement = (interior (((⋃ k, C.toChain.actualZeroDomain k) ∪
      ⋃ (j) (_ : j ≠ i), C.toChain.cuspCore j) ∪ C.toChain.cuspCore i))ᶜ := by
    unfold BoundaryStageChain.zeroDomainCuspCoreInteriorComplement
    rw [C.removed_split i]
  have hlev : {x | x ∈ near ∧ chainBoundaryU C.toChain.E i x -
      40 * chainBoundaryV C.toChain.E i x = 0} ⊆ C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [← hfront]
    exact C.cuspFront_subset_M₁ Z hrd hrd4 hrdc hprem hθ i
  refine ⟨y₀, hy₀, hH, hzero, O, hO, hy₀O, fun y hy => ?_⟩
  exact relImage_iff_of_local_sublevel (Bs.image_eq 2) hM near.isOpen hsm.continuousOn
    (cuspBaseCLM_stageMap C.toChain 2 i) hcore hlev
    (fun q hq hqO => ⟨(hOsub q hq hqO).1, (hOsub q hq hqO).2⟩) hy

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end BoundarySlimBaseCuspEquationBody

section BoundarySlimBaseCuspRatioBody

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

attribute [local instance] interiorCharted interiorManifold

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
  have hne := DifferentialGeometry.Analysis.fderiv_ne_zero_of_comp_fst hφd hφs hGd hG0 hcomp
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

end

end BoundarySlimBaseCuspRatioBody

section BoundarySlimCuspFrontFibreSublevelBody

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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

theorem exists_cuspFront_fibre_and_baseDomain_sublevel {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hX : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y₀ ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y₀ ∧
      cuspRatioBase i y₀ = 0 ∧
      (∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y₀ ∈ O ∧ ∀ y ∈ Bs.base 2 ∩ O, (y ∈ Bs.slimBaseDomain ↔ 0 ≤ cuspBaseCLM i y)) ∧
      ∃ σ : EuclideanSpace ℝ (Fin 1) →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
        σ 0 = y₀ ∧ ContDiff ℝ ∞ σ ∧ (∃ O, IsOpen O ∧ range σ = Bs.base 2 ∩ O) ∧
        fderiv ℝ (cuspRatioBase i ∘ σ) 0 ≠ 0 := by
  obtain ⟨y₀, hy₀, hH, -, O, hO, hy₀O, hD⟩ :=
    C.slimBaseDomain_cuspEquation WF Z hrd hrd4 hrdc hprem hθ i hX
  obtain ⟨p, hp, hpX⟩ := hX
  have hpy : C.toChain.stageMap 2 p = y₀ := by
    have h : p ∈ Bs.fibre 2 y₀ := hH ▸ hp
    exact h.2
  obtain ⟨σ, hσ0, hσs, -, -, hσO, hne⟩ :=
    C.cuspRatio_baseChart WF hrd hrd4 hrdc hprem hθ i hp hpX
  have hfr : (9 / 10 : ℝ) ≤ chainBoundaryV C.toChain.E i p ∧
      chainBoundaryU C.toChain.E i p = 40 * chainBoundaryV C.toChain.E i p := hp
  have hzero : cuspRatioBase i y₀ = 0 := by
    rw [← hpy, cuspRatioBase_stageMap C.toChain 2 i p, hfr.2,
      mul_div_assoc, div_self (by linarith [hfr.1]), mul_one, sub_self]
  exact ⟨y₀, hy₀, hH, hzero, ⟨O, hO, hy₀O, hD⟩, σ, hσ0.trans hpy, hσs, hσO, hne⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end BoundarySlimCuspFrontFibreSublevelBody
