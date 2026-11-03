module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontierSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimZeroFibreIsolation
public import DifferentialGeometry.Topology.Homology.HurewiczThreeWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slim_isolation {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) {Fd : W.Carrier → ℝ}
    (hFd : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fd) {cc : ℝ} {p : W.Carrier} (hpX : p ∈ Bs.source 2)
    (hfib : ∀ q ∈ Bs.source 2, C.toChain.stageMap 2 q = C.toChain.stageMap 2 p → Fd q = cc)
    (hsat : ∀ q ∈ Bs.source 2, ∀ q' ∈ Bs.source 2,
      C.toChain.stageMap 2 q = C.toChain.stageMap 2 q' → Fd q = cc → Fd q' = cc)
    (hreg : mfderiv W.model 𝓘(ℝ, ℝ) Fd p ≠ 0) :
    ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
      O ∩ C.toChain.stageMap 2 '' ({q | Fd q = cc} ∩ Bs.source 2) = {C.toChain.stageMap 2 p} := by
  have hw : C.toChain.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  have hB : C.toChain.stageMap 2 '' Bs.source 2 ⊆ Bs.base 2 := (Bs.image_eq 2).subset
  rcases WF.slim_chart _ hw with h | h
  · exact exists_isOpen_inter_image_zero_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) hFd hfib hsat hpX rfl hreg
  · exact exists_isOpen_inter_image_zero_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin]) hFd hfib
      hsat hpX rfl hreg

theorem isPreconnected_actualZeroFace {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) (k : S.ZeroIdx) :
    IsPreconnected (C.toChain.actualZeroFace k) := by
  rcases Z.face_param k with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · rw [← hr]
    exact isPreconnected_range he.isEmbedding.continuous
  · rw [← hr]
    exact isPreconnected_range he.isEmbedding.continuous

theorem zeroFace_eq_slimFibre {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ k : S.ZeroIdx, (C.toChain.actualZeroFace k ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.actualZeroFace k = Bs.fibre 2 y := by
  rintro k ⟨p, hp, hpX⟩
  have hface := Z.face_eq k
  have hF0 : Z.defFn k p = 0 := by
    have h : p ∈ {q | Z.defFn k q = 0} := hface ▸ hp
    exact h
  have hSX := C.zeroFace_inter_source_eq_preimage WF Z hrd hrd4 hrdc hprem hθ k
  have hfibsub := C.zeroFace_fibre_subset WF Z hrd hrd4 hrdc hprem hθ k hp hpX
  obtain ⟨O, hO, hOD⟩ := C.slim_isolation WF (Z.defFn_smooth k) hpX (cc := 0)
    (fun q hq hqp => by
      have h : q ∈ C.toChain.actualZeroFace k := hfibsub ⟨hq, hqp⟩
      rw [hface] at h
      exact h)
    (fun q hq q' hq' hqq' hq0 => by
      have hqf : q ∈ C.toChain.actualZeroFace k ∩ Bs.source 2 :=
        ⟨by rw [hface]; exact hq0, hq⟩
      have h : q' ∈ C.toChain.actualZeroFace k ∩ Bs.source 2 := by
        rw [hSX]
        exact ⟨hq', q, hqf, hqq'⟩
      have h' : q' ∈ C.toChain.actualZeroFace k := h.1
      rw [hface] at h'
      exact h')
    (Z.defFn_regular k p hF0)
  rw [← hface] at hOD
  refine ⟨C.toChain.stageMap 2 p, Bs.image_eq 2 ▸ mem_image_of_mem _ hpX, ?_⟩
  exact DifferentialGeometry.Topology.eq_fiber_of_isPreconnected_of_isolated
    (C.toChain.stageMap 2) (Bs.source 2) (C.toChain.actualZeroFace k)
    (C.toChain.stageMap 2 '' (C.toChain.actualZeroFace k ∩ Bs.source 2))
    (Bs.isOpen_source 2 (by decide)) (Bs.continuousOn_stageMap 2)
    (C.isPreconnected_actualZeroFace Z k) hSX ⟨O, hO, hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX)) isCompact_singleton)
    ⟨p, hpX, rfl⟩

theorem cuspFront_level_data {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i)) ∧
    C.toChain.cuspFront i = {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40} ∧
    ∀ x ∈ C.toChain.cuspFront i, mfderiv W.model 𝓘(ℝ, ℝ)
      (S.boundaryCollar.toBoundaryCollar.coreLevel i (chainBoundaryU C.toChain.E i)) x
        ≠ 0 := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3 i
  have hBFM := (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3 i
  have hc₃ := C.validity.c_two_lt_one_hundred_thousandth
  have hR := BoundaryCollar.register_R hεd hc₃
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth 3) i
  have heq : C.toChain.cuspFront i = {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40} :=
    S.boundaryCollar.toBoundaryCollar.cuspFront_eq hεd hBI hBFM
  refine ⟨S.boundaryCollar.toBoundaryCollar.contMDiff_coreLevel i hu, heq, fun x hx => ?_⟩
  have hx40 : S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40 := by
    rw [heq] at hx
    exact hx
  exact S.boundaryCollar.toBoundaryCollar.mfderiv_coreLevel_ne_zero i
    (cuspTolerance_le_thousandth _ _ _) hu C.toChain.c_two_pos.le hR
    (fun y _ => (hBI y).1) (C.derivative_on_boundary_chain i) (le_of_eq hx40)

theorem isPreconnected_cuspFront_BGR {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    IsPreconnected (C.toChain.cuspFront i) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  obtain ⟨cs, -, -, -, D, -, hD1⟩ := hcomp.labelled_smooth_product
  have hfr := hcomp.relative_frontier_eq
  have hcl : IsClosed (S.boundaryCollar.toBoundaryCollar.cuspCore i
      (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)) :=
    hcomp.compact_core.isClosed
  have hsub := hcl.frontier_subset
  rw [hfr] at hsub
  have hrange : C.toChain.cuspFront i = range (fun t : Topology.Torus =>
      ((D (t, (⟨1, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 1)) :
        S.boundaryCollar.toBoundaryCollar.cuspCore i (chainBoundaryU C.toChain.E)
          (chainBoundaryV C.toChain.E)) : W.Carrier)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hsub hx⟩
      have hxp : (D p : W.Carrier) = x := congrArg Subtype.val hp
      have hp2 : (p.2 : ℝ) = 1 := (hD1 p).mp (by rw [hxp]; exact hx)
      refine ⟨p.1, ?_⟩
      have : (p.1, (⟨1, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 1)) = p :=
        Prod.ext rfl (Subtype.ext hp2.symm)
      beta_reduce
      rw [this, hxp]
    · rintro ⟨t, rfl⟩
      exact (hD1 _).mpr rfl
  rw [hrange]
  exact isPreconnected_range (continuous_subtype_val.comp
    (D.continuous.comp (Continuous.prodMk continuous_id continuous_const)))

theorem cuspFront_eq_slimFibre {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y := by
  rintro i ⟨p, hp, hpX⟩
  obtain ⟨hsm, hfeq, hreg⟩ := C.cuspFront_level_data hrd hrd4 hrdc hprem hθ i
  have hSX := C.cuspFront_inter_source_eq_preimage WF Z hrd hrd4 hrdc hprem hθ i
  have hfibsub := C.cuspFront_fibre_subset WF Z hrd hrd4 hrdc hprem hθ i hp hpX
  obtain ⟨O, hO, hOD⟩ := C.slim_isolation WF hsm hpX (cc := 40)
    (fun q hq hqp => by
      have h : q ∈ C.toChain.cuspFront i := hfibsub ⟨hq, hqp⟩
      rw [hfeq] at h
      exact h)
    (fun q hq q' hq' hqq' hq0 => by
      have hqf : q ∈ C.toChain.cuspFront i ∩ Bs.source 2 :=
        ⟨by rw [hfeq]; exact hq0, hq⟩
      have h : q' ∈ C.toChain.cuspFront i ∩ Bs.source 2 := by
        rw [hSX]
        exact ⟨hq', q, hqf, hqq'⟩
      have h' : q' ∈ C.toChain.cuspFront i := h.1
      rw [hfeq] at h'
      exact h')
    (hreg p hp)
  rw [← hfeq] at hOD
  refine ⟨C.toChain.stageMap 2 p, Bs.image_eq 2 ▸ mem_image_of_mem _ hpX, ?_⟩
  exact DifferentialGeometry.Topology.eq_fiber_of_isPreconnected_of_isolated
    (C.toChain.stageMap 2) (Bs.source 2) (C.toChain.cuspFront i)
    (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2))
    (Bs.isOpen_source 2 (by decide)) (Bs.continuousOn_stageMap 2)
    (C.isPreconnected_cuspFront_BGR hrd hrd4 hrdc hprem hθ i) hSX ⟨O, hO, hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX)) isCompact_singleton)
    ⟨p, hpX, rfl⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
