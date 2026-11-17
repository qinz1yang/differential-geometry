module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionRegularity
public import DifferentialGeometry.Geometry.Manifold.MFDeriv.Fermat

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

theorem contMDiff_zeroMarker_W (k : S.ZeroIdx) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (C.toChain.zeroMarker k) :=
  (blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (S.zeroTag k))).contDiff.comp_contMDiff (C.stage_smooth 3)

theorem contMDiff_zeroCoord_W (k : S.ZeroIdx) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (C.toChain.zeroCoord k) :=
  ((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
    (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (S.zeroTag k)))).contDiff.comp_contMDiff (C.stage_smooth 3)
theorem exists_defFn (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    ∃ F : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ p, F p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) F p ≠ 0) ∧
      C.toChain.actualZeroDomain k = {p | F p ≤ 0} ∧
      C.toChain.actualZeroFace k = {p | F p = 0} ∧
      ∃ O : Set W.Carrier, IsOpen O ∧ C.toChain.actualZeroFace k ⊆ O ∧
        ∀ p ∈ O, 99 / 100 * S.zeroRadius k < C.toChain.zeroMarker k p ∧
          F p = C.toChain.zeroCoord k p / C.toChain.zeroMarker k p - 2 / 5 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, he, hT, -⟩ := C.std
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, -⟩ := radial_facts S.family.zero k
  have hδ := C.delta_zero_lt_E
  have hZE := C.toChain.zeroBind (by linarith only [hT1]) he k
  have hrad := zeroModel_radial_bounds S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
    C.toChain.zeroBindMap hδ hZE
  have hband : IsOpen {x : W.pieceInterior ⊤ |
      39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100} :=
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)
  have hOo : IsOpen (Subtype.val '' {x : W.pieceInterior ⊤ |
      39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100}) :=
    (W.pieceInterior ⊤).isOpen.isOpenMap_subtype_val _ hband
  have hGz : {p | C.toChain.zeroDefinerW k p = 0} = C.toChain.actualZeroFace k :=
    C.toChain.zeroDefiner_eq_zero_iff hΔ hT he k
  have hGle : {p | C.toChain.zeroDefinerW k p ≤ 0} = C.toChain.actualZeroDomain k :=
    C.toChain.zeroDefiner_nonpos_iff hΔ hT he k
  have hzero : {p | C.toChain.zeroDefinerW k p = 0} ⊆ Subtype.val '' {x : W.pieceInterior ⊤ |
      39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100} := by
    intro p hp
    have hp' : p ∈ C.toChain.actualZeroFace k := by rw [← hGz]; exact hp
    rw [C.toChain.actualZeroFace_eq_image hT1 he k] at hp'
    obtain ⟨y, hy, rfl⟩ := hp'
    have hyη := abs_lt.mp ((hrad y hy.1).2.2
      (by rw [show (4 / 10 : ℝ) = 2 / 5 by norm_num]; exact hy.2))
    exact ⟨y, ⟨by linarith only [hyη.1], by linarith only [hyη.2]⟩, rfl⟩
  have hmark : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun p => ((S.family.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ * C.toChain.zeroMarker k p) :=
    contMDiff_const.mul (C.contMDiff_zeroMarker_W k)
  have hapos : ∀ p ∈ Subtype.val '' {x : W.pieceInterior ⊤ |
      39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100},
      0 < ((S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        C.toChain.zeroMarker k p := by
    rintro p ⟨x, hx, rfl⟩
    have hv := C.zeroMarker_pos_band k x hx.1 hx.2
    exact mul_pos (inv_pos.mpr hR) (by change 0 < (C.toChain.zeroBindMap x
      (.inr (.inr (.inr (.inl k))))).snd; linarith only [hv, hR])
  have hfactor : ∀ p ∈ Subtype.val '' {x : W.pieceInterior ⊤ |
      39 / 100 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100},
      C.toChain.zeroDefinerW k p =
        (((S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          C.toChain.zeroMarker k p) *
        (C.toChain.zeroCoord k p / C.toChain.zeroMarker k p - 2 / 5) := by
    rintro p ⟨x, hx, rfl⟩
    have hv := C.zeroMarker_pos_band k x hx.1 hx.2
    rw [C.toChain.zeroDefinerW_val k x]
    exact definer_sub_eq S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
      C.toChain.zeroBindMap hx.1 hx.2 (by linarith only [hv, hR])
  obtain ⟨F, N, hNo, hZN, hNO, hFs, hFN, hle, heq, hFreg⟩ :=
    exists_ratioCompatible_global_definer (C.contMDiff_zeroDefinerW k)
      (C.zeroDefinerW_regular hεr k) hOo hzero hmark.contMDiffOn hapos hfactor
  refine ⟨F, hFs, hFreg, ?_, ?_, N, hNo, ?_, fun p hp => ?_⟩
  · rw [← hGle, hle]
  · rw [← hGz, heq]
  · rw [← hGz]
    exact hZN
  · obtain ⟨x, hx, rfl⟩ := hNO (subset_closure hp)
    exact ⟨by
      have hv := C.zeroMarker_pos_band k x hx.1 hx.2
      exact hv, hFN _ hp⟩
theorem frontier_actualZeroDomain (k : S.ZeroIdx) {F : W.Carrier → ℝ}
    (hFc : Continuous F) (hreg : ∀ p, F p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) F p ≠ 0)
    (hdom : C.toChain.actualZeroDomain k = {p | F p ≤ 0})
    (hface : C.toChain.actualZeroFace k = {p | F p = 0}) :
    frontier (C.toChain.actualZeroDomain k) = C.toChain.actualZeroFace k := by
  rw [hdom, hface, (isClosed_le hFc continuous_const).frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    refine le_antisymm hx (not_lt.mp fun hlt => hxi ?_)
    exact interior_mono (fun y (hy : F y < 0) => le_of_lt hy)
      ((isOpen_lt hFc continuous_const).interior_eq ▸ hlt)
  · intro hx
    have hx0 : F x = 0 := hx
    refine ⟨le_of_eq hx0, fun hint => ?_⟩
    have hxf : x ∈ C.toChain.actualZeroFace k := by rw [hface]; exact hx
    obtain ⟨y, hy1, hy2⟩ := DifferentialGeometry.Geometry.Manifold.exists_gt_of_mfderiv_ne_zero
      (I := W.model) (C.isInteriorPoint_of_mem_actualZeroFace k hxf) (hreg x hx0)
      (isOpen_interior.mem_nhds hint)
    have hyc : y ∈ {p | F p ≤ 0} := interior_subset hy1
    have hyc' : F y ≤ 0 := hyc
    linarith

theorem exists_boundaryZeroDefining (hεr : εr < 1 / 2) :
    Nonempty (BoundaryZeroDefining C.toChain) := by
  choose F hFs hFreg hdom hface O hOo hfO hratio using C.exists_defFn hεr
  exact ⟨{
    defFn := F
    defFn_smooth := hFs
    defFn_regular := hFreg
    domain_eq := hdom
    face_eq := hface
    frontier_eq := fun k => C.frontier_actualZeroDomain k (hFs k).continuous (hFreg k)
      (hdom k) (hface k)
    ratio_near := fun k => ⟨O k, hOo k, hfO k, hratio k⟩
    transport := C.exists_transport_to_actualZeroDomain hεr }⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
