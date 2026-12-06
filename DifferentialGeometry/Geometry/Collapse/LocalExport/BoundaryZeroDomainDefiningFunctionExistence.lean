module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionRegularity
public import DifferentialGeometry.Geometry.Manifold.MFDeriv.Fermat
public import DifferentialGeometry.Geometry.Collapse.BoundaryRemovedRegionBuffer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.Connected.InteriorUnion
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Topology.Manifold.RegularSublevel
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces

public section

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
    exact interior_mono (s := {y | F y < 0}) (t := {y | F y ≤ 0})
      (fun y (hy : F y < 0) => le_of_lt hy)
      (by rw [(isOpen_lt hFc continuous_const).interior_eq]; exact hlt)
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

section SublevelSetManifoldBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Carrier

variable {W : CompactCarrier.{0}} {ι : Type*}

theorem compl_interior_iUnion_sublevel [Fintype ι] {t : ι → W.Carrier → ℝ}
    (hsm : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (t i))
    (hreg : ∀ i x, t i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (t i) x ≠ 0)
    (hint : ∀ i x, t i x = 0 → W.model.IsInteriorPoint x)
    (hdisj : Pairwise (Disjoint on fun i => {x | t i x ≤ 0})) :
    (interior (⋃ i, {x | t i x ≤ 0}))ᶜ = {x | 0 ≤ ∏ i, t i x} := by
  classical
  have hI : ∀ i, interior {x | t i x ≤ 0} = {x | t i x < 0} := fun i =>
    interior_sublevel_eq (hsm i) (hreg i) (hint i)
  rw [DifferentialGeometry.Topology.interior_iUnion_of_disjoint_closed
    (fun i => isClosed_le (hsm i).continuous continuous_const) hdisj]
  simp_rw [hI]
  ext x
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt]
  constructor
  · intro h
    exact Finset.prod_nonneg fun i _ => h i
  · intro h i
    by_contra hneg
    rw [not_le] at hneg
    have hpos : ∀ j ∈ Finset.univ.erase i, 0 < t j x := fun j hj => by
      by_contra hle
      rw [not_lt] at hle
      exact Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj))
        (show x ∈ {x | t j x ≤ 0} from hle) (show x ∈ {x | t i x ≤ 0} from hneg.le)
    have hprod : ∏ j, t j x = t i x * ∏ j ∈ Finset.univ.erase i, t j x :=
      (Finset.mul_prod_erase Finset.univ (fun j => t j x) (Finset.mem_univ i)).symm
    have : ∏ j, t j x < 0 := by
      rw [hprod]
      exact mul_neg_of_neg_of_pos hneg (Finset.prod_pos hpos)
    linarith

theorem exists_isManifold_of_sublevel_set {S : Set W.Carrier} (f : W.Carrier → ℝ)
    (hS : S = {x | f x ≤ 0}) (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = 0 → x ∈ W.interior) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) ↥S,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ ↥S ∧ ContMDiff (𝓡∂ 3) W.model ∞ (fun x : ↥S => x.1) ∧
      (∀ x : ↥S, Function.Bijective
        (mfderiv (𝓡∂ 3) W.model (fun y : ↥S => y.1) x)) ∧
      (∀ x : ↥S, (𝓡∂ 3).IsBoundaryPoint x ↔ (W.model.IsBoundaryPoint x.1 ∨ f x.1 = 0)) := by
  subst hS
  exact ⟨DifferentialGeometry.Topology.ThreeManifold.GraphManifold.carrierSublevelChartedSpace W f 0 hf hreg hint,
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.carrierSublevel_isManifold W f 0 hf hreg hint,
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.carrierSublevel_contMDiff_val W f 0 hf hreg hint,
    fun x => Manifold.regularSublevel_mfderiv_val_bijective W f 0 hf hreg hint x,
    fun x => Manifold.regularSublevel_isBoundaryPoint_iff hf hreg hint
      (x := x)⟩

theorem isManifold_compl_interior_union [Finite ι] {t : ι → W.Carrier → ℝ}
    (hsm : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (t i))
    (hreg : ∀ i x, t i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (t i) x ≠ 0)
    (hint : ∀ i x, t i x = 0 → W.model.IsInteriorPoint x)
    (hdisj : Pairwise (Disjoint on fun i => {x | t i x ≤ 0})) {S : Set W.Carrier}
    (hS : S = (interior (⋃ i, {x | t i x ≤ 0}))ᶜ) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) ↥S,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ ↥S ∧ ContMDiff (𝓡∂ 3) W.model ∞ (fun x : ↥S => x.1) ∧
      (∀ x : ↥S, Function.Bijective
        (mfderiv (𝓡∂ 3) W.model (fun y : ↥S => y.1) x)) ∧
      (∀ x : ↥S, (𝓡∂ 3).IsBoundaryPoint x ↔
        (W.model.IsBoundaryPoint x.1 ∨ ∃ i, t i x.1 = 0)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hset : S = {x | 0 - ∏ i, t i x ≤ 0} := by
    rw [hS, compl_interior_iUnion_sublevel hsm hreg hint hdisj]
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x => 0 - ∏ i, t i x) :=
    contMDiff_const.sub (contMDiff_finsetProd (fun i _ => hsm i))
  have hzero : ∀ x, (0 - ∏ i, t i x) = 0 → ∃ j, t j x = 0 := fun x hx => by
    have h : ∏ i, t i x = 0 := by linarith
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨j, hj⟩
  have hreg' : ∀ x, (0 - ∏ i, t i x) = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (fun y => 0 - ∏ i, t i y) x ≠ 0 := by
    intro x hx
    obtain ⟨j, hj⟩ := hzero x hx
    have hpos : ∀ i ∈ Finset.univ.erase j, 0 < t i x := fun i hi => by
      by_contra hle
      rw [not_lt] at hle
      exact Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hi))
        (show x ∈ {x | t i x ≤ 0} from hle) (show x ∈ {x | t j x ≤ 0} from hj.le)
    have hR : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun y => ∏ i ∈ Finset.univ.erase j, t i y) :=
      contMDiff_finsetProd (fun i _ => hsm i)
    have hPeq : (fun y => ∏ i, t i y) =
        fun y => t j y * ∏ i ∈ Finset.univ.erase j, t i y :=
      funext fun y => (Finset.mul_prod_erase Finset.univ (fun i => t i y)
        (Finset.mem_univ j)).symm
    have hP : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x :=
      ((contMDiff_finsetProd (fun i _ => hsm i)) x).mdifferentiableAt (by simp)
    have hmul := mfderiv_mul_of_eq_zero ((hsm j x).mdifferentiableAt (by simp))
      ((hR x).mdifferentiableAt (by simp)) hj
    have hne : mfderiv W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x ≠ 0 := by
      rw [hPeq, hmul]
      exact smul_ne_zero (Finset.prod_pos hpos).ne' (hreg j x hj)
    intro h0
    apply hne
    have h := DifferentialGeometry.Manifold.mfderiv_const_sub_real hP 0
    have h' : -(show E3 →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x) = 0 :=
      h.symm.trans h0
    exact neg_eq_zero.mp h'
  have hint' : ∀ x, (0 - ∏ i, t i x) = 0 → x ∈ W.interior := fun x hx => by
    obtain ⟨j, hj⟩ := hzero x hx
    exact hint j x hj
  obtain ⟨cs, h1, h2, h3, h4⟩ := exists_isManifold_of_sublevel_set _ hset hf hreg' hint'
  refine ⟨cs, ?_⟩
  let _ := cs
  refine ⟨h1, h2, h3, fun x => (h4 x).trans (or_congr_right ⟨hzero x.1, fun ⟨j, hj⟩ => ?_⟩)⟩
  have : ∏ i, t i x.1 = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
  linarith

end Carrier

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

theorem cuspLevel_data {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun y => S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) y - 40) ∧
    (∀ x, S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x - 40 = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (fun y => S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) y - 40) x ≠ 0) ∧
    (∀ x, S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x - 40 = 0 → W.model.IsInteriorPoint x) ∧
    {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x - 40 ≤ 0} = C.toChain.cuspCore i ∧
    {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x - 40 = 0} = C.toChain.cuspFront i := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3 i
  have hBFM := (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3 i
  have hc₃ := C.validity.c_two_lt_one_hundred_thousandth
  have hR := BoundaryCollar.register_R hεd hc₃
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth 3) i
  have hcore : C.toChain.cuspCore i = {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x ≤ 40} :=
    S.boundaryCollar.toBoundaryCollar.cuspCore_eq hεd hBI hBFM
  have hfront : C.toChain.cuspFront i = {x | S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40} :=
    S.boundaryCollar.toBoundaryCollar.cuspFront_eq hεd hBI hBFM
  refine ⟨(S.boundaryCollar.toBoundaryCollar.contMDiff_coreLevel i hu).sub contMDiff_const,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hx40 : S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x = 40 := by linarith
    rw [MFDeriv.mfderiv_sub_const]
    exact S.boundaryCollar.toBoundaryCollar.mfderiv_coreLevel_ne_zero i
      (cuspTolerance_le_thousandth _ _ _) hu C.toChain.c_two_pos.le hR
      (fun y _ => (hBI y).1) (C.derivative_on_boundary_chain i) (le_of_eq hx40)
  · have hx40 : S.boundaryCollar.toBoundaryCollar.coreLevel i
        (chainBoundaryU C.toChain.E i) x = 40 := by linarith
    have hxF : x ∈ S.boundaryCollar.toBoundaryCollar.cuspFront i
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) := by
      change x ∈ C.toChain.cuspFront i
      rw [hfront]
      exact hx40
    exact (S.boundaryCollar.toBoundaryCollar.mem_strip_of_mem_front hεd hBI hxF).2
  · rw [hcore]
    ext x
    simp only [mem_ofPred_eq, sub_nonpos]
  · rw [hfront]
    ext x
    simp only [mem_ofPred_eq, sub_eq_zero]

theorem M₁_isManifold (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) ↥C.toChain.zeroDomainCuspCoreInteriorComplement,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ ↥C.toChain.zeroDomainCuspCoreInteriorComplement ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun x : ↥C.toChain.zeroDomainCuspCoreInteriorComplement => x.1) ∧
      (∀ x : ↥C.toChain.zeroDomainCuspCoreInteriorComplement, Function.Bijective
        (mfderiv (𝓡∂ 3) W.model (fun y : ↥C.toChain.zeroDomainCuspCoreInteriorComplement => y.1) x)) ∧
      (∀ x : ↥C.toChain.zeroDomainCuspCoreInteriorComplement, (𝓡∂ 3).IsBoundaryPoint x ↔
        x.1 ∈ (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i) ∧
      CompactSpace ↥C.toChain.zeroDomainCuspCoreInteriorComplement := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hcusp := C.cuspLevel_data hrd hrd4 hrdc hprem hθ
  let t : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count → W.Carrier → ℝ :=
    Sum.elim Zd.defFn (fun i y => S.boundaryCollar.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) y - 40)
  have hsm : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (t i) := by
    rintro (k | i)
    · exact Zd.defFn_smooth k
    · exact (hcusp i).1
  have hreg : ∀ i x, t i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (t i) x ≠ 0 := by
    rintro (k | i) x hx
    · exact Zd.defFn_regular k x hx
    · exact (hcusp i).2.1 x hx
  have hint : ∀ i x, t i x = 0 → W.model.IsInteriorPoint x := by
    rintro (k | i) x hx
    · apply C.isInteriorPoint_of_mem_actualZeroFace k
      rw [Zd.face_eq k]
      exact hx
    · exact (hcusp i).2.2.1 x hx
  have hsub : ∀ i, {x | t i x ≤ 0} =
      Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore i := by
    rintro (k | i)
    · exact (Zd.domain_eq k).symm
    · exact (hcusp i).2.2.2.1
  have hdisj : Pairwise (Disjoint on fun i => {x | t i x ≤ 0}) := by
    rintro (k | i) (k' | i') hne
    · rw [Function.onFun, hsub, hsub]
      exact C.actualZeroDomain_pairwise_disjoint fun h => hne (congrArg Sum.inl h)
    · rw [Function.onFun, hsub, hsub]
      exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm
    · rw [Function.onFun, hsub, hsub]
      exact C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k'
    · rw [Function.onFun, hsub, hsub]
      exact hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)
  have hM : C.toChain.zeroDomainCuspCoreInteriorComplement = (interior (⋃ i, {x | t i x ≤ 0}))ᶜ := by
    rw [iUnion_congr hsub, iUnion_sum]
    rfl
  obtain ⟨cs, h1, h2, h3, h4⟩ := isManifold_compl_interior_union hsm hreg hint hdisj hM
  refine ⟨cs, ?_⟩
  let _ := cs
  refine ⟨h1, h2, h3, fun x => ?_,
    isCompact_iff_compactSpace.mp C.toChain.isClosed_M₁.isCompact⟩
  have hnb : ¬ W.model.IsBoundaryPoint x.1 := fun hb => by
    have hbuf := C.toChain.M₁_subset_buffer (⋃ k, C.toChain.actualZeroDomain k) x.2
    have hdist : distanceToBoundary W g x.1 = 0 := by
      refine le_antisymm ?_ bot_le
      calc distanceToBoundary W g x.1
          ≤ riemannianEDistOf g x.1 ((⟨x.1, hb⟩ : W.model.boundary W.Carrier) : W.Carrier) :=
            iInf_le (fun q : W.model.boundary W.Carrier => riemannianEDistOf g x.1 q)
              ⟨x.1, hb⟩
        _ = 0 := riemannianEDistOf_self _ _
    have h35 : ENNReal.ofReal 35 ≤ distanceToBoundary W g x.1 := hbuf
    rw [hdist] at h35
    have : (35 : ℝ) ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h35 bot_le)
    linarith
  rw [h4 x]
  constructor
  · rintro (hb | ⟨i, hi⟩)
    · exact absurd hb hnb
    · rcases i with k | i
      · refine Or.inl (mem_iUnion.mpr ⟨k, ?_⟩)
        rw [Zd.face_eq k]
        exact hi
      · refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
        rw [← (hcusp i).2.2.2.2]
        exact hi
  · rintro (hx | hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      rw [Zd.face_eq k] at hk
      exact Or.inr ⟨Sum.inl k, hk⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [← (hcusp i).2.2.2.2] at hi
      exact Or.inr ⟨Sum.inr i, hi⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end SublevelSetManifoldBody

section WholeFibreCollarCertificateBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Fibres

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem isPreconnected_slim_fibre (WF : BoundarySmoothWholeFiberSpec C Bs) {y : _}
    (hy : y ∈ Bs.base 2) : IsPreconnected (Bs.fibre 2 y) := by
  rw [isPreconnected_iff_preconnectedSpace]
  rcases WF.slim_fibre y hy with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : PreconnectedSpace (Metric.sphere (0 : E3) 1) := by
      rw [← isPreconnected_iff_preconnectedSpace]
      refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (by norm_num : 1 < 3)
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  · exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

theorem isPreconnected_circle_fibre (WF : BoundarySmoothWholeFiberSpec C Bs) {y : _}
    (hy : y ∈ Bs.base 0) : IsPreconnected (Bs.fibre 0 y) := by
  obtain ⟨e⟩ := WF.circle_fibre y hy
  exact DifferentialGeometry.Topology.isPreconnected_of_homeomorph e

theorem isPreconnected_fibre_of_sourceBufferedFive (WF : BoundarySmoothWholeFiberSpec C Bs) {st : Fin 3}
    (hst : st ≠ 1) {y : _} (hy : y ∈ Bs.base st) : IsPreconnected (Bs.fibre st y) := by
  fin_cases st
  · exact isPreconnected_circle_fibre WF hy
  · exact absurd rfl hst
  · exact isPreconnected_slim_fibre WF hy

end Fibres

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

theorem saturated_frontier_fibre_subset {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
      C.toChain.stageMap st q = C.toChain.stageMap st p →
      p ∉ interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) →
      q ∉ interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  let P : S.ZeroIdx ⊕ Fin S.boundaryCollar.cusp.count → Set W.Carrier :=
    Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore
  have hcl : ∀ j, IsClosed (P j) := by
    rintro (k | i)
    · change IsClosed (C.toChain.actualZeroDomain k)
      rw [Zd.domain_eq k]
      exact isClosed_le (Zd.defFn_smooth k).continuous continuous_const
    · exact (hcomp i).compact_core.isClosed
  have hdisj : Pairwise (Disjoint on P) := by
    rintro (k | i) (k' | i') hne
    · exact C.actualZeroDomain_pairwise_disjoint (fun h => hne (congrArg Sum.inl h))
    · exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i' k).symm
    · exact C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ i k'
    · exact hspec.pairwise_disjoint i i' (fun h => hne (congrArg Sum.inr h))
  have hA : (⋃ j, P j) = (⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores :=
    Set.iUnion_sum
  have hfr : frontier ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) ⊆
      ⋃ j, frontier (P j) := hA ▸ DifferentialGeometry.Topology.frontier_iUnion_subset_of_finite P
  have hFA : Disjoint (⋃ j, frontier (P j))
      (interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores)) :=
    hA ▸ DifferentialGeometry.Topology.disjoint_iUnion_frontier_interior P hcl hdisj
  intro st hst p hp q hq hpq hpA hqI
  have hy : C.toChain.stageMap st p ∈ Bs.base st := Bs.image_eq st ▸ mem_image_of_mem _ hp
  have hZ := isPreconnected_fibre_of_sourceBufferedFive WF hst hy
  have hZF : ¬ (Bs.fibre st (C.toChain.stageMap st p) ∩
      (⋃ j, frontier (P j))).Nonempty := by
    rintro ⟨r, ⟨hrX, hr⟩, hrF⟩
    have hqF : q ∈ ⋃ j, frontier (P j) := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hrF
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rcases j with k | i
      · change q ∈ frontier (C.toChain.actualZeroDomain k)
        change r ∈ frontier (C.toChain.actualZeroDomain k) at hj
        rw [Zd.frontier_eq k] at hj ⊢
        exact C.toChain.zeroFace_saturated (zeroTag_mem_stageTags S st k) hj (hpq.trans hr.symm)
      · change q ∈ frontier (C.toChain.cuspCore i)
        change r ∈ frontier (C.toChain.cuspCore i) at hj
        have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
          (hcomp i).relative_frontier_eq
        rw [hf] at hj ⊢
        exact C.toChain.cuspFront_saturated st i hj (hpq.trans hr.symm)
    exact Set.disjoint_left.mp hFA hqF hqI
  have hdisj : Disjoint (Bs.fibre st (C.toChain.stageMap st p))
      (frontier ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores)) := by
    rw [Set.disjoint_left]
    intro x hxZ hxfr
    exact hZF ⟨x, hxZ, hfr hxfr⟩
  exact hpA (DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
    hZ hdisj ⟨q, ⟨hq, hpq⟩, hqI⟩ ⟨hp, rfl⟩)

theorem stageMap_saturated_on_of_defining {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.toChain.stageMap st ⁻¹' (C.toChain.stageMap st '' (C.toChain.zeroDomainCuspCoreInteriorComplement ∩
        Bs.source st)) := by
  intro st hst
  ext q
  constructor
  · rintro ⟨hqM, hqX⟩
    exact ⟨hqX, q, ⟨hqM, hqX⟩, rfl⟩
  · rintro ⟨hqX, p, ⟨hpM, hpX⟩, hpq⟩
    exact ⟨C.saturated_frontier_fibre_subset WF Zd hrd hrd4 hrdc hprem hθ st hst p hpX q hqX hpq.symm
      hpM, hqX⟩

theorem stageMap_saturated_on {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ st : Fin 3, st ≠ 1 → C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.toChain.stageMap st ⁻¹' (C.toChain.stageMap st '' (C.toChain.zeroDomainCuspCoreInteriorComplement ∩
        Bs.source st)) := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact C.stageMap_saturated_on_of_defining WF Zd hrd hrd4 hrdc hprem hθ

theorem source_inter_preimage_slimBaseDomain_eq {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' Bs.slimBaseDomain =
      C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 :=
  (C.stageMap_saturated_on WF hεr hrd hrd4 hrdc hprem hθ 2 (by decide)).symm

theorem exists_isOpen_inter_image_eq_singleton {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {Fd : W.Carrier → ℝ}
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
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) hFd hfib hsat hpX rfl hreg
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin]) hFd hfib
      hsat hpX rfl hreg

theorem cuspFront_eq_fibre_of_nonempty_inter_source {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y := by
  rintro i ⟨p, hp, hpX⟩
  obtain ⟨hsm, hfeq, hreg⟩ := C.cuspFront_level_data hrd hrd4 hrdc hprem hθ i
  have hSX : C.toChain.cuspFront i ∩ Bs.source 2 = Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹'
      (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2)) := by
    ext q
    constructor
    · rintro ⟨hq, hqX⟩
      exact ⟨hqX, q, ⟨hq, hqX⟩, rfl⟩
    · rintro ⟨hqX, p', ⟨hp', hpX'⟩, hpq⟩
      exact ⟨C.toChain.cuspFront_saturated 2 i hp' hpq.symm, hqX⟩
  have hfibsub := C.cuspFront_fibre_subset_direct (Bs := Bs) i hp
  obtain ⟨O, hO, hOD⟩ := C.exists_isOpen_inter_image_eq_singleton WF hsm hpX (cc := 40)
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
    (C.isPreconnected_cuspFront hrd hrd4 hrdc hprem hθ i) hSX ⟨O, hO, hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX)) isCompact_singleton)
    ⟨p, hpX, rfl⟩

section

variable {Bs : Bases C.toChain}

theorem cuspFront_image_eq_singleton (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hne : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y ∈ Bs.base 2,
      C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2) = {y} := by
  obtain ⟨y, hy, hfib⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hne
  refine ⟨y, hy, ?_⟩
  obtain ⟨p, hp, hpX⟩ := hne
  have hpy : C.toChain.stageMap 2 p = y := by
    have hp' : p ∈ Bs.fibre 2 y := hfib ▸ hp
    exact hp'.2
  ext z
  constructor
  · rintro ⟨q, ⟨hq, hqX⟩, rfl⟩
    have hq' : q ∈ Bs.fibre 2 y := hfib ▸ hq
    exact hq'.2
  · intro hz
    rw [mem_singleton_iff] at hz
    exact ⟨p, ⟨hp, hpX⟩, hpy.trans hz.symm⟩

end

theorem relFrontier_slimBaseDomain_subset_stageMap_frontier {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Bs.slimBaseDomain \ relInterior (Bs.base 2) Bs.slimBaseDomain ⊆
      C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact relFrontier_image_subset (Bs.continuousOn_stageMap 2) (Bs.image_eq 2)
    (Bs.proper 2) C.toChain.isClosed_M₁ fun p hp q hq hpq hpM =>
    C.saturated_frontier_fibre_subset WF Zd hrd hrd4 hrdc hprem hθ 2 (by decide) p hp q hq hpq hpM

theorem boundary_collar_certificate {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ i : Fin S.boundaryCollar.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.block i) ∧
        (∀ x, (S.boundaryCollar.block i x).1 = S.boundaryCollar.height i x * (S.boundaryCollar.block i x).2 ∧
          (S.boundaryCollar.block i x).2 = S.boundaryCollar.cutoff i x) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) =
            boundaryProfile (S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p))) ∧
        (∀ x, S.boundaryCollar.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S.boundaryCollar.block i x ≠ 0 → 20 < S.boundaryCollar.height i x ∧ S.boundaryCollar.height i x < 90) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
            S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) = 1) ∧
        tsupport (S.boundaryCollar.block i) ⊆ (S.boundaryCollar.cusp.collar i).toFun ''
          {p : CuspHalfSpace | 20 - cuspTolerance (β 1) βd εN ≤ p.2.val 0 ∧
            p.2.val 0 ≤ 90 + cuspTolerance (β 1) βd εN}) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v))) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall :=
  ⟨fun i => collar_block S.boundaryCollar i,
    ⟨C.stage_smooth, C.stage_error_lt, C.stage_derivative_lt,
      WF.circle_fibre, WF.slim_fibre, WF.edge_fibre⟩,
    ⟨C.on_boundary_chain hrd hprem, C.derivative_on_boundary_chain⟩,
    C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ⟩

end BoundaryStageChainWithBounds

theorem exists_boundary_collar_certificate
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj))
    (hA4 : ∀ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs ∧
    ((∀ i : Fin S.boundaryCollar.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.block i) ∧
        (∀ x, (S.boundaryCollar.block i x).1 = S.boundaryCollar.height i x * (S.boundaryCollar.block i x).2 ∧
          (S.boundaryCollar.block i x).2 = S.boundaryCollar.cutoff i x) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) =
            boundaryProfile (S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p))) ∧
        (∀ x, S.boundaryCollar.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S.boundaryCollar.block i x ≠ 0 → 20 < S.boundaryCollar.height i x ∧ S.boundaryCollar.height i x < 90) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
            S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) = 1) ∧
        tsupport (S.boundaryCollar.block i) ⊆ (S.boundaryCollar.cusp.collar i).toFun ''
          {p : CuspHalfSpace | 20 - cuspTolerance (β 1) βd εN ≤ p.2.val 0 ∧
            p.2.val 0 ≤ 90 + cuspTolerance (β 1) βd εN}) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v))) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall ) := by
  obtain ⟨C⟩ := h
  obtain ⟨Bs, WF⟩ := hA4 C
  exact ⟨C, Bs, WF, C.boundary_collar_certificate WF hrd hrd4 hrdc hprem hθ⟩

end DifferentialGeometry.Geometry.Collapse
end WholeFibreCollarCertificateBody

section ZeroDomainFrontierBody

set_option autoImplicit false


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

theorem frontier_M₁_eq_zeroFaces_union_cuspFronts (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact C.frontier_M₁_of_defining Zd hrd hrd4 hrdc hprem hθ

theorem zeroDefining_domain_frontier (hεr : εr < 1 / 2) :
    ∃ F : S.ZeroIdx → W.Carrier → ℝ, (∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (F k)) ∧
      (∀ k, C.toChain.actualZeroDomain k = {p | F k p ≤ 0}) ∧
      ∀ k, frontier (C.toChain.actualZeroDomain k) = {p | F k p = 0} := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact ⟨Zd.defFn, Zd.defFn_smooth, Zd.domain_eq, fun k => (Zd.frontier_eq k).trans (Zd.face_eq k)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end ZeroDomainFrontierBody
