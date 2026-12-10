module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerDiskPlane
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerIndependence
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.VerticalLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHorizontalFace
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceZeroDomains
public import DifferentialGeometry.Topology.Manifold.SimultaneousIncrease

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

theorem surjective_zeroDefFn_height_of_plane {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) (k : S.ZeroIdx) {p : W.Carrier}
    (hp : p ∈ Bs.edgeParent) (hT : C.toChain.heightRatio p = 4 * Δ)
    (hpk : p ∈ C.toChain.actualZeroFace k)
    (P : Submodule ℝ (TangentSpace W.model p)) (hP : Module.finrank ℝ P = 2)
    (hFP : ∀ w ∈ P, mvfderiv W.model (Z.defFn k) p w = 0)
    (hfP : ∀ w ∈ P, mvfderiv W.model (C.toChain.stageMap 1) p w = 0) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  have h0 : Z.defFn k p = 0 := by
    rw [Z.face_eq k] at hpk
    exact hpk
  have hFn : mvfderiv W.model (Z.defFn k) p ≠ 0 := by
    intro h
    apply Z.defFn_regular k p h0
    ext v
    have h1 := congrArg (fun L => L v) h
    exact h1
  exact C.surjective_faceFun_height_of_plane hp hT (Z.defFn k) hFn P hP hFP hfP

theorem surjective_zeroDefFn_height_of_disk {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (k : S.ZeroIdx) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * Δ)
    (hdisk : Bs.fibre 1 (C.toChain.stageMap 1 p) ⊆ C.toChain.actualZeroFace k) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  obtain ⟨P, hP, hfP, hGP⟩ := C.exists_edgeDiskPlane WF hp
  have hzero : ∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p), Z.defFn k q = 0 := fun q hq => by
    have h := hdisk hq
    rw [Z.face_eq k] at h
    exact h
  have hpk : p ∈ C.toChain.actualZeroFace k := hdisk ⟨hp, rfl⟩
  have hFP := hGP (Z.defFn k) ((Z.defFn_smooth k p).mdifferentiableAt (by simp))
    fun q hq => by rw [hzero q hq, hzero p ⟨hp, rfl⟩]
  exact C.surjective_zeroDefFn_height_of_plane Z k (Bs.source_one_subset_edgeParent hp)
    hT hpk P hP hFP hfP

theorem edgeDisk_subset_edgeFace {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) {ℓ : Kc.EdgeFaceLabel} {p : W.Carrier}
    (hpX : p ∈ Bs.source 1) (hpM : p ∈ Kc.M₂) (hpℓ : p ∈ Kc.edgeFaceSet ℓ) :
    Bs.fibre 1 (C.toChain.stageMap 1 p) ⊆ Kc.edgeFaceSet ℓ := by
  have hpH : p ∈ Kc.horizontalFace :=
    ⟨C.edgeFaceSet_inter_M₂_subset_frontier Z hrd hrd4 hrdc hprem hθ Kc ℓ hpM hpℓ, hpX⟩
  intro q hq
  have hqH := C.horizontalFace_saturated Z hrd hrd4 hrdc hprem hθ Kc er p hpH q hq
  rw [C.horizontalFace_eq_labelled Z hrd hrd4 hrdc hprem hθ Kc er] at hqH
  obtain ⟨⟨hqM, hqX⟩, ℓ', hℓ'⟩ := hqH
  have hqf : C.toChain.stageMap 1 q = C.toChain.stageMap 1 p := hq.2
  have hpℓ' : p ∈ Kc.edgeFaceSet ℓ' := er.face_label ℓ' p ⟨hpM, hpX⟩ (by rw [← hqf]; exact hℓ')
  have hℓℓ' : ℓ' = ℓ := by
    by_contra hne
    exact Set.disjoint_left.mp (C.edgeFaceSet_disjoint_inter_M₂ Z hrd hrd4 hrdc hprem hθ Kc
      ℓ' ℓ hne) ⟨hpℓ', hpM⟩ ⟨hpℓ, hpM⟩
  rw [← hℓℓ']
  exact er.face_label ℓ' q ⟨hqM, hqX⟩ hℓ'

theorem surjective_zeroDefFn_height_at_corner {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (k : S.ZeroIdx) {p : W.Carrier}
    (hpX : p ∈ Bs.source 1) (hpM : p ∈ Kc.M₂) (hpk : p ∈ C.toChain.actualZeroFace k)
    (hT : C.toChain.heightRatio p = 4 * Δ) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) :=
  C.surjective_zeroDefFn_height_of_disk WF Z k hpX hT
    (C.edgeDisk_subset_edgeFace Z hrd hrd4 hrdc hprem hθ Kc er (ℓ := Sum.inl k) hpX hpM hpk)

theorem remainder_inter_eq_corner {C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj}
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (k : S.ZeroIdx) {U : Set W.Carrier}
    (hU : IsOpen U) (hUP : U ⊆ Bs.edgeParent) (hUS : Disjoint U Kc.piece)
    (hUM : C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U) {p : W.Carrier}
    (hpX : p ∈ Bs.source 0) (hpU : p ∈ U) :
    p ∈ Kc.remainder ↔ 0 ≤ Z.defFn k p ∧ 4 * Δ ≤ C.toChain.heightRatio p := by
  have hTc : Continuous C.toChain.heightRatio := (C.heightRatio_contMDiff).continuous
  have hgc : Continuous (Z.defFn k) := (Z.defFn_smooth k).continuous
  have hM₂ : ∀ q ∈ U, q ∈ Kc.M₂ ↔ 0 ≤ Z.defFn k q := by
    intro q hq
    constructor
    · intro hqM
      exact (hUM.subset ⟨hqM.1, hq⟩).1
    · intro h0
      refine ⟨(hUM.symm.subset ⟨h0, hq⟩).1, fun hrel => ?_⟩
      exact Set.disjoint_left.mp hUS hq (relInterior_subset_right _ _ hrel)
  have hPe : ∀ q, q ∈ Kc.edgePiece → C.toChain.heightRatio q ≤ 4 * Δ := fun q hq => by
    have hqX := hq.2
    rw [Bs.parent.edgeParent_cut] at hqX
    exact hqX.2
  constructor
  · intro hpR
    refine ⟨(hM₂ p hpU).mp hpR.1, ?_⟩
    by_contra hge
    have hlt : C.toChain.heightRatio p < 4 * Δ := lt_of_not_ge hge
    apply hpR.2
    refine mem_relInterior_iff.mpr ⟨hpR.1, U ∩ {q | C.toChain.heightRatio q < 4 * Δ},
      hU.inter (isOpen_lt hTc continuous_const), ⟨hpU, hlt⟩, fun q ⟨⟨hqU, hqT⟩, hqM⟩ => ⟨hqM, ?_⟩⟩
    rw [Bs.parent.edgeParent_cut]
    exact ⟨hUP hqU, show C.toChain.heightRatio q ≤ 4 * Δ from le_of_lt hqT⟩
  · rintro ⟨h0, hle⟩
    have hpM : p ∈ Kc.M₂ := (hM₂ p hpU).mpr h0
    refine ⟨hpM, fun hrel => ?_⟩
    obtain ⟨-, N, hN, hpN, hNsub⟩ := mem_relInterior_iff.mp hrel
    have hTle : C.toChain.heightRatio p ≤ 4 * Δ := hPe p (hNsub ⟨hpN, hpM⟩)
    have hTeq : C.toChain.heightRatio p = 4 * Δ := le_antisymm hTle hle
    have hint : W.model.IsInteriorPoint p :=
      (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
        (not_isBoundaryPoint_of_mem_source WF hpX)
    rcases eq_or_lt_of_le h0 with hg0 | hgpos
    · have hpk : p ∈ C.toChain.actualZeroFace k := by
        rw [Z.face_eq k]
        exact hg0.symm
      have hpX₂ : p ∈ Bs.source 1 := by
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hUP hpU, hTle⟩
      have hsurj := C.surjective_zeroDefFn_height_at_corner WF Z hrd hrd4 hrdc hprem hθ Kc er k
        hpX₂ hpM hpk hTeq
      obtain ⟨q, ⟨hqN, hqU⟩, hgq, hTq⟩ := exists_escape_of_surjective hint
        ((Z.defFn_smooth k p).mdifferentiableAt (by simp))
        ((C.heightRatio_contMDiff p).mdifferentiableAt (by simp)) hsurj
        (Filter.inter_mem (hN.mem_nhds hpN) (hU.mem_nhds hpU))
      have hqM : q ∈ Kc.M₂ := (hM₂ q hqU).mpr (by linarith)
      have := hPe q (hNsub ⟨hqN, hqM⟩)
      linarith
    · have hmax : IsLocalMax C.toChain.heightRatio p := by
        refine Filter.eventually_of_mem
          ((hN.inter (hU.inter (isOpen_lt continuous_const hgc))).mem_nhds ⟨hpN, hpU, hgpos⟩)
          fun q hq => ?_
        have hqM : q ∈ Kc.M₂ := (hM₂ q hq.2.1).mpr (le_of_lt hq.2.2)
        exact (hPe q (hNsub ⟨hq.1, hqM⟩)).trans_eq hTeq.symm
      have hreg : mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p ≠ 0 := by
        intro h0'
        apply C.mvfderiv_heightRatio_ne_zero (hUP hpU) hTeq
        ext v
        change mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p v = 0
        rw [h0']
        rfl
      exact not_isBoundaryPoint_of_mem_source WF hpX
        (isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero hmax hreg)

theorem cornerZero_localData {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {k : S.ZeroIdx}
    (hk : Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k) (hV : Bs.fibre 0 y ⊆ Kc.verticalFace) :
    ∃ (U : Set W.Carrier) (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (φ : CircleFaceLabel Kc →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hfibM : Bs.fibre 0 y ⊆ Kc.M₂ := circleFibre_subset_M₂ hsat hy
  obtain ⟨p₀, hp₀⟩ := circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hL : ∀ f ∈ circleLabelsAt Kc y, f = Sum.inl (Sum.inl k) ∨ f = Sum.inr () := by
    intro f hf
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact Or.inl (congrArg Sum.inl (C.horizontalLabel_unique_of_mem_image Z hrd hrd4 hrdc
        hprem hθ Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inl k) hf hk))
    · exact Or.inr rfl
  have hkL : (Sum.inl (Sum.inl k) : CircleFaceLabel Kc) ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr hk
  have hvL : (Sum.inr () : CircleFaceLabel Kc) ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr hV
  obtain ⟨OW, hOW, hfOW, hOWr⟩ := Z.ratio_near k
  obtain ⟨Uk, hUk, hfUk, hUkM⟩ := C.exists_open_M₁_zeroFace Z hrd hrd4 hrdc hprem hθ k
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  obtain ⟨hG1', -, -⟩ := slimCut_faces Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hF4c := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hfS : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.piece := by
    intro q hq hqS
    have hq1 : q ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hk hq⟩)
    exact (hG1.subset ⟨hqS, hfibM hq⟩).2 hq1
  have hfU₂ : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.edgeParent := fun q hq =>
    Bs.source_one_subset_edgeParent (hV hq).1.2
  have hFT : ∀ q ∈ Bs.fibre 0 y, C.toChain.heightRatio q = 4 * Δ := fun q hq => (hV hq).2
  have hdef : ∀ q ∈ Bs.fibre 0 y, Z.defFn k q = 0 := fun q hq => by
    have h := hk hq
    rw [Z.face_eq k] at h
    exact h
  have hratio : ∀ q ∈ OW, zeroRatio S k (C.toChain.stageMap 0 q) = Z.defFn k q :=
    fun q hq => by rw [C.zeroRatio_comp]; exact (hOWr q hq).2.symm
  have hcomp : ∀ z, 4 * Δ - circleHeight S (C.toChain.stageMap 0 z) =
      4 * Δ - C.toChain.heightRatio z := fun z => by rw [C.circleHeight_comp]
  set U : Set W.Carrier := OW ∩ Uk ∩ Kc.pieceᶜ ∩ Bs.edgeParent with hUdef
  have hUo : IsOpen U :=
    ((hOW.inter hUk).inter hSc.isOpen_compl).inter Bs.parent.isOpen_edgeParent
  have hUM : C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U := by
    ext q
    constructor
    · rintro ⟨hqM, hqU⟩
      exact ⟨(hUkM.subset ⟨hqM, hqU.1.1.2⟩).1, hqU⟩
    · rintro ⟨hq0, hqU⟩
      exact ⟨(hUkM.symm.subset ⟨hq0, hqU.1.1.2⟩).1, hqU⟩
  have hdesc : ∀ q ∈ Bs.source 0, q ∈ U →
      (q ∈ Kc.remainder ↔ 0 ≤ Z.defFn k q ∧ 4 * Δ ≤ C.toChain.heightRatio q) :=
    fun q hqX hqU => remainder_inter_eq_corner WF Z hrd hrd4 hrdc hprem hθ Kc er k hUo
      (fun x hx => hx.2) (Set.disjoint_left.mpr fun x hx => hx.1.2) hUM hqX hqU
  let φ : CircleFaceLabel Kc → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ :=
    fun f => Sum.elim (fun _ x => -zeroRatio S k x) (fun _ x => 4 * Δ - circleHeight S x) f
  refine ⟨U, {x | blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k)) x ≠ 0} ∩ {x | S.scaleMarker x ≠ 0}, φ, hUo,
    fun q hq => ⟨⟨⟨hfOW (hk hq), hfUk (hk hq)⟩, hfS q hq⟩, hfU₂ q hq⟩,
    (isOpen_ne_fun (blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k))).continuous continuous_const).inter
      (isOpen_ne_fun S.scaleMarker.continuous continuous_const), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k)) y ≠ 0
    intro h0
    rw [← hp₀y, C.blockMarker_comp] at h0
    have hr := (hOWr p₀ (hfOW (hk hp₀))).2
    rw [hdef p₀ hp₀, h0, div_zero] at hr
    norm_num at hr
  · change S.scaleMarker y ≠ 0
    rw [← hp₀y, C.toChain.stageMap_zero_eq_E]
    exact (C.scale_pos p₀).2.2.ne'
  · intro f hf
    rcases hL f hf with rfl | rfl
    · refine ⟨((contDiffOn_zeroRatio S k).neg).mono inter_subset_left, ?_⟩
      change -zeroRatio S k y = 0
      rw [← hp₀y, hratio p₀ (hfOW (hk hp₀)), hdef p₀ hp₀, neg_zero]
    · refine ⟨(contDiffOn_const.sub contDiffOn_circleHeight).mono inter_subset_right, ?_⟩
      change 4 * Δ - circleHeight S y = 0
      rw [← hp₀y, hcomp, hFT p₀ hp₀, sub_self]
  · rintro q ⟨hqX, hqU⟩
    rw [hdesc q hqX hqU]
    have hqOW : q ∈ OW := hqU.1.1.1
    constructor
    · rintro ⟨h0, hT⟩ f hf
      rcases hL f hf with rfl | rfl
      · change -zeroRatio S k (C.toChain.stageMap 0 q) ≤ 0
        rw [hratio q hqOW]
        linarith
      · change 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) ≤ 0
        rw [hcomp]
        linarith
    · intro h
      have h1 : -zeroRatio S k (C.toChain.stageMap 0 q) ≤ 0 := h _ hkL
      have h2 : 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) ≤ 0 := h _ hvL
      rw [hratio q hqOW] at h1
      rw [hcomp] at h2
      exact ⟨by linarith, by linarith⟩
  · rintro f hf q ⟨hqR, hqU⟩
    rcases hL f hf with rfl | rfl
    · change q ∈ C.toChain.actualZeroFace k ↔
        -zeroRatio S k (C.toChain.stageMap 0 q) = 0
      rw [Z.face_eq k, hratio q hqU.1.1.1, neg_eq_zero]
      rfl
    · change q ∈ Kc.verticalFace ↔ 4 * Δ - circleHeight S (C.toChain.stageMap 0 q) = 0
      rw [hcomp, sub_eq_zero]
      constructor
      · intro hqV
        exact hqV.2.symm
      · intro hT
        refine ⟨⟨hqR.1, ?_⟩, hT.symm⟩
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hqU.2, le_of_eq hT.symm⟩
  · intro q hq
    have hqX₂ : q ∈ Bs.source 1 := (hV hq).1.2
    have hsurj := C.surjective_zeroDefFn_height_at_corner WF Z hrd hrd4 hrdc hprem hθ Kc er k
      hqX₂ (hfibM hq) (hk hq) (hFT q hq)
    have hqOW : q ∈ OW := hfOW (hk hq)
    have heq : (fun z => -zeroRatio S k (C.toChain.stageMap 0 z)) =ᶠ[𝓝 q]
        fun z => -Z.defFn k z :=
      Filter.eventually_of_mem (hOW.mem_nhds hqOW) fun z hz => by
        change -zeroRatio S k (C.toChain.stageMap 0 z) = -Z.defFn k z
        rw [hratio z hz]
    have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio q :=
      (C.heightRatio_contMDiff q).mdifferentiableAt (by simp)
    have hd1 : ∀ v, mvfderiv W.model (fun z => -zeroRatio S k (C.toChain.stageMap 0 z)) q v =
        -mvfderiv W.model (Z.defFn k) q v := by
      intro v
      change mfderiv W.model 𝓘(ℝ, ℝ) (fun z => -zeroRatio S k (C.toChain.stageMap 0 z)) q v =
        -(mfderiv W.model 𝓘(ℝ, ℝ) (Z.defFn k) q v)
      rw [heq.mfderiv_eq, show (fun z => -Z.defFn k z) = -Z.defFn k from rfl, mfderiv_neg]
      rfl
    have hd2 : ∀ v, mvfderiv W.model
        (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) q v =
        -mvfderiv W.model C.toChain.heightRatio q v := by
      intro v
      rw [show (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) =
          (fun _ => 4 * Δ) - C.toChain.heightRatio from funext hcomp,
        mvfderiv_sub mdifferentiableAt_const hTd, mvfderiv_const, zero_sub]
      rfl
    intro wv
    obtain ⟨v, hv⟩ := hsurj (-wv ⟨_, hkL⟩, -wv ⟨_, hvL⟩)
    have hv1 : mvfderiv W.model (Z.defFn k) q v = -wv ⟨_, hkL⟩ := congrArg Prod.fst hv
    have hv2 : mvfderiv W.model C.toChain.heightRatio q v = -wv ⟨_, hvL⟩ := congrArg Prod.snd hv
    refine ⟨v, funext fun f => ?_⟩
    obtain ⟨f, hf⟩ := f
    rcases hL f hf with rfl | rfl
    · change mvfderiv W.model (fun z => -zeroRatio S k (C.toChain.stageMap 0 z)) q v = _
      rw [hd1, hv1, neg_neg]
    · change mvfderiv W.model
        (fun z => 4 * Δ - circleHeight S (C.toChain.stageMap 0 z)) q v = _
      rw [hd2, hv2, neg_neg]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse


namespace DifferentialGeometry.Geometry.Collapse

namespace BoundaryCircle

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F} {D : BoundaryStage.AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)



theorem edgeDisk_subset_edgeFace
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (er : BoundaryStage.RelativeEdgeRestriction Kc) {ℓ : Kc.EdgeFaceLabel} {p : W.Carrier}
    (hpX : p ∈ Bs.source 1) (hpM : p ∈ Kc.M₂) (hpℓ : p ∈ Kc.edgeFaceSet ℓ) :
    Bs.fibre 1 (C.toChain.stageMap 1 p) ⊆ Kc.edgeFaceSet ℓ := by
  have hpH : p ∈ Kc.horizontalFace :=
    ⟨BoundaryStage.edgeFaceSet_inter_M₂_subset_frontier C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ hpM hpℓ, hpX⟩
  intro q hq
  have hqH := BoundaryStage.horizontalFace_saturated C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc er p hpH q hq
  rw [BoundaryStage.horizontalFace_eq_labelled C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc er] at hqH
  obtain ⟨⟨hqM, hqX⟩, ℓ', hℓ'⟩ := hqH
  have hqf : C.toChain.stageMap 1 q = C.toChain.stageMap 1 p := hq.2
  have hpℓ' : p ∈ Kc.edgeFaceSet ℓ' := er.face_label ℓ' p ⟨hpM, hpX⟩ (by rw [← hqf]; exact hℓ')
  have hℓℓ' : ℓ' = ℓ := by
    by_contra hne
    exact Set.disjoint_left.mp (BoundaryStage.edgeFaceSet_disjoint_inter_M₂ C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc
      ℓ' ℓ hne) ⟨hpℓ', hpM⟩ ⟨hpℓ, hpM⟩
  rw [← hℓℓ']
  exact er.face_label ℓ' q ⟨hqM, hqX⟩ hℓ'

theorem surjective_zeroDefFn_height_at_corner
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (er : BoundaryStage.RelativeEdgeRestriction Kc) (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {p : W.Carrier}
    (hpX : p ∈ Bs.source 1) (hpM : p ∈ Kc.M₂) (hpk : p ∈ C.toChain.actualZeroFace k)
    (hT : C.toChain.heightRatio p = 4 * Δ) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) :=
  BoundaryStage.surjective_zeroDefFn_height_of_disk C WF Z k hpX hT
    (edgeDisk_subset_edgeFace C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc er (ℓ := Sum.inl k) hpX hpM hpk)

theorem remainder_inter_eq_corner
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (h1 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (er : BoundaryStage.RelativeEdgeRestriction Kc) (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {U : Set W.Carrier}
    (hU : IsOpen U) (hUP : U ⊆ Bs.edgeParent) (hUS : Disjoint U Kc.piece)
    (hUM : C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U) {p : W.Carrier}
    (hpX : p ∈ Bs.source 0) (hpU : p ∈ U) :
    p ∈ Kc.remainder ↔ 0 ≤ Z.defFn k p ∧ 4 * Δ ≤ C.toChain.heightRatio p := by
  have hTc : Continuous C.toChain.heightRatio := (C.heightRatio_contMDiff hmap hcore h1 h2 htr hztm).continuous
  have hgc : Continuous (Z.defFn k) := (Z.defFn_smooth k).continuous
  have hM₂ : ∀ q ∈ U, q ∈ Kc.M₂ ↔ 0 ≤ Z.defFn k q := by
    intro q hq
    constructor
    · intro hqM
      exact (hUM.subset ⟨hqM.1, hq⟩).1
    · intro h0
      refine ⟨(hUM.symm.subset ⟨h0, hq⟩).1, fun hrel => ?_⟩
      exact Set.disjoint_left.mp hUS hq (relInterior_subset_right _ _ hrel)
  have hPe : ∀ q, q ∈ Kc.edgePiece → C.toChain.heightRatio q ≤ 4 * Δ := fun q hq => by
    have hqX := hq.2
    rw [Bs.parent.edgeParent_cut] at hqX
    exact hqX.2
  constructor
  · intro hpR
    refine ⟨(hM₂ p hpU).mp hpR.1, ?_⟩
    by_contra hge
    have hlt : C.toChain.heightRatio p < 4 * Δ := lt_of_not_ge hge
    apply hpR.2
    refine mem_relInterior_iff.mpr ⟨hpR.1, U ∩ {q | C.toChain.heightRatio q < 4 * Δ},
      hU.inter (isOpen_lt hTc continuous_const), ⟨hpU, hlt⟩, fun q ⟨⟨hqU, hqT⟩, hqM⟩ => ⟨hqM, ?_⟩⟩
    rw [Bs.parent.edgeParent_cut]
    exact ⟨hUP hqU, show C.toChain.heightRatio q ≤ 4 * Δ from le_of_lt hqT⟩
  · rintro ⟨h0, hle⟩
    have hpM : p ∈ Kc.M₂ := (hM₂ p hpU).mpr h0
    refine ⟨hpM, fun hrel => ?_⟩
    obtain ⟨-, N, hN, hpN, hNsub⟩ := mem_relInterior_iff.mp hrel
    have hTle : C.toChain.heightRatio p ≤ 4 * Δ := hPe p (hNsub ⟨hpN, hpM⟩)
    have hTeq : C.toChain.heightRatio p = 4 * Δ := le_antisymm hTle hle
    have hint : W.model.IsInteriorPoint p :=
      (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
        (BoundaryStage.not_isBoundaryPoint_of_mem_source WF hpX)
    rcases eq_or_lt_of_le h0 with hg0 | hgpos
    · have hpk : p ∈ C.toChain.actualZeroFace k := by
        rw [Z.face_eq k]
        exact hg0.symm
      have hpX₂ : p ∈ Bs.source 1 := by
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hUP hpU, hTle⟩
      have hsurj := surjective_zeroDefFn_height_at_corner C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm WF Z hrd hrd4 hrdc hprem hθ Kc er k
        hpX₂ hpM hpk hTeq
      obtain ⟨q, ⟨hqN, hqU⟩, hgq, hTq⟩ := exists_escape_of_surjective hint
        ((Z.defFn_smooth k p).mdifferentiableAt (by simp))
        ((C.heightRatio_contMDiff hmap hcore h1 h2 htr hztm p).mdifferentiableAt (by simp)) hsurj
        (Filter.inter_mem (hN.mem_nhds hpN) (hU.mem_nhds hpU))
      have hqM : q ∈ Kc.M₂ := (hM₂ q hqU).mpr (by linarith)
      have := hPe q (hNsub ⟨hqN, hqM⟩)
      linarith
    · have hmax : IsLocalMax C.toChain.heightRatio p := by
        refine Filter.eventually_of_mem
          ((hN.inter (hU.inter (isOpen_lt continuous_const hgc))).mem_nhds ⟨hpN, hpU, hgpos⟩)
          fun q hq => ?_
        have hqM : q ∈ Kc.M₂ := (hM₂ q hq.2.1).mpr (le_of_lt hq.2.2)
        exact (hPe q (hNsub ⟨hq.1, hqM⟩)).trans_eq hTeq.symm
      have hreg : mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p ≠ 0 := by
        intro h0'
        apply BoundaryStage.FacesLabelsLayer.BoundaryStageChainWithBounds.mvfderiv_heightRatio_ne_zero C (hUP hpU) hTeq
        ext v
        change mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p v = 0
        rw [h0']
        rfl
      exact BoundaryStage.not_isBoundaryPoint_of_mem_source WF hpX
        (isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero hmax hreg)

theorem cornerZero_localData
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (h1 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (er : BoundaryStage.RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BA}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)}
    (hk : Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k) (hV : Bs.fibre 0 y ⊆ Kc.verticalFace) :
    ∃ (U : Set W.Carrier) (O : Set BA)
      (φ : BoundaryStage.CircleFaceLabel Kc → BA → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ BoundaryStage.circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ BoundaryStage.circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ BoundaryStage.circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ BoundaryStage.circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : BoundaryStage.circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hfibM : Bs.fibre 0 y ⊆ Kc.M₂ := BoundaryStage.circleFibre_subset_M₂ hsat hy
  obtain ⟨p₀, hp₀⟩ := BoundaryStage.circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hL : ∀ f ∈ BoundaryStage.circleLabelsAt Kc y, f = Sum.inl (Sum.inl k) ∨ f = Sum.inr () := by
    intro f hf
    rw [BoundaryStage.mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact Or.inl (congrArg Sum.inl (BoundaryStage.horizontalLabel_unique_of_mem_image C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc
        hprem hθ Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inl k) hf hk))
    · exact Or.inr rfl
  have hkL : (Sum.inl (Sum.inl k) : BoundaryStage.CircleFaceLabel Kc) ∈ BoundaryStage.circleLabelsAt Kc y :=
    BoundaryStage.mem_circleLabelsAt.mpr hk
  have hvL : (Sum.inr () : BoundaryStage.CircleFaceLabel Kc) ∈ BoundaryStage.circleLabelsAt Kc y :=
    BoundaryStage.mem_circleLabelsAt.mpr hV
  obtain ⟨OW, hOW, hfOW, hOWr⟩ := Z.ratio_near k
  obtain ⟨Uk, hUk, hfUk, hUkM⟩ := BoundaryStage.exists_open_M₁_zeroFace C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ k
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  obtain ⟨hG1', -, -⟩ := BoundaryStage.slimCut_faces (C := C.toChain) Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  have hfS : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.piece := by
    intro q hq hqS
    have hq1 : q ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hk hq⟩)
    exact (hG1.subset ⟨hqS, hfibM hq⟩).2 hq1
  have hfU₂ : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.edgeParent := fun q hq =>
    Bs.source_one_subset_edgeParent (hV hq).1.2
  have hFT : ∀ q ∈ Bs.fibre 0 y, C.toChain.heightRatio q = 4 * Δ := fun q hq => (hV hq).2
  have hdef : ∀ q ∈ Bs.fibre 0 y, Z.defFn k q = 0 := fun q hq => by
    have h := hk hq
    rw [Z.face_eq k] at h
    exact h
  have hratio : ∀ q ∈ OW, BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) = Z.defFn k q :=
    fun q hq => by rw [BoundaryCircle.zeroRatio_comp (C := C) h0]; exact (hOWr q hq).2.symm
  have hcomp : ∀ z, 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 z) =
      4 * Δ - C.toChain.heightRatio z := fun z => by rw [BoundaryCircle.circleHeight_comp (C := C) h0]
  set U : Set W.Carrier := OW ∩ Uk ∩ Kc.pieceᶜ ∩ Bs.edgeParent with hUdef
  have hUo : IsOpen U :=
    ((hOW.inter hUk).inter hSc.isOpen_compl).inter Bs.parent.isOpen_edgeParent
  have hUM : C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U := by
    ext q
    constructor
    · rintro ⟨hqM, hqU⟩
      exact ⟨(hUkM.subset ⟨hqM, hqU.1.1.2⟩).1, hqU⟩
    · rintro ⟨hq0, hqU⟩
      exact ⟨(hUkM.symm.subset ⟨hq0, hqU.1.1.2⟩).1, hqU⟩
  have hdesc : ∀ q ∈ Bs.source 0, q ∈ U →
      (q ∈ Kc.remainder ↔ 0 ≤ Z.defFn k q ∧ 4 * Δ ≤ C.toChain.heightRatio q) :=
    fun q hqX hqU => remainder_inter_eq_corner C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm h1 h2 WF Z hrd hrd4 hrdc hprem hθ Kc er k hUo
      (fun x hx => hx.2) (Set.disjoint_left.mpr fun x hx => hx.1.2) hUM hqX hqU
  let φ : BoundaryStage.CircleFaceLabel Kc → BoundaryAmbient BI (Fin P.cusp.count) → ℝ :=
    fun f => Sum.elim (fun _ x => -BoundaryStage.zeroRatio (P := P) M Bscale F k x) (fun _ x => 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) x) f
  refine ⟨U, {x | blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k)) x ≠ 0} ∩ {x | BoundaryStage.scaleMarker M Bscale F P x ≠ 0}, φ, hUo,
    fun q hq => ⟨⟨⟨hfOW (hk hq), hfUk (hk hq)⟩, hfS q hq⟩, hfU₂ q hq⟩,
    (isOpen_ne_fun (blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k))).continuous continuous_const).inter
      (isOpen_ne_fun (BoundaryStage.scaleMarker M Bscale F P).continuous continuous_const), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k)) y ≠ 0
    intro hz0
    rw [← hp₀y, BoundaryStage.Chain.blockMarker_comp C.toChain h0] at hz0
    have hr := (hOWr p₀ (hfOW (hk hp₀))).2
    rw [hdef p₀ hp₀, hz0, div_zero] at hr
    norm_num at hr
  · change BoundaryStage.scaleMarker M Bscale F P y ≠ 0
    rw [← hp₀y, BoundaryStage.Chain.stageMap_zero_eq_E C.toChain h0]
    exact (BoundaryStage.CuspZeroLayer.BoundaryStageChainWithBounds.scale_pos C hmap hcore h1 h2 p₀).2.2.ne'
  · intro f hf
    rcases hL f hf with rfl | rfl
    · refine ⟨((BoundaryStage.contDiffOn_zeroRatio (P := P) M Bscale F k).neg).mono inter_subset_left, ?_⟩
      change -BoundaryStage.zeroRatio (P := P) M Bscale F k y = 0
      rw [← hp₀y, hratio p₀ (hfOW (hk hp₀)), hdef p₀ hp₀, neg_zero]
    · refine ⟨(contDiffOn_const.sub BoundaryStage.contDiffOn_circleHeight).mono inter_subset_right, ?_⟩
      change 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) y = 0
      rw [← hp₀y, hcomp, hFT p₀ hp₀, sub_self]
  · rintro q ⟨hqX, hqU⟩
    rw [hdesc q hqX hqU]
    have hqOW : q ∈ OW := hqU.1.1.1
    constructor
    · rintro ⟨h0, hT⟩ f hf
      rcases hL f hf with rfl | rfl
      · change -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) ≤ 0
        rw [hratio q hqOW]
        linarith
      · change 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 q) ≤ 0
        rw [hcomp]
        linarith
    · intro h
      have h1 : -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) ≤ 0 := h _ hkL
      have h2 : 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 q) ≤ 0 := h _ hvL
      rw [hratio q hqOW] at h1
      rw [hcomp] at h2
      exact ⟨by linarith, by linarith⟩
  · rintro f hf q ⟨hqR, hqU⟩
    rcases hL f hf with rfl | rfl
    · change q ∈ C.toChain.actualZeroFace k ↔
        -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) = 0
      rw [Z.face_eq k, hratio q hqU.1.1.1, neg_eq_zero]
      rfl
    · change q ∈ Kc.verticalFace ↔ 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 q) = 0
      rw [hcomp, sub_eq_zero]
      constructor
      · intro hqV
        exact hqV.2.symm
      · intro hT
        refine ⟨⟨hqR.1, ?_⟩, hT.symm⟩
        rw [Bs.parent.edgeParent_cut]
        exact ⟨hqU.2, le_of_eq hT.symm⟩
  · intro q hq
    have hqX₂ : q ∈ Bs.source 1 := (hV hq).1.2
    have hsurj := surjective_zeroDefFn_height_at_corner C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm WF Z hrd hrd4 hrdc hprem hθ Kc er k
      hqX₂ (hfibM hq) (hk hq) (hFT q hq)
    have hqOW : q ∈ OW := hfOW (hk hq)
    have heq : (fun z => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 z)) =ᶠ[𝓝 q]
        fun z => -Z.defFn k z :=
      Filter.eventually_of_mem (hOW.mem_nhds hqOW) fun z hz => by
        change -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 z) = -Z.defFn k z
        rw [hratio z hz]
    have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio q :=
      (C.heightRatio_contMDiff hmap hcore h1 h2 htr hztm q).mdifferentiableAt (by simp)
    have hd1 : ∀ v, mvfderiv W.model (fun z => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 z)) q v =
        -mvfderiv W.model (Z.defFn k) q v := by
      intro v
      change mfderiv W.model 𝓘(ℝ, ℝ) (fun z => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 z)) q v =
        -(mfderiv W.model 𝓘(ℝ, ℝ) (Z.defFn k) q v)
      rw [heq.mfderiv_eq, show (fun z => -Z.defFn k z) = -Z.defFn k from rfl, mfderiv_neg]
      rfl
    have hd2 : ∀ v, mvfderiv W.model
        (fun z => 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 z)) q v =
        -mvfderiv W.model C.toChain.heightRatio q v := by
      intro v
      rw [show (fun z => 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 z)) =
          (fun _ => 4 * Δ) - C.toChain.heightRatio from funext hcomp,
        mvfderiv_sub mdifferentiableAt_const hTd, mvfderiv_const, zero_sub]
      rfl
    intro wv
    obtain ⟨v, hv⟩ := hsurj (-wv ⟨_, hkL⟩, -wv ⟨_, hvL⟩)
    have hv1 : mvfderiv W.model (Z.defFn k) q v = -wv ⟨_, hkL⟩ := congrArg Prod.fst hv
    have hv2 : mvfderiv W.model C.toChain.heightRatio q v = -wv ⟨_, hvL⟩ := congrArg Prod.snd hv
    refine ⟨v, funext fun f => ?_⟩
    obtain ⟨f, hf⟩ := f
    rcases hL f hf with rfl | rfl
    · change mvfderiv W.model (fun z => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 z)) q v = _
      rw [hd1, hv1, neg_neg]
    · change mvfderiv W.model
        (fun z => 4 * Δ - circleHeight (P := P) (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 z)) q v = _
      rw [hd2, hv2, neg_neg]



end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse
