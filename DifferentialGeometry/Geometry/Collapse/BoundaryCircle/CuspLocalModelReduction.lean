module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CuspLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.VerticalLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.ZeroLocalModelReduction
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacesLabelsLayer

public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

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

theorem circleBaseCorners_of_localDescription_rest {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    (hloc : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      (∀ k, Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k → Bs.fibre 0 y ⊆ Kc.verticalFace) →
      (Bs.fibre 0 y ⊆ Kc.verticalFace → ∃ ℓ, Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ) →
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
            mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v)) :
    CircleBaseCorners Kc := by
  refine C.circleBaseCorners_of_localDescription_nonZero WF Z hrd hrd4 hrdc hprem hθ Kc
    hrem hsat hRP hPe fun y hy hyr hz => ?_
  by_cases hv : Bs.fibre 0 y ⊆ Kc.verticalFace ∧
    ∀ ℓ : Kc.EdgeFaceLabel, ¬ Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ
  · exact C.verticalOnly_localData WF er hsat hy hv.1 hv.2
  · refine hloc y hy hyr hz fun hV => ?_
    by_contra hno
    exact hv ⟨hV, fun ℓ hℓ => hno ⟨ℓ, hℓ⟩⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end

section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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
  {δn : ℝ} {n : ℕ}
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



theorem cuspOnly_localData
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
    {Bs : BoundaryStage.Bases C.toChain}
    (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    {y : BA}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {i : Fin P.cusp.count}
    (hi : Bs.fibre 0 y ⊆ C.toChain.cuspFront i)
    (hV : ¬ Bs.fibre 0 y ⊆ Kc.verticalFace) :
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
  have hfibR : Bs.fibre 0 y ⊆ Kc.remainder := BoundaryStage.circleFibre_subset_remainder hsat hy
  obtain ⟨p₀, hp₀⟩ := BoundaryStage.circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hL : ∀ f ∈ BoundaryStage.circleLabelsAt Kc y, f = Sum.inl (Sum.inr (Sum.inl i)) := by
    intro f hf
    rw [BoundaryStage.mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact congrArg Sum.inl (BoundaryStage.horizontalLabel_unique_of_mem_image C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
        Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inr (Sum.inl i)) hf hi)
    · exact absurd hf hV
  have hiL : (Sum.inl (Sum.inr (Sum.inl i)) : BoundaryStage.CircleFaceLabel Kc) ∈ BoundaryStage.circleLabelsAt Kc y :=
    BoundaryStage.mem_circleLabelsAt.mpr hi
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1
  have hfC : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := (hcomp i).compact_core.isClosed.frontier_subset
    rw [(hcomp i).relative_frontier_eq] at h
    exact h
  let Pk := P.toBoundaryCollar
  have hU₁ : IsOpen (Pk.collarBand i ∩ {x | 37 < Pk.height i x}) :=
    (Pk.isOpen_collarBand i).inter
      (isOpen_lt continuous_const (Pk.contMDiff_height i).continuous)
  have hfU₁ : C.toChain.cuspFront i ⊆ Pk.collarBand i ∩ {x | 37 < Pk.height i x} := by
    intro x hx
    obtain ⟨hsafe, hloc⟩ := hspec.front_localization i x hx
    refine ⟨hsafe.1, ?_⟩
    have h40 := (abs_lt.mp hloc).1
    change 37 < Pk.height i x
    linarith
  have hfU₂ : C.toChain.cuspFront i ⊆
      interior {x | chainBoundaryV C.toChain.E i x = 1} := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (hspec.marker_eq_one_near_front i x hx)
  have h1 : ∀ k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F), IsOpen (C.toChain.actualZeroDomain k)ᶜ := fun k =>
    (Z.isCompact_domain k).isClosed.isOpen_compl
  have h2 : ∀ j : {j : Fin P.cusp.count // j ≠ i}, IsOpen (C.toChain.cuspCore j.1)ᶜ :=
    fun j => (hcomp j.1).compact_core.isClosed.isOpen_compl
  have hU₃ : IsOpen ((⋂ k, (C.toChain.actualZeroDomain k)ᶜ) ∩
      ⋂ j : {j : Fin P.cusp.count // j ≠ i}, (C.toChain.cuspCore j.1)ᶜ) :=
    (isOpen_iInter_of_finite h1).inter (isOpen_iInter_of_finite h2)
  have hfU₃ : C.toChain.cuspFront i ⊆ (⋂ k, (C.toChain.actualZeroDomain k)ᶜ) ∩
      ⋂ j : {j : Fin P.cusp.count // j ≠ i}, (C.toChain.cuspCore j.1)ᶜ := by
    intro x hx
    refine ⟨mem_iInter.mpr fun k hxk => ?_, mem_iInter.mpr fun j hxj => ?_⟩
    · exact Set.disjoint_left.mp (BoundaryStage.cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm hrd hrd4 hrdc hprem hθ
        i k) (hfC hx) hxk
    · exact Set.disjoint_left.mp (hspec.pairwise_disjoint i j.1 (Ne.symm j.2)) (hfC hx) hxj
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  obtain ⟨hG1', -, -⟩ := BoundaryStage.slimCut_faces Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  have hfS : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.piece := by
    intro q hq hqS
    have hq1 : q ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hF4c ▸ Or.inr (mem_iUnion.mpr ⟨i, hi hq⟩)
    exact (hG1.subset ⟨hqS, hfibM hq⟩).2 hq1
  have hfP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := by
    intro q hq hqP
    exact hV (BoundaryStage.fibre_subset_verticalFace C h0 hfibM hq (hRP ⟨hqP, hfibR hq⟩))
  have hcomp' : ∀ z, cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 z) =
      40 * chainBoundaryV C.toChain.E i z - chainBoundaryU C.toChain.E i z :=
    BoundaryCircle.cuspRatio_comp (C := C) h0 i
  set U : Set W.Carrier := Pk.collarBand i ∩ {x | 37 < Pk.height i x} ∩
    interior {x | chainBoundaryV C.toChain.E i x = 1} ∩
    ((⋂ k, (C.toChain.actualZeroDomain k)ᶜ) ∩
      ⋂ j : {j : Fin P.cusp.count // j ≠ i}, (C.toChain.cuspCore j.1)ᶜ) ∩
    Kc.pieceᶜ ∩ Kc.edgePieceᶜ with hUdef
  have hUo : IsOpen U :=
    (((hU₁.inter isOpen_interior).inter hU₃).inter hSc.isOpen_compl).inter hPe.isOpen_compl
  have hUM : C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 40 * chainBoundaryV C.toChain.E i p ≤
      chainBoundaryU C.toChain.E i p} ∩ U := by
    refine BoundaryStage.M₁_inter_open_cusp C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ i hUo ?_ ?_ ?_ ?_
    · intro k
      exact Set.disjoint_left.mpr fun x hx => mem_iInter.mp hx.1.1.2.1 k
    · intro j hji
      exact Set.disjoint_left.mpr fun x hx => mem_iInter.mp hx.1.1.2.2 ⟨j, hji⟩
    · exact Set.disjoint_left.mpr fun x hx =>
        Set.disjoint_left.mp (Pk.collarBand_high_disjoint_cuspNbhd i) hx.1.1.1.1
    · exact fun x hx =>
        interior_subset (s := {x | chainBoundaryV C.toChain.E i x = 1}) hx.1.1.1.2
  refine ⟨U, univ, fun _ x => cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i x, hUo,
    fun q hq => ⟨⟨⟨⟨hfU₁ (hi hq), hfU₂ (hi hq)⟩, hfU₃ (hi hq)⟩, hfS q hq⟩, hfP q hq⟩,
    isOpen_univ, mem_univ y, ?_, ?_, ?_, ?_⟩
  · intro f _
    refine ⟨(BoundaryStage.contDiff_cuspRatio i).contDiffOn, ?_⟩
    change cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i y = 0
    rw [← hp₀y, hcomp']
    have h := (hi hp₀).2
    change chainBoundaryU C.toChain.E i p₀ = 40 * chainBoundaryV C.toChain.E i p₀ at h
    linarith
  · rintro p ⟨hpX, hpU⟩
    have hpS : p ∉ Kc.piece := hpU.1.2
    have hpP : p ∉ Kc.edgePiece := hpU.2
    constructor
    · intro hpR f _
      change cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 p) ≤ 0
      rw [hcomp']
      have h := (hUM.subset ⟨hpR.1.1, hpU⟩).1
      change 40 * chainBoundaryV C.toChain.E i p ≤ chainBoundaryU C.toChain.E i p at h
      linarith
    · intro h
      have h' : cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 p) ≤ 0 := h _ hiL
      rw [hcomp'] at h'
      have hpM1 : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement :=
        (hUM.symm.subset ⟨show 40 * chainBoundaryV C.toChain.E i p ≤
          chainBoundaryU C.toChain.E i p by linarith, hpU⟩).1
      have hpM2 : p ∈ Kc.M₂ := ⟨hpM1, fun hrel => hpS (relInterior_subset_right _ _ hrel)⟩
      exact ⟨hpM2, fun hrel => hpP (relInterior_subset_right _ _ hrel)⟩
  · rintro f hf p ⟨-, hpU⟩
    rw [hL f hf]
    have hv1 : chainBoundaryV C.toChain.E i p = 1 :=
      interior_subset (s := {x | chainBoundaryV C.toChain.E i x = 1}) hpU.1.1.1.2
    change (9 / 10 ≤ chainBoundaryV C.toChain.E i p ∧
        chainBoundaryU C.toChain.E i p = 40 * chainBoundaryV C.toChain.E i p) ↔
      cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 p) = 0
    rw [hcomp', hv1]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨by norm_num, by linarith⟩
  · intro p hp
    have : Subsingleton (BoundaryStage.circleLabelsAt Kc y) :=
      ⟨fun a b => Subtype.ext ((hL a.1 a.2).trans (hL b.1 b.2).symm)⟩
    have hfun : (fun q => cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 q)) =
        -fun z => chainBoundaryU C.toChain.E i z -
          40 * chainBoundaryV C.toChain.E i z := by
      funext z
      rw [hcomp']
      simp only [Pi.neg_apply]
      ring
    have hreg := hspec.defining_differential_ne_zero i p (hi hp)
    have hne : (mvfderiv W.model (fun q => cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 q)) p :
        TangentSpace W.model p →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h0
      apply hreg
      ext v
      have h1 := congrArg (fun L => L v) h0
      simp only [LinearMap.zero_apply] at h1
      change mfderiv W.model 𝓘(ℝ, ℝ) (fun q => cuspRatio (P := P) (M := M) (Bscale := Bscale) (F := F) i (C.toChain.stageMap 0 q)) p v = 0
        at h1
      rw [hfun, mfderiv_neg] at h1
      exact neg_eq_zero.mp h1
    exact surjective_const_of_ne_zero (ι := BoundaryStage.circleLabelsAt Kc y) _ hne




end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse

end

end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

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

theorem circleBaseCorners_of_localDescription_rest2 {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    (hloc : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      (∀ k, Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k → Bs.fibre 0 y ⊆ Kc.verticalFace) →
      (∀ i, Bs.fibre 0 y ⊆ C.toChain.cuspFront i → Bs.fibre 0 y ⊆ Kc.verticalFace) →
      (Bs.fibre 0 y ⊆ Kc.verticalFace → ∃ ℓ, Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ) →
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
            mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v)) :
    CircleBaseCorners Kc := by
  refine C.circleBaseCorners_of_localDescription_rest WF Z hrd hrd4 hrdc hprem hθ Kc er
    hrem hsat hRP hPe fun y hy hyr hz hv => ?_
  by_cases hc : ∃ i, Bs.fibre 0 y ⊆ C.toChain.cuspFront i ∧
    ¬ Bs.fibre 0 y ⊆ Kc.verticalFace
  · obtain ⟨i, hi, hV⟩ := hc
    exact C.cuspOnly_localData Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hRP hPe hy hi hV
  · refine hloc y hy hyr hz (fun i hi => ?_) hv
    by_contra hV
    exact hc ⟨i, hi, hV⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end

