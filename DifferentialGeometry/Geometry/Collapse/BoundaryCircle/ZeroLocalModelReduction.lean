module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerReduction
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CuspLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.VerticalLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.ZeroLocalModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport

public section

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



theorem zeroOnly_localData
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
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) {k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)}
    (hk : Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k)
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
  have hL : ∀ f ∈ BoundaryStage.circleLabelsAt Kc y, f = Sum.inl (Sum.inl k) := by
    intro f hf
    rw [BoundaryStage.mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact congrArg Sum.inl (BoundaryStage.horizontalLabel_unique_of_mem_image C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
        Kc hrem hsat hy (ℓ₁ := ℓ) (ℓ₂ := Sum.inl k) hf hk)
    · exact absurd hf hV
  have hkL : (Sum.inl (Sum.inl k) : BoundaryStage.CircleFaceLabel Kc) ∈ BoundaryStage.circleLabelsAt Kc y :=
    BoundaryStage.mem_circleLabelsAt.mpr hk
  obtain ⟨OW, hOW, hfOW, hOWr⟩ := Z.ratio_near k
  obtain ⟨Uk, hUk, hfUk, hUkM⟩ := BoundaryStage.exists_open_M₁_zeroFace C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ k
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  obtain ⟨hG1', -, -⟩ := BoundaryStage.slimCut_faces Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  have hfS : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.piece := by
    intro q hq hqS
    have hq1 : q ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hk hq⟩)
    exact (hG1.subset ⟨hqS, hfibM hq⟩).2 hq1
  have hfP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := by
    intro q hq hqP
    exact hV (BoundaryStage.fibre_subset_verticalFace C h0 hfibM hq (hRP ⟨hqP, hfibR hq⟩))
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hdef : ∀ q ∈ Bs.fibre 0 y, Z.defFn k q = 0 := fun q hq => by
    have h := hk hq
    rw [Z.face_eq k] at h
    exact h
  have hratio : ∀ q ∈ OW, BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) = Z.defFn k q :=
    fun q hq => by rw [BoundaryCircle.zeroRatio_comp (C := C) h0]; exact (hOWr q hq).2.symm
  refine ⟨OW ∩ Uk ∩ Kc.pieceᶜ ∩ Kc.edgePieceᶜ, {x | blockMarkerCLM
      (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k)) x ≠ 0}, fun _ x => -BoundaryStage.zeroRatio (P := P) M Bscale F k x,
    ((hOW.inter hUk).inter hSc.isOpen_compl).inter hPe.isOpen_compl,
    fun q hq => ⟨⟨⟨hfOW (hk hq), hfUk (hk hq)⟩, hfS q hq⟩, hfP q hq⟩,
    isOpen_ne_fun (blockMarkerCLM _).continuous continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · change blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k)) y ≠ 0
    intro hz0
    rw [← hp₀y, BoundaryStage.Chain.blockMarker_comp C.toChain h0] at hz0
    have hr := (hOWr p₀ (hfOW (hk hp₀))).2
    rw [hdef p₀ hp₀, hz0, div_zero] at hr
    norm_num at hr
  · intro f _
    refine ⟨(BoundaryStage.contDiffOn_zeroRatio (P := P) M Bscale F k).neg, ?_⟩
    change -BoundaryStage.zeroRatio (P := P) M Bscale F k y = 0
    rw [← hp₀y, hratio p₀ (hfOW (hk hp₀)), hdef p₀ hp₀, neg_zero]
  · rintro p ⟨hpX, ⟨⟨⟨hpOW, hpUk⟩, hpS⟩, hpP⟩⟩
    have hval : -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 p) ≤ 0 ↔ 0 ≤ Z.defFn k p := by
      rw [hratio p hpOW]
      exact neg_nonpos
    constructor
    · intro hpR f _
      exact hval.mpr (hUkM.subset ⟨hpR.1.1, hpUk⟩).1
    · intro h
      have hpM1 : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := (hUkM.symm.subset ⟨hval.mp (h _ hkL), hpUk⟩).1
      have hpM2 : p ∈ Kc.M₂ := ⟨hpM1, fun hrel => hpS (relInterior_subset_right _ _ hrel)⟩
      exact ⟨hpM2, fun hrel => hpP (relInterior_subset_right _ _ hrel)⟩
  · rintro f hf p ⟨-, ⟨⟨⟨hpOW, -⟩, -⟩, -⟩⟩
    rw [hL f hf]
    change p ∈ C.toChain.actualZeroFace k ↔ -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 p) = 0
    rw [Z.face_eq k, hratio p hpOW, neg_eq_zero]
    rfl
  · intro p hp
    have : Subsingleton (BoundaryStage.circleLabelsAt Kc y) :=
      ⟨fun a b => Subtype.ext ((hL a.1 a.2).trans (hL b.1 b.2).symm)⟩
    have hpOW : p ∈ OW := hfOW (hk hp)
    have heq : (fun q => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q)) =ᶠ[𝓝 p]
        fun q => -Z.defFn k q :=
      Filter.eventually_of_mem (hOW.mem_nhds hpOW) fun q hq => by
        change -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q) = -Z.defFn k q
        rw [hratio q hq]
    have hne : (mvfderiv W.model (fun q => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q)) p :
        TangentSpace W.model p →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h0
      apply Z.defFn_regular k p (hdef p hp)
      ext v
      have h1 := congrArg (fun L => L v) h0
      have h2 : mvfderiv W.model (fun q => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q)) p v =
          mfderiv W.model 𝓘(ℝ, ℝ) (fun q => -Z.defFn k q) p v := by
        change mfderiv W.model 𝓘(ℝ, ℝ) _ p v = _
        rw [heq.mfderiv_eq]
        rfl
      simp only [LinearMap.zero_apply] at h1
      change mvfderiv W.model (fun q => -BoundaryStage.zeroRatio (P := P) M Bscale F k (C.toChain.stageMap 0 q)) p v = 0
        at h1
      rw [h2, show (fun q => -Z.defFn k q) = -Z.defFn k from rfl, mfderiv_neg] at h1
      exact neg_eq_zero.mp h1
    exact surjective_const_of_ne_zero (ι := BoundaryStage.circleLabelsAt Kc y) _ hne




end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse

end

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

theorem circleBaseCorners_of_localDescription_nonZero {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    (hloc : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      (∀ k, Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k → Bs.fibre 0 y ⊆ Kc.verticalFace) →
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
  refine C.circleBaseCorners_of_localDescription WF Z hrd hrd4 hrdc hprem hθ Kc hrem hsat
    fun y hy hyr => ?_
  by_cases hz : ∃ k, Bs.fibre 0 y ⊆ C.toChain.actualZeroFace k ∧
    ¬ Bs.fibre 0 y ⊆ Kc.verticalFace
  · obtain ⟨k, hk, hV⟩ := hz
    exact C.zeroOnly_localData Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hRP hPe hy hk hV
  · exact hloc y hy hyr fun k hk => by
      by_contra hV
      exact hz ⟨k, hk, hV⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
