module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.BaseFaces
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerLabels
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Topology.Ehresmann.OpenFibreTube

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

theorem exists_open_circleFibre_subset {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)} (hy : y ∈ Bs.base 0)
    {U : Set W.Carrier} (hU : IsOpen U) (hfib : Bs.fibre 0 y ⊆ U) :
    ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ y ∈ O ∧
      ∀ y' ∈ O ∩ Bs.base 0, Bs.fibre 0 y' ⊆ U := by
  obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrange, hφ, hr, hf⟩ := C.circleChart_raw WF hy
  exact exists_open_fibre_subset_of_chart h0 hσ hO hrange hφ.isEmbedding.continuous hr hf hU
    hfib

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology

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

theorem circleBaseCorners_of_localDescription {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hloc : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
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
  intro y hy hyr
  obtain ⟨U, O₂, φ, hU, hfibU, hO₂, hyO₂, hsm, hdesc, hface, hsurj⟩ := hloc y hy hyr
  have hB : ∀ {y'}, y' ∈ C.toChain.stageMap 0 '' Kc.remainder → y' ∈ Bs.base 0 := fun hy' =>
    Bs.image_eq 0 ▸ image_mono hrem hy'
  obtain ⟨O₁, hO₁, hyO₁, htube⟩ := C.exists_open_circleFibre_subset WF (hB hy) hU hfibU
  have hX : ∀ {p}, C.toChain.stageMap 0 p ∈ Bs.base 0 → p ∈ Bs.source 0 := fun hp => by
    rw [Bs.circle_source_eq]
    exact hp
  have hinU : ∀ {p}, C.toChain.stageMap 0 p ∈ O₁ → C.toChain.stageMap 0 p ∈ Bs.base 0 →
      p ∈ U := fun hpO hpB => htube _ ⟨hpO, hpB⟩ ⟨hX hpB, rfl⟩
  have hcard := C.card_circleLabelsAt_le_two Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
  refine ⟨O₁ ∩ O₂, circleLabelsAt Kc y, φ, hO₁.inter hO₂, ⟨hyO₁, hyO₂⟩, ?_, hcard.2.2,
    fun f hf => ⟨(hsm f hf).1.mono inter_subset_right, (hsm f hf).2, ?_⟩, hsurj, ?_,
    fun f hf => mem_circleLabelsAt.mpr hf⟩
  · by_contra hlt
    have hL : circleLabelsAt Kc y = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hyr
    refine mem_relInterior_iff.mpr ⟨hB hy, O₁, hO₁, hyO₁, fun y' ⟨hy'O, hy'B⟩ => ?_⟩
    have hy'X : y' ∈ C.toChain.stageMap 0 '' Bs.source 0 := (Bs.image_eq 0).symm ▸ hy'B
    obtain ⟨p, hpX, rfl⟩ := hy'X
    refine ⟨p, (hdesc p ⟨hpX, hinU hy'O hy'B⟩).mpr ?_, rfl⟩
    rw [hL]
    intro f hf
    exact absurd hf (Finset.notMem_empty f)
  · ext y'
    constructor
    · rintro ⟨hy'O, hy'C, hz⟩
      refine ⟨hy'O, hy'C, fun q hq => ?_⟩
      have hqy : C.toChain.stageMap 0 q = y' := hq.2
      have hqU : q ∈ U := hinU (hqy ▸ hy'O.1) (hqy ▸ hB hy'C)
      have hqR : q ∈ Kc.remainder := circleFibre_subset_remainder hsat hy'C hq
      exact (hface f hf q ⟨hqR, hqU⟩).mpr (by rw [hqy]; exact hz)
    · rintro ⟨hy'O, hy'C, hsub⟩
      refine ⟨hy'O, hy'C, ?_⟩
      obtain ⟨q, hq⟩ := circleFibre_nonempty hrem hy'C
      have hqy : C.toChain.stageMap 0 q = y' := hq.2
      have hqU : q ∈ U := hinU (hqy ▸ hy'O.1) (hqy ▸ hB hy'C)
      have hqR : q ∈ Kc.remainder := circleFibre_subset_remainder hsat hy'C hq
      have := (hface f hf q ⟨hqR, hqU⟩).mp (hsub hq)
      rw [hqy] at this
      exact this
  · ext y'
    constructor
    · rintro ⟨⟨p, hpR, rfl⟩, hpO⟩
      have hpB : C.toChain.stageMap 0 p ∈ Bs.base 0 := hB ⟨p, hpR, rfl⟩
      exact ⟨⟨hpO, hpB⟩, (hdesc p ⟨hrem hpR, hinU hpO.1 hpB⟩).mp hpR⟩
    · rintro ⟨⟨hy'O, hy'B⟩, hle⟩
      have hy'X : y' ∈ C.toChain.stageMap 0 '' Bs.source 0 := (Bs.image_eq 0).symm ▸ hy'B
      obtain ⟨p, hpX, rfl⟩ := hy'X
      exact ⟨⟨p, (hdesc p ⟨hpX, hinU hy'O.1 hy'B⟩).mpr hle, rfl⟩, hy'O⟩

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



theorem circleBaseCorners_of_localDescription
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
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hloc : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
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
            mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v)) :
    BoundaryStage.CircleBaseCorners Kc := by
  intro y hy hyr
  obtain ⟨U, O₂, φ, hU, hfibU, hO₂, hyO₂, hsm, hdesc, hface, hsurj⟩ := hloc y hy hyr
  have hB : ∀ {y'}, y' ∈ C.toChain.stageMap 0 '' Kc.remainder → y' ∈ Bs.base 0 := fun hy' =>
    Bs.image_eq 0 ▸ image_mono hrem hy'
  obtain ⟨O₁, hO₁, hyO₁, htube⟩ := BoundaryStage.exists_open_circleFibre_subset (C := C) WF (hB hy) hU hfibU
  have hX : ∀ {p}, C.toChain.stageMap 0 p ∈ Bs.base 0 → p ∈ Bs.source 0 := fun hp => by
    rw [Bs.circle_source_eq]
    exact hp
  have hinU : ∀ {p}, C.toChain.stageMap 0 p ∈ O₁ → C.toChain.stageMap 0 p ∈ Bs.base 0 →
      p ∈ U := fun hpO hpB => htube _ ⟨hpO, hpB⟩ ⟨hX hpB, rfl⟩
  have hcard := BoundaryStage.card_circleLabelsAt_le_two C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hy
  refine ⟨O₁ ∩ O₂, BoundaryStage.circleLabelsAt Kc y, φ, hO₁.inter hO₂, ⟨hyO₁, hyO₂⟩, ?_, hcard.2.2,
    fun f hf => ⟨(hsm f hf).1.mono inter_subset_right, (hsm f hf).2, ?_⟩, hsurj, ?_,
    fun f hf => BoundaryStage.mem_circleLabelsAt.mpr hf⟩
  · by_contra hlt
    have hL : BoundaryStage.circleLabelsAt Kc y = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hyr
    refine mem_relInterior_iff.mpr ⟨hB hy, O₁, hO₁, hyO₁, fun y' ⟨hy'O, hy'B⟩ => ?_⟩
    have hy'X : y' ∈ C.toChain.stageMap 0 '' Bs.source 0 := (Bs.image_eq 0).symm ▸ hy'B
    obtain ⟨p, hpX, rfl⟩ := hy'X
    refine ⟨p, (hdesc p ⟨hpX, hinU hy'O hy'B⟩).mpr ?_, rfl⟩
    rw [hL]
    intro f hf
    exact absurd hf (Finset.notMem_empty f)
  · ext y'
    constructor
    · rintro ⟨hy'O, hy'C, hz⟩
      refine ⟨hy'O, hy'C, fun q hq => ?_⟩
      have hqy : C.toChain.stageMap 0 q = y' := hq.2
      have hqU : q ∈ U := hinU (hqy ▸ hy'O.1) (hqy ▸ hB hy'C)
      have hqR : q ∈ Kc.remainder := BoundaryStage.circleFibre_subset_remainder hsat hy'C hq
      exact (hface f hf q ⟨hqR, hqU⟩).mpr (by rw [hqy]; exact hz)
    · rintro ⟨hy'O, hy'C, hsub⟩
      refine ⟨hy'O, hy'C, ?_⟩
      obtain ⟨q, hq⟩ := BoundaryStage.circleFibre_nonempty hrem hy'C
      have hqy : C.toChain.stageMap 0 q = y' := hq.2
      have hqU : q ∈ U := hinU (hqy ▸ hy'O.1) (hqy ▸ hB hy'C)
      have hqR : q ∈ Kc.remainder := BoundaryStage.circleFibre_subset_remainder hsat hy'C hq
      have := (hface f hf q ⟨hqR, hqU⟩).mp (hsub hq)
      rw [hqy] at this
      exact this
  · ext y'
    constructor
    · rintro ⟨⟨p, hpR, rfl⟩, hpO⟩
      have hpB : C.toChain.stageMap 0 p ∈ Bs.base 0 := hB ⟨p, hpR, rfl⟩
      exact ⟨⟨hpO, hpB⟩, (hdesc p ⟨hrem hpR, hinU hpO.1 hpB⟩).mp hpR⟩
    · rintro ⟨⟨hy'O, hy'B⟩, hle⟩
      have hy'X : y' ∈ C.toChain.stageMap 0 '' Bs.source 0 := (Bs.image_eq 0).symm ▸ hy'B
      obtain ⟨p, hpX, rfl⟩ := hy'X
      exact ⟨⟨p, (hdesc p ⟨hpX, hinU hy'O.1 hy'B⟩).mpr hle, rfl⟩, hy'O⟩



end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse
