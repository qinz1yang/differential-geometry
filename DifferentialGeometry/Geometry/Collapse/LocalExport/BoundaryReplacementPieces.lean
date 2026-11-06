module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementInterface
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementOriginal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

open Classical in
def edgeReplacementScale (Δ : ℝ) : ℝ :=
  if h : 2 ≤ Δ then Classical.choose (BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement h)
  else 1

open Classical in
def edgeReplacementCutoff (Δ : ℝ) : ℝ :=
  if h : 2 ≤ Δ then
    Classical.choose (Classical.choose_spec
      (BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement h)).2.2
  else 1

theorem constants_spec {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    0 < edgeReplacementScale Δ ∧ edgeReplacementScale Δ < 1 ∧ 0 < edgeReplacementCutoff Δ ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      (edgeReplacementScale Δ)⁻¹ ≤ Lmax → b ≤ edgeReplacementCutoff Δ → 3 * b ≤ edgeReplacementScale Δ →
      b * (2 * (20 * Δ + 1)) ≤ 1 → 1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM),
      ∀ i : W.pieceInterior ⊤, i ∈ F.edgeB.centres →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) →
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|) →
        ∃ j ∈ F.edgeB.centres, q ∈ ball j (100 * Δ * ρ j) ∧
          |F.edgeB.coord j q| < 2 * Δ ∧ F.edgeB.cutoff j q = 1 := by
  have h := BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement hΔ
  have hs : edgeReplacementScale Δ = Classical.choose h := by
    unfold edgeReplacementScale
    rw [dite_eq_left hΔ]
  have he : edgeReplacementCutoff Δ = Classical.choose (Classical.choose_spec h).2.2 := by
    unfold edgeReplacementCutoff
    rw [dite_eq_left hΔ]
  rw [hs, he]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact ⟨h1, h2, (Classical.choose_spec h3).1, (Classical.choose_spec h3).2⟩

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
  {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}

namespace BoundaryCompactSlimChoice

theorem isClosed_M₂_BCF2K (Kc : BoundaryCompactSlimChoice Bs ZC) : IsClosed Kc.M₂ := by
  have hM₁ : IsClosed ZC.M₁ := isOpen_interior.isClosed_compl
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (Subtype.val ⁻¹' Kc.piece : Set ZC.M₁)))
  have heq : Kc.M₂ = ZC.M₁ ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨hx1, fun hxO => hx2 ⟨⟨x, hx1⟩, ?_, rfl⟩⟩
      rw [← hOeq]
      exact hxO
    · rintro ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [← hOeq] at hy
      apply hx2
      rw [← hyx]
      exact hy
  rw [heq]
  exact hM₁.inter hO.isClosed_compl

theorem zero_exclusion_of_mem_M₂ (Kc : BoundaryCompactSlimChoice Bs ZC) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      (letI := S.family.instMetricN; letI := S.family.instChartedN
        letI := S.family.instMetricC
        ∀ z (hz : z ∈ S.family.zero.centres),
          38 / 100 * (S.family.zero.zero z hz).radius ≤ dist q z) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hq z hz
  by_contra h
  push Not at h
  obtain ⟨k, -, hk⟩ := ZC.zero_cover z hz
  have hint := hk q h
  have hsub : ZC.core k ⊆ ZC.union ∪ C.cuspCores :=
    fun x hx => Or.inl (mem_iUnion.mpr ⟨k, hx⟩)
  exact hq.1 (interior_mono hsub hint)

theorem isCompact_edgePiece (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 2 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) :
    IsCompact Kc.edgePiece := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, -, -, hR⟩ := constants_spec hΔ
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hLΛ]
  have heta : ∀ j (hj : j ∈ S.family.edgeB.centres) (p : W.pieceInterior ⊤),
      S.edgeEta j p = S.family.edgeB.coord j p := by
    intro j hj p
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left hj, S.family.edgeB.coord_eq_coordOfMem_of_mem hj]
  have hht : ∀ p : W.pieceInterior ⊤,
      S.edgeHeightRaw p = S.family.edgeB.smoothing p / S.rho p := fun p => rfl
  have hM : IsClosed (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)) :=
    Kc.isClosed_M₂_BCF2K.preimage continuous_subtype_val
  have hV : IsClosed (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} :
      Set (W.pieceInterior ⊤)) :=
    (isClosed_le Bs.heightRatio_continuous continuous_const).preimage continuous_subtype_val
  have hbase : ∀ x ∈ (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)),
      x ∈ (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)) ∧
      x ∈ (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} : Set (W.pieceInterior ⊤)) ∧
      ∃ i ∈ S.family.edgeB.centres, x ∈ {p | dist p i ≤ 6 * Δ * S.rho i ∧
        |S.family.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        S.family.edgeB.smoothing p / S.rho p ≤ 401 / 100 * Δ} := by
    intro x hx
    obtain ⟨hxM, hxX⟩ := hx
    have hxX' := hxX
    rw [Bs.edge_source_eq] at hxX'
    obtain ⟨q, hqx, i, hi, hqi, hηi, hti⟩ := Bs.edge_localization x.val hxX
    have hqx' : q = x := Subtype.ext hqx
    subst hqx'
    have hic : i ∈ S.family.edgeB.centres := hi
    rw [heta i hic] at hηi
    rw [hht] at hti
    have henc := (dist_lt_of_coord_height_le S.family.toLocalChartFamilyWithEdgeFamilyOn hΔ0 hμ hτ hlam hic
      (a := 401 / 100) (by norm_num) (by norm_num) (mem_ball.mpr hqi) hηi.le hti.le).2
      (by norm_num)
    exact ⟨hxM, hxX'.2, i, hic, henc.le, hηi.le, hti.le⟩
  have hre : ∀ x ∈ (Subtype.val ⁻¹' Kc.M₂ : Set (W.pieceInterior ⊤)),
      x ∈ (Subtype.val ⁻¹' {p | C.heightRatio p ≤ 4 * Δ} : Set (W.pieceInterior ⊤)) →
      ∀ i ∈ S.family.edgeB.centres, x ∈ {p | dist p i ≤ 6 * Δ * S.rho i ∧
        |S.family.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        S.family.edgeB.smoothing p / S.rho p ≤ 401 / 100 * Δ} →
      x ∈ (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) := by
    rintro x hxM hxV i hi ⟨hxi, hηi, hti⟩
    have hri := S.rho_pos i
    have hxi' : dist x i < 100 * Δ * S.rho i := by
      nlinarith only [hxi, mul_pos hΔ0 hri]
    obtain ⟨h35, hS⟩ := Kc.M₂_original_consequences hΔ0.le hσs x hxM
    have hZ := Kc.zero_exclusion_of_mem_M₂ x hxM
    obtain ⟨j, hj, hxj, hηj, -⟩ := hR W g S.completion.metric S.completion.inner_le S.rho
      S.rho_pos S.scale_spec.2.2.2.2 hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ
      hμΔ oM S.family i hi x hxi' hηi hti h35 hZ hS
    refine ⟨hxM, Bs.edge_entry x j hj (mem_ball.mp hxj) ?_ ?_ hxV⟩
    · rw [heta j hj]
      linarith only [hηj, hΔ]
    · rw [hht]
      linarith only [hti, hΔ]
  obtain ⟨-, hcl⟩ := isClosed_of_finite_cover S.family.edgeB.finite_centres hM hV
    (fun i hi => S.family.toLocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain hi _ _) hbase hre
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num : (0 : ℝ) < 35)
  have hPc : IsCompact (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) :=
    hK.of_isClosed_subset hcl fun x hx => Kc.M₂_subset hx.1
  have himg : Subtype.val '' (Subtype.val ⁻¹' Kc.edgePiece : Set (W.pieceInterior ⊤)) =
      Kc.edgePiece := by
    refine Subset.antisymm (image_preimage_subset _ _) fun p hp => ?_
    have h35 := Kc.M₂_subset hp.1
    have hpos : 0 < distanceToBoundary W g p :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) h35
    have hpi := mem_interior_of_distanceToBoundary_pos W g hpos
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W] at hpi
    exact ⟨⟨p, hpi⟩, hp, rfl⟩
  rw [← himg]
  exact hPc.image continuous_subtype_val

theorem isCompact_pieces (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 2 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) :
    IsCompact Kc.M₂ ∧ IsCompact Kc.edgePiece ∧ IsCompact Kc.remainder ∧
      IsCompact (Kc.edgePiece ∩ Kc.remainder) := by
  have hM₂ : IsCompact Kc.M₂ := Kc.isClosed_M₂_BCF2K.isCompact
  have hP := Kc.isCompact_edgePiece hΔ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b
    hbH hLΛ hμΔ
  have hRc : IsClosed Kc.remainder := by
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior (Subtype.val ⁻¹' Kc.edgePiece : Set Kc.M₂)))
    have heq : Kc.remainder = Kc.M₂ ∩ Oᶜ := by
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        refine ⟨hx1, fun hxO => hx2 ⟨⟨x, hx1⟩, ?_, rfl⟩⟩
        rw [← hOeq]
        exact hxO
      · rintro ⟨hx1, hx2⟩
        refine ⟨hx1, ?_⟩
        rintro ⟨y, hy, hyx⟩
        rw [← hOeq] at hy
        apply hx2
        rw [← hyx]
        exact hy
    rw [heq]
    exact Kc.isClosed_M₂_BCF2K.inter hO.isClosed_compl
  exact ⟨hM₂, hP, hRc.isCompact, hP.inter_right hRc⟩

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
