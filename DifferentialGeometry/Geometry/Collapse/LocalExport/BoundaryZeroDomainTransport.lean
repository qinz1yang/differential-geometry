module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainBindingMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainSupportedIsotopy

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

theorem BoundarySupply.transport_W
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM) (k : S.ZeroIdx) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hεr : εr < 1 / 2) (he : e < 1 / 40)
    (f : W.pieceInterior ⊤ → BlockSpace (fun _ : S.IntTag => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : S.IntTag => ℝ²)) ∞ f)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero p
          (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100)
    (hder : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p v -
          mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
        Hd * Real.sqrt (S.completion.metric.inner p v v)) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∃ (K' : Set (W.pieceInterior ⊤)) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier),
      IsCompact K' ∧
      (∀ x ∈ K', 39 / 100 < S.zeroRadial k x ∧ S.zeroRadial k x < 41 / 100) ∧
      (∀ y, y ∉ Subtype.val '' K' → Ψ y = y) ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
        Subtype.val '' zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
        Subtype.val '' zeroFace S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : S.IntTag => ℝ²)) ∞
      (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) := by
    rw [← S.interiorMapOn_eq_cgpGlobalMap]
    exact S.contMDiff_interiorMapOn hΛ hΔ hμ hτ hΔΛ (by linarith only [he])
  obtain ⟨K', Φ, hK', hK'a, -, -, hΦid, hdom, hface⟩ :=
    exists_supported_isotopy_zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f hf hF
      hδ₀ hZE hHd hder hεr he (isCompact_zeroAnnulus S k)
  have hid : ∀ x, x ∉ K' → Φ 1 x = x := fun x hx => hΦid 1 x hx
  refine ⟨K', extendDiffeomorph (Φ 1) hK' hid, hK', hK'a, fun y hy => ?_, ?_, ?_⟩
  · rw [extendDiffeomorph_apply]
    exact extendInterior_eq_self hid hy
  · have himg : ∀ A : Set (W.pieceInterior ⊤),
        extendDiffeomorph (Φ 1) hK' hid '' (Subtype.val '' A) =
          Subtype.val '' (Φ 1 '' A) := fun A => by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      rw [extendDiffeomorph_apply, extendInterior_apply_val]
    rw [himg]
    exact congrArg (Subtype.val '' ·) hdom
  · have himg : ∀ A : Set (W.pieceInterior ⊤),
        extendDiffeomorph (Φ 1) hK' hid '' (Subtype.val '' A) =
          Subtype.val '' (Φ 1 '' A) := fun A => by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      rw [extendDiffeomorph_apply, extendInterior_apply_val]
    rw [himg]
    exact congrArg (Subtype.val '' ·) hface

theorem BoundaryStageChain.transport_chain
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
    {DP : BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
    {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hεr : εr < 1 / 2) (k : S.ZeroIdx) {Hd : ℝ}
    (hHd : Hd < 1 / 100)
    (hder : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) C.zeroBindMap p v -
          mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
        Hd * Real.sqrt (S.completion.metric.inner p v v)) :
    ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) = C.actualZeroDomain k ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) = C.actualZeroFace k := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.numbers
  have hc20 : 0 ≤ c 2 := (C.c_pos_mono.1.le.trans C.c_pos_mono.2.1).trans
    C.c_pos_mono.2.2
  have hδ₀ : 200 * c 2 / T < 1 / 1000 := by
    rw [div_lt_iff₀ hT0]
    nlinarith only [hc2, hc20, hT, hΔ]
  obtain ⟨-, Ψ, -, -, -, hdom, hface⟩ := S.transport_W k hΛ hΔ0 hμ hτ hΔΛ hεr he
    C.zeroBindMap
    (C.contMDiff_zeroBindMap hΛ hΔ0 hμ hτ hΔΛ hV hβ1 hb (by linarith only [he]))
    hδ₀ (C.zeroBind hT0 he k) hHd hder
  refine ⟨Ψ, ?_, ?_⟩
  · rw [hdom, C.actualZeroDomain_eq_image hT1 he k]
  · rw [hface, C.actualZeroFace_eq_image hT1 he k]

end DifferentialGeometry.Geometry.Collapse
