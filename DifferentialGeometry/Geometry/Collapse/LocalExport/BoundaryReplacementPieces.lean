module

public import DifferentialGeometry.Geometry.Collapse.BoundaryReplacementStrictApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementCentre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrictEdgeComparison
public import DifferentialGeometry.Topology.Compactness.LocallyFiniteClosedCover
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimFaces

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
  {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}

namespace BoundaryCompactSlimChoice

theorem M₂_subset (Kc : BoundaryCompactSlimChoice Bs ZC) :
    Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  intro x hx
  by_contra h35
  have hlt : distanceToBoundary W g x < ENNReal.ofReal 35 := not_le.mp h35
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hlt
  have hqb : (q : W.Carrier) ∈ ⋃ i, S.boundaryCollar.toBoundaryCollar.cusp.component i := by
    rw [S.boundaryCollar.toBoundaryCollar.cusp.covers]
    exact q.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hqb
  set N : Set W.Carrier := S.boundaryCollar.toBoundaryCollar.cuspNeighborhood i with hN
  have hNopen : IsOpen N := by
    have hU : N = ⋃ y ∈ S.boundaryCollar.toBoundaryCollar.cusp.component i,
        {z | riemannianEDistOf g y z < ENNReal.ofReal 35} := by
      ext z
      simp only [hN, BoundaryCollar.cuspNeighborhood, mem_ofPred_eq, mem_iUnion,
        exists_prop]
    rw [hU]
    exact isOpen_biUnion fun y _ => isOpen_lt (continuous_riemannianEDist g y) continuous_const
  have hxN : x ∈ N := by
    refine ⟨q, hi, ?_⟩
    rw [riemannianEDistOf_comm]
    exact hq
  have hNsub : N ⊆ ZC.union ∪ C.cuspCores := by
    intro z hz
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    exact Or.inl hz
  have hint : x ∈ interior (ZC.union ∪ C.cuspCores) :=
    interior_maximal hNsub hNopen hxN
  exact hx.1 hint

theorem slim_exclusion_of_mem_M₂ (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 0 ≤ Δ)
    (hσs : 0 ≤ σs) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      ∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
        10 * Δ ≤ |(S.family.slim.centre k hk).coord q| := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hqM k hk hqk
  by_contra hη
  push Not at hη
  have hrk := S.rho_pos k
  set R : Set (W.pieceInterior ⊤) := {p | dist p k < 9 * Δ * S.rho k ∧
    |(S.family.slim.centre k hk).coord p| < 10 * Δ} with hR
  have hcoord : Continuous (S.family.slim.centre k hk).coord := by
    have hc0 : 0 ≤ (1 + σs) * (S.rho k)⁻¹ :=
      mul_nonneg (add_nonneg zero_le_one hσs) (inv_nonneg.mpr hrk.le)
    have hL : LipschitzWith (Real.toNNReal ((1 + σs) * (S.rho k)⁻¹))
        (S.family.slim.centre k hk).coord :=
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
        exact (S.family.slim.centre k hk).abs_coord_sub_le hσs y z
    exact hL.continuous
  have hRopen : IsOpen R :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hcoord) continuous_const)
  have hqR : q ∈ R := ⟨hqk, hη⟩
  have hkc : k ∈ S.stageCentres 2 := hk
  have hslab : ∀ p ∈ R, p ∈ S.slimSlabs := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨k, hkc, ?_, ?_⟩
    · exact hp1.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 1000000) hΔ) hrk.le)
    · have he : S.slimEta k p = (S.family.slim.centre k hk).coord p := by
        unfold BoundarySupplyCore.slimEta
        rw [dite_eq_left hk]
      rw [he]
      linarith
  have hX₃ : ∀ p ∈ R, p.val ∈ Bs.source 2 := by
    intro p hp
    obtain ⟨j, hj, hpj, hpη⟩ := hslab p hp
    exact Bs.slim_original_subset p j hj hpj hpη
  have hK₃ : ∀ p ∈ R, C.stageMap 2 p.val ∈ Kc.K₃ := by
    intro p hp
    have h := Kc.slabs_subset ⟨p.val, ⟨p, hslab p hp, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := h
    rw [← hyeq]
    have hy' := interior_subset hy
    exact hy'
  have hRS : ∀ p ∈ R, p.val ∈ ZC.M₁ → p.val ∈ Kc.piece := by
    intro p hp hpM
    refine ⟨hX₃ p hp, hK₃ p hp, ⟨p.val, ⟨hpM, hX₃ p hp⟩, rfl⟩⟩
  have hRW : IsOpen (Subtype.val '' R : Set W.Carrier) :=
    (W.pieceInterior ⊤).isOpen.isOpenMap_subtype_val R hRopen
  have hqM₁ : q.val ∈ ZC.M₁ := hqM.1
  have hrel : q.val ∈ relInterior ZC.M₁ Kc.piece := by
    refine ⟨⟨q.val, hqM₁⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' (Subtype.val '' R), ?_,
      hRW.preimage continuous_subtype_val, ⟨q, hqR, rfl⟩⟩
    rintro ⟨y, hyM⟩ ⟨p, hp, hpy⟩
    have hpy' : p.val = y := hpy
    change y ∈ Kc.piece
    subst hpy'
    exact hRS p hp hyM
  exact hqM.2 hrel

theorem M₂_original_consequences (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 0 ≤ Δ)
    (hσs : 0 ≤ σs) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
      ∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
        10 * Δ ≤ |(S.family.slim.centre k hk).coord q| := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hq
  exact ⟨Kc.M₂_subset hq, Kc.slim_exclusion_of_mem_M₂ hΔ hσs q hq⟩

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Comparison.Distance

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {i : X} (hi : i ∈ F.edgeB.centres) (a c : ℝ) :
    IsClosed {p : X | dist p i ≤ c * ρ i ∧ |F.edgeB.coord i p| ≤ a ∧
      F.edgeB.smoothing p / ρ p ≤ a} := by
  have hc0 : 0 ≤ max (1 + σc) 0 / ρ i := div_nonneg (le_max_right _ _) (hρ i).le
  have hL : LipschitzWith (Real.toNNReal (max (1 + σc) 0 / ρ i)) (F.edgeB.coord i) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
      exact F.edgeB.coord_lipschitz hi y z
  have hη : Continuous (F.edgeB.coord i) := hL.continuous
  have ht : Continuous fun p => F.edgeB.smoothing p / ρ p :=
    F.edgeB.lipschitz_smoothing.continuous.div F.lipschitz_scale.continuous fun p => (hρ p).ne'
  refine (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
    ((isClosed_le (continuous_abs.comp hη) continuous_const).inter
      (isClosed_le ht continuous_const))

end Generic

section Carrier

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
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
  obtain ⟨σ, hσ, hσ1, η, hη, hR⟩ := Collapse.BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F i hi q hq hηq htq hq35 hZ hS
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨hERR, hFM⟩ := F.toLocalChartFamilyWithEdgeFamilyOn.trivialChain_err_fm hΔ0
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨j, hj, hηj, hζj, -, -⟩ := hR W g ĝ hle ρ hρ hbcp (c₃ := 1) hΛ hμ hτ hσc hn hT hσs
    hσs1 hb hs hβ2 (by linarith only [hΔ]) hσL hbη h3b hbH hLΛ hμΔ oM F
    (fun (x j : W.pieceInterior ⊤) => (ρ j * (F.edgeB.coord j x * F.edgeB.cutoff j x),
      ρ j * F.edgeB.cutoff j x)) id
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).1)
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).2) hERR hFM i hi q hq
    hηq htq hq35 hZ hS
  have hne : F.edgeB.cutoff j q ≠ 0 := by rw [hζj]; norm_num
  obtain ⟨-, hball, -, -⟩ := F.edgeB.mem_of_cutoff_ne_zero hΔ0 hne
  have hrj := hρ j
  refine ⟨j, hj, ?_, hηj, hζj⟩
  have h := (inv_mul_lt_iff₀ hrj).mp hball
  rw [mem_ball]
  linarith only [h, mul_pos hΔ0 hrj]

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.isCompact_edgePiece_localized {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      (M₂ Vt P : Set (W.pieceInterior ⊤)), IsClosed M₂ → IsClosed Vt →
      (∀ q ∈ M₂, ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) ∧
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|)) →
      (∀ x ∈ P, x ∈ M₂ ∧ x ∈ Vt ∧ ∃ i ∈ F.edgeB.centres, dist x i < 100 * Δ * ρ i ∧
        |F.edgeB.coord i x| < 401 / 100 * Δ ∧ F.edgeB.smoothing x / ρ x < 401 / 100 * Δ) →
      (∀ x ∈ M₂, x ∈ Vt → ∀ j ∈ F.edgeB.centres, dist x j < 100 * Δ * ρ j →
        |F.edgeB.coord j x| ≤ 7 / 2 * Δ → F.edgeB.smoothing x / ρ x < 5 * Δ → x ∈ P) →
      P = ⋃ i ∈ F.edgeB.centres, M₂ ∩ Vt ∩ {p | dist p i ≤ 6 * Δ * ρ i ∧
          |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
            F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} ∧
        IsClosed P ∧ IsCompact P := by
  obtain ⟨σ, hσ, hσ1, η, hη, hR⟩ := Collapse.BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F M₂ Vt P hM hV hM₂ hloc hentry
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by linarith only [hLΛ]
  have hbase : ∀ x ∈ P, x ∈ M₂ ∧ x ∈ Vt ∧ ∃ i ∈ F.edgeB.centres,
      x ∈ {p | dist p i ≤ 6 * Δ * ρ i ∧ |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} := by
    intro x hx
    obtain ⟨hxM, hxV, i, hi, hxi, hηi, hti⟩ := hloc x hx
    have henc := (F.toLocalChartFamilyWithEdgeFamilyOn.edgeB_enclosure hΔ0 hμ hτ hlam hi (a := 401 / 100)
      (by norm_num) (by norm_num) (mem_ball.mpr hxi) hηi.le hti.le).2 (by norm_num)
    exact ⟨hxM, hxV, i, hi, henc.le, hηi.le, hti.le⟩
  have hre : ∀ x ∈ M₂, x ∈ Vt → ∀ i ∈ F.edgeB.centres,
      x ∈ {p | dist p i ≤ 6 * Δ * ρ i ∧ |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} → x ∈ P := by
    rintro x hxM hxV i hi ⟨hxi, hηi, hti⟩
    have hri := hρ i
    have hxi' : dist x i < 100 * Δ * ρ i := by linarith only [hxi, mul_pos hΔ0 hri]
    obtain ⟨h35, hZ, hS⟩ := hM₂ x hxM
    obtain ⟨j, hj, hxj, hηj, -⟩ := hR W g ĝ hle ρ hρ hbcp hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2
      hσL hbη h3b hbH hLΛ hμΔ oM F i hi x hxi' hηi hti h35 hZ hS
    exact hentry x hxM hxV j hj hxj (by linarith only [hηj, hΔ0]) (by linarith only [hti, hΔ0])
  obtain ⟨heq, hcl⟩ := DifferentialGeometry.Topology.eq_biUnion_and_isClosed_of_finite_cover F.edgeB.finite_centres hM hV
    (fun i hi => F.toLocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain hi _ _) hbase hre
  refine ⟨heq, hcl, ?_⟩
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num : (0 : ℝ) < 35)
  exact hK.of_isClosed_subset hcl fun x hx => (hM₂ x (hloc x hx).1).1

end Carrier

end DifferentialGeometry.Geometry.Collapse
end
end


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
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
    Kc.isClosed_M₂.preimage continuous_subtype_val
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
  obtain ⟨-, hcl⟩ := DifferentialGeometry.Topology.eq_biUnion_and_isClosed_of_finite_cover S.family.edgeB.finite_centres hM hV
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
  have hM₂ : IsCompact Kc.M₂ := Kc.isClosed_M₂.isCompact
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
    exact Kc.isClosed_M₂.inter hO.isClosed_compl
  exact ⟨hM₂, hP, hRc.isCompact, hP.inter_right hRc⟩

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
