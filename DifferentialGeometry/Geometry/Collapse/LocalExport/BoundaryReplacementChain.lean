module

public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationCircle
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Geometry.Collapse.BoundaryReplacementClosedApplications
public import DifferentialGeometry.Geometry.Fibration.MarkerTubeExactness
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem adjustmentMap_marker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (Q : Submodule ℝ H) (P : H → H) (hP : ∀ y, Q.starProjection y = P y)
    (a : H → H) (ψ : H → ℝ) (ℓ : H →L[ℝ] ℝ) (hJQ : ∀ y, ℓ (P y) = ℓ y) {y : H} {c : ℝ}
    (hy : ℓ (P (a (P y))) = c) (hψ : ψ y = 1) :
    ℓ (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y) = c := by
  refine adjustmentMap_apply_eq Q (fun z => Q.starProjection (a z)) ψ ℓ
    (fun z => (congrArg ℓ (hP z)).trans (hJQ z)) ?_ (Or.inl hψ)
  change ℓ (Q.starProjection (a (Q.starProjection y))) = c
  rw [hP, hP]
  exact hy

section Adjust

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

theorem adjust_marker_eq (Φ : BoundaryInteriorSlots S) (st : Fin 3)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)
    (hJQ : ∀ y, ℓ (Φ.stageProj st y) = ℓ y)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)} {c : ℝ}
    (hy : ℓ (Φ.stageProj st (a (Φ.stageProj st y))) = c) (hψ : Φ.cutoff st y = 1) :
    ℓ (Φ.adjust st a y) = c :=
  adjustmentMap_marker (Φ.stageQ st) (Φ.stageProj st)
    (fun z => by rw [BoundaryInteriorSlots.starProjection_stageQ]) a (Φ.cutoff st) ℓ hJQ hy hψ

end Adjust

theorem stage_output_marker_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {k Kj : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ}
    {P : H → Submodule ℝ H} (O : CloudManifold k Kj ε cw S T r P) (ℓ : H →L[ℝ] ℝ) {x : H}
    (hx : x ∈ S) {c : ℝ} (hvx : ℓ x = c)
    (hcontrib : ∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      (LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ))ᗮ.starProjection i =
        (LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ))ᗮ.starProjection x ∧
      P i ≤ (LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ))ᗮᗮ) :
    ∀ z ∈ ball x (r x), ℓ (O.ambient z) = c := by
  intro z hz
  have h := congrArg ℓ ((O.locality_of_cloud hx (LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ))ᗮ
    ((LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ))ᗮ.starProjection x) hcontrib).2.2 z hz)
  rw [Submodule.apply_starProjection_orthogonal_ker, Submodule.apply_starProjection_orthogonal_ker] at h
  rw [h, hvx]

open Classical in
def strictEdgeReplacementScale (Δ : ℝ) : ℝ :=
  if h : 2 ≤ Δ then Classical.choose (BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement h) else 1

open Classical in
def strictEdgeReplacementCutoff (Δ : ℝ) : ℝ :=
  if h : 2 ≤ Δ then
    Classical.choose (Classical.choose_spec
      (BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement h)).2.2
  else 1

theorem strictEdgeReplacementScale_eq {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    strictEdgeReplacementScale Δ =
      Classical.choose (BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ) := by
  unfold strictEdgeReplacementScale
  rw [dite_eq_left hΔ]

theorem strictEdgeReplacementCutoff_eq {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    strictEdgeReplacementCutoff Δ = Classical.choose (Classical.choose_spec
      (BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ)).2.2 := by
  unfold strictEdgeReplacementCutoff
  rw [dite_eq_left hΔ]

section KernelApply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem strict_kernel_apply (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8)
    (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hn : 1140 * Δ ≤ 35 * (n : ℝ))
    (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hb : b < 1 / 1000000)
    (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000) {c₃ : ℝ} (hc₃ : c₃ ≤ Δ / 2)
    (hσL : (strictEdgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ strictEdgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ strictEdgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) {Y : Type}
    (E : W.pieceInterior ⊤ → Y) (π₂ : Y → Y) (u v : W.pieceInterior ⊤ → Y → ℝ)
    (hERR : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      ∀ j ∈ S.family.edgeB.centres, ∀ x, |u j (π₂ (E x)) -
        S.rho j * (S.family.edgeB.coord j x * S.family.edgeB.cutoff j x)| <
          c₃ * S.rho x)
    (hFM : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      ∀ j ∈ S.family.edgeB.centres, ∀ x, dist x j < 100 * Δ * S.rho j →
        |S.family.edgeB.coord j x| < 6 * Δ → S.family.edgeB.smoothing x / S.rho x < 6 * Δ →
          v j (π₂ (E x)) = S.rho j)
    {i : W.pieceInterior ⊤} {q : W.pieceInterior ⊤}
    (hi : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      i ∈ S.family.edgeB.centres)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q i < 100 * Δ * S.rho i)
    (hηq : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      |S.family.edgeB.coord i q| ≤ 401 / 100 * Δ)
    (htq : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.smoothing q / S.rho q ≤ 401 / 100 * Δ)
    (hq35 : ENNReal.ofReal 35 ≤ distanceToBoundary W g q)
    (hZ : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ z (hz : z ∈ S.family.zero.centres),
        38 / 100 * (S.family.zero.zero z hz).radius ≤ dist q z)
    (hS : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      ∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
        10 * Δ ≤ |(S.family.slim.centre k hk).coord q|) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∃ j ∈ S.family.edgeB.centres, |S.family.edgeB.coord j q| < 2 * Δ ∧
      S.family.edgeB.cutoff j q = 1 ∧ v j (π₂ (E q)) = S.rho j := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hspec := Classical.choose_spec (BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ)
  have hη := Classical.choose_spec hspec.2.2
  rw [strictEdgeReplacementScale_eq hΔ] at hσL h3b
  rw [strictEdgeReplacementCutoff_eq hΔ] at hbη
  obtain ⟨j, hj, hηj, hζj, hv, -⟩ := hη.2 W g S.completion.metric S.completion.inner_le S.rho
    S.rho_pos S.scale_spec.2.2.2.2 (c₃ := c₃) hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hc₃ hσL hbη
    h3b hbH hLΛ hμΔ oM S.family E π₂ u v hERR hFM i hi q hq hηq htq hq35 hZ hS
  exact ⟨j, hj, hηj, hζj, hv⟩

end KernelApply

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem edgeBlockV_eq_markerCLM {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeBlockV j y = S.markerCLM
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩)) y := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  unfold BoundarySupplyCore.edgeBlockV Collapse.edgeBlockV
  rw [dite_eq_left hj']
  rfl

include C in
theorem g₂_marker
    (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)
    (hJQ : ∀ y, ℓ ((actualSlots S).stageProj 1 y) = ℓ y) {p : W.Carrier} {c : ℝ}
    (hψ : (actualSlots S).cutoff 1 (C.toChain.g₁ p) = 1)
    (hy : ℓ ((C.toChain.slot 1).map ((actualSlots S).stageProj 1 (C.toChain.g₁ p))) = c) :
    ℓ (C.toChain.g₂ p) = c :=
  by
    rw [C.toChain.g₂_apply_of_augmentedPlane p]
    exact adjust_marker_eq (Φ := actualSlots S) (st := 1) (a := (C.toChain.slot 1).map)
      (ℓ := ℓ) (hJQ := hJQ) (y := C.toChain.g₁ p) (c := c) (by rw [hJQ]; exact hy) hψ

include C in
theorem E_edge_marker {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (p : W.Carrier) :
    S.edgeBlockV j (C.toChain.E p) = S.edgeBlockV j (C.toChain.g₂ p) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  have hnot : (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩))) :
      S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∉
      (actualSlots S).stageTagsAug 2 :=
    fun h => S.edgeBTag_notMem_stageTags_two _ (Finset.inl_mem_disjSum.mp h)
  have hblock : ∀ y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      ((actualSlots S).stageProj 2 y)
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩)))) = 0 := by
    intro y
    simp only [BoundaryInteriorSlots.stageProj, blockRestrict_apply, hnot, ite_false]
  have h0 : ∀ y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      S.markerCLM (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩))
        ((actualSlots S).stageProj 2 y) = 0 := by
    intro y
    change blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩))))
      ((actualSlots S).stageProj 2 y) = 0
    rw [blockMarkerCLM_apply, hblock y]
    simp
  have hP : ∀ u : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
      ((actualSlots S).stageQ 2).starProjection u =
        (actualSlots S).stageProj 2 u := fun u =>
    DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) 2) u
  rw [C.toChain.e_apply_of_augmented_plane_model p]
  rw [edgeBlockV_eq_markerCLM hj', edgeBlockV_eq_markerCLM hj']
  unfold BoundaryInteriorSlots.adjust
  simp only [adjustmentMap_apply, map_add, map_smul, map_sub, hP, h0, sub_self, smul_zero,
    add_zero]

include C in
theorem edge_full_marker
    {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1) {x : W.pieceInterior ⊤}
    (hx : letI := inducedMetricSpace S.completion.metric; dist x j < 100 * Δ * S.rho j)
    (hη : |S.edgeEta j x| < 6 * Δ) (hh : S.edgeHeightRaw x < 6 * Δ) :
    S.edgeBlockV j ((actualSlots S).stageProj 1 (C.toChain.E x.val)) = S.rho j := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let T := C.toChain
  have hj' : j ∈ S.family.edgeB.centres := hj
  have hΔ0 : 0 < Δ := C.std.2.1
  have hmst : S.markerStage
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) : S.MarkerIdx) = 1 := rfl
  rw [edgeBlockV_eq_markerCLM hj]
  generalize hm : (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) :
    S.MarkerIdx) = m at hmst ⊢
  have hmj : S.markerCentre m = j := by rw [← hm]; rfl
  have htag : S.markerTag m ∈ S.stageTags 1 := by
    have h := S.markerTag_mem_stageTags m
    rwa [hmst] at h
  have hJQ : ∀ y, S.markerCLM m ((actualSlots S).stageProj 1 y) =
      S.markerCLM m y := by
    intro y
    rw [markerCLM_stageProj, ite_eq_left htag]
  have hcut := (T.cutoff_bindings).2.1.2.2.1 x ⟨j, hj, hx, hη, hh⟩
  have hψ : (actualSlots S).cutoff 1 (T.g₁ x.val) = 1 := by
    rw [T.g₁_apply_of_augmentedPlane x.val]
    exact hcut
  have hψ' : (actualSlots S).cutoff 1 (T.stage (Fin.castSucc 1) x.val) = 1 := by
    change (actualSlots S).cutoff 1 (T.g₁ x.val) = 1
    exact hψ
  have hsupp : T.stage (Fin.castSucc 1) x.val ∈
      tsupport ((actualSlots S).cutoff 1) :=
    subset_tsupport _ (by rw [Function.mem_support, hψ']; exact one_ne_zero)
  have hq := (C.current_input_tests 1 x.val).2
  obtain ⟨q, hqx, hcore, hcloud, hr1, -, htube, -, -⟩ := hq hsupp
  rw [hqx] at hcloud hr1 htube
  have hp7 : x ∈ S.markerCore7 m := by
    rw [← hm]
    exact ⟨hx, by linarith only [hη, hΔ0], by linarith only [hh, hΔ0]⟩
  have hvx : S.markerCLM m
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap x.val)) =
        S.rho (S.markerCentre m) := by
    rw [markerCLM_stageProj, ite_eq_left htag, S.markerCLM_boundaryOriginalMap,
      S.markerCutoffW_eq_one_of_core7 hΔ0 m hp7, mul_one]
  obtain ⟨hΞ, hSg, -, -, hSgΞ, -⟩ := T.numbers.1 1
  have hcontrib := DP.edge_spec.input hΞ hSg.le hSgΞ (Classical.arbitrary _) m hmst
    hp7 hvx
  obtain ⟨O, hO⟩ : ∃ O, T.slot 1 = .active O := by
    cases hs : T.slot 1 with
    | active O => exact ⟨O, rfl⟩
    | inactive hc he => exact absurd hcore (by rw [hc]; exact notMem_empty _)
  have hmap : (T.slot 1).map = O.ambient := by rw [hO]; rfl
  have hrpos : 0 < DP.stageRadius 1 (Sg 1)
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap x.val)) := by
    have : 0 < Sg 1 * S.rho x := mul_pos hSg (S.rho_pos x.val)
    linarith only [this, hr1]
  have hz : (actualSlots S).stageProj 1 (T.stage (Fin.castSucc 1) x.val) ∈
      ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap x.val))
        (DP.stageRadius 1 (Sg 1)
          ((actualSlots S).stageProj 1 (S.boundaryOriginalMap x.val))) := by
    rw [mem_ball, dist_eq_norm]
    linarith only [htube, hrpos]
  have hz2 : S.markerCLM m (O.ambient
      ((actualSlots S).stageProj 1 (T.stage (Fin.castSucc 1) x.val))) =
        S.rho (S.markerCentre m) :=
    stage_output_marker_const O (S.markerCLM m) hcloud hvx hcontrib _ hz
  rw [hmj] at hz2
  have hy : S.markerCLM m ((T.slot 1).map
      ((actualSlots S).stageProj 1 (T.g₁ x.val))) = S.rho j := by
    rw [hmap]
    exact hz2
  have hg2 : S.markerCLM m (T.g₂ x.val) = S.rho j :=
    C.g₂_marker (S.markerCLM m) hJQ hψ hy
  have hE : S.markerCLM m (T.E x.val) =
      S.markerCLM m (T.g₂ x.val) := by
    have h := C.E_edge_marker hj x.val
    rw [edgeBlockV_eq_markerCLM hj, edgeBlockV_eq_markerCLM hj, hm] at h
    exact h
  calc
    S.markerCLM m ((actualSlots S).stageProj 1 (T.E x.val)) =
        S.markerCLM m (T.E x.val) := hJQ _
    _ = S.markerCLM m (T.g₂ x.val) := hE
    _ = S.rho j := hg2

theorem stageProj_block (st : Fin 3) {t : S.IntTag} (ht : t ∈ S.stageTags st)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).stageProj st y (Sum.inl t) = y (Sum.inl t) := by
  have hiff : (Sum.inl t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st ↔ t ∈ S.stageTags st :=
    Finset.inl_mem_disjSum
  simp only [BoundaryInteriorSlots.stageProj, blockRestrict_apply, hiff.mpr ht, ite_true]

theorem edgeBlockU_eq_vector {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeBlockU j y = (blockVectorCLM
      (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      y) 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  unfold BoundarySupplyCore.edgeBlockU Collapse.edgeBlockU
  rw [dite_eq_left hj']
  rfl

theorem norm_blockVector_le (t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y‖ ≤ ‖y‖ := by
  have h := ContinuousLinearMap.le_of_opNorm_le
    (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t)
    (norm_blockVectorCLM_le (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t) y
  rw [one_mul] at h
  exact h

theorem norm_vector_le_add (t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count)
    (y y' : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y‖ ≤
      ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y'‖ +
        ‖y - y'‖ := by
  have h := norm_blockVector_le t (y - y')
  rw [map_sub] at h
  calc _ = ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y' +
        (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y -
          blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y')‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith only [h]

theorem abs_vector_sub_le (t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count)
    (y y' : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    |(blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y).ofLp 0 -
      (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y').ofLp 0| ≤
        ‖y - y'‖ := by
  have h := norm_blockVector_le t (y - y')
  rw [map_sub] at h
  refine le_trans ?_ h
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (blockVectorCLM
    (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y -
    blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) t y') 0

theorem abs_edgeBlockU_sub_le {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (y y' : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    |S.edgeBlockU j y - S.edgeBlockU j y'| ≤ ‖y - y'‖ := by
  rw [edgeBlockU_eq_vector hj, edgeBlockU_eq_vector hj]
  exact abs_vector_sub_le _ y y'

include C in
theorem edge_err {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    |S.edgeBlockU j ((actualSlots S).stageProj 1 (C.toChain.E x.val)) -
        S.rho j * (S.family.edgeB.coord j x * S.family.edgeB.cutoff j x)| <
      c 2 * S.rho x := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj' : j ∈ S.family.edgeB.centres := hj
  have hmst : S.markerStage
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) : S.MarkerIdx) = 1 := rfl
  have htag : S.markerTag
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) : S.MarkerIdx) ∈
        S.stageTags 1 := by
    have h := S.markerTag_mem_stageTags
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩) : S.MarkerIdx)
    rwa [hmst] at h
  have hproj : S.edgeBlockU j ((actualSlots S).stageProj 1 (C.toChain.E x.val)) =
      S.edgeBlockU j (C.toChain.E x.val) := by
    rw [edgeBlockU_eq_vector hj, edgeBlockU_eq_vector hj, blockVectorCLM_apply,
      blockVectorCLM_apply, stageProj_block 1 htag]
  have horig := ((S.edgeBlockU_V_boundaryOriginalMap x j) hj').1
  have herr := C.stage_error_lt 2 x.val
  have hsub := abs_edgeBlockU_sub_le hj (C.toChain.E x.val) (S.boundaryOriginalMap x.val)
  rw [hproj, ← horig]
  exact lt_of_le_of_lt hsub herr

theorem edgeVector_original {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      (S.boundaryOriginalMap x.val) =
        (S.rho j * S.family.edgeB.cutoff j x) •
          planeAxis (S.family.edgeB.coord j x) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hslot : ∀ t : S.IntTag,
      S.boundaryOriginalMap x.val (Sum.inl t) = S.interiorMapOn x t := by
    intro t
    change S.interiorMapW x.val t = _
    rw [S.interiorMapW_val x]
  rw [blockVectorCLM_apply, hslot]
  rfl

include C in
theorem edge_vector_norm_lt {j : W.pieceInterior ⊤} (hj : j ∈ S.stageCentres 1)
    {x : W.pieceInterior ⊤}
    (hζ : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff j x = 1)
    (hη : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      |S.family.edgeB.coord j x| < 2 * Δ) (hΔ : 2 ≤ Δ) :
    ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      ((actualSlots S).stageProj 1 (C.toChain.E x.val))‖ < 3 * Δ * S.rho j := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hr := S.rho_pos j
  have hmst : S.markerStage
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx) = 1 := rfl
  have htag : S.markerTag
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx) ∈
        S.stageTags 1 := by
    have h := S.markerTag_mem_stageTags
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx)
    rwa [hmst] at h
  have hpos : 0 < S.markerCutoffW
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx) x.val := by
    rw [S.markerCutoffW_val]
    change 0 < S.family.edgeB.cutoff j x
    rw [hζ]
    exact one_pos
  have herr := C.err_le
    (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx) hpos
  have hF := edgeVector_original hj x
  have hproj : blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      ((actualSlots S).stageProj 1 (C.toChain.E x.val)) =
      blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      (C.toChain.E x.val) := by
    rw [blockVectorCLM_apply, blockVectorCLM_apply, stageProj_block 1 htag]
  have hsum := norm_vector_le_add
    (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
    (C.toChain.E x.val) (S.boundaryOriginalMap x.val)
  rw [hproj]
  have hnorm : ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.markerTag (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))
      (S.boundaryOriginalMap x.val)‖ = S.rho j * |S.family.edgeB.coord j x| := by
    rw [hF, hζ, mul_one, norm_smul, norm_planeAxis, Real.norm_eq_abs, abs_of_pos hr]
  have hρm : S.rho (S.markerCentre
      (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) : S.MarkerIdx)) =
      S.rho j := rfl
  rw [hρm] at herr
  rw [hnorm] at hsum
  nlinarith only [mul_lt_mul_of_pos_left hη hr, hsum, herr, hΔ, hr]

variable {Bs : Bases C.toChain}

include C in
theorem strict_replacement (Z : BoundaryZeroDomains C.toChain Bs)
    (Kc : CompactSlimChoice Bs)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (strictEdgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ strictEdgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ strictEdgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ → ∀ i ∈ S.stageCentres 1,
      dist q i < 100 * Δ * S.rho i → |S.edgeEta i q| ≤ 401 / 100 * Δ →
      S.edgeHeightRaw q ≤ 401 / 100 * Δ →
      ∃ m : S.MarkerIdx, S.markerStage m = 1 ∧
        |S.edgeEta (S.markerCentre m) q| < 2 * Δ ∧
        S.intCutoff (S.markerTag m) q = 1 ∧
        blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
            (Sum.inl (S.markerTag m)) (C.toChain.stageMap 1 q.val) =
          S.rho (S.markerCentre m) ∧
        ‖blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
            (Sum.inl (S.markerTag m)) (C.toChain.stageMap 1 q.val)‖ /
              S.rho (S.markerCentre m) < 3 * Δ := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hqM i hi hqi hηi hhi
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hc₃ : c 2 ≤ Δ / 2 := by linarith only [C.c_two_le, hΔ]
  have heta : ∀ j, j ∈ S.stageCentres 1 → ∀ x : W.pieceInterior ⊤,
      S.edgeEta j x = S.family.edgeB.coord j x := by
    intro j hj x
    have hj' : j ∈ S.family.edgeB.centres := hj
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left hj', S.family.edgeB.coord_eq_coordOfMem_of_mem hj']
  have hERR : ∀ j ∈ S.family.edgeB.centres, ∀ x : W.pieceInterior ⊤,
      |S.edgeBlockU j ((actualSlots S).stageProj 1 (C.toChain.E x.val)) -
        S.rho j * (S.family.edgeB.coord j x * S.family.edgeB.cutoff j x)| <
          c 2 * S.rho x := fun j hj x => C.edge_err hj x
  have hFM : ∀ j ∈ S.family.edgeB.centres, ∀ x : W.pieceInterior ⊤,
      dist x j < 100 * Δ * S.rho j → |S.family.edgeB.coord j x| < 6 * Δ →
        S.family.edgeB.smoothing x / S.rho x < 6 * Δ →
        S.edgeBlockV j ((actualSlots S).stageProj 1 (C.toChain.E x.val)) =
          S.rho j := by
    intro j hj x hx hη hh
    exact C.edge_full_marker hj hx (by rw [heta j hj]; exact hη) hh
  have h35 : ENNReal.ofReal 35 ≤ distanceToBoundary W g q := Kc.M₂_subset hqM
  have hZ := Kc.zero_exclusion_of_mem_M₂ Z q hqM
  have hS := Kc.slim_exclusion_of_mem_M₂ hΔ0.le hσs q hqM
  obtain ⟨j, hj, hηj, hζj, hv⟩ := strict_kernel_apply S hΔ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs
    hβ2 hc₃ hσL hbη h3b hbH hLΛ hμΔ (fun x : W.pieceInterior ⊤ => C.toChain.E x.val)
    ((actualSlots S).stageProj 1) S.edgeBlockU S.edgeBlockV hERR hFM hi hqi
    (by rw [← heta i hi]; exact hηi) hhi h35 hZ hS
  refine ⟨Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩), rfl, ?_, ?_, ?_, ?_⟩
  · change |S.edgeEta j q| < 2 * Δ
    rw [heta j hj]
    exact hηj
  · exact hζj
  · have hjs : j ∈ S.stageCentres 1 := hj
    change S.markerCLM (Sum.inr (Sum.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))
      ((actualSlots S).stageProj 1 (C.toChain.E q.val)) = S.rho j
    rw [← edgeBlockV_eq_markerCLM hjs]
    exact hv
  · have hjs : j ∈ S.stageCentres 1 := hj
    have hvlt := C.edge_vector_norm_lt hjs hζj hηj hΔ
    exact (div_lt_iff₀ (S.rho_pos j)).mpr hvlt

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
