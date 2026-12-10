module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainMarkers
public import DifferentialGeometry.Geometry.Metric.StageMarkersUnrolled
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

namespace BoundaryAugmentedPlaneModel

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {Γ Sg eg : Fin 3 → ℝ}

theorem radius_mcb (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
    ∀ L' : ℝ, 0 ≤ L' → L' * Sg st ≤ 1 / 5 →
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
      dist y x ≤ L' * max (Sg st * S.rho (sel y)) (Sg st * S.rho (sel x)) →
      Sg st * S.rho (sel x) / (5 / 3) ≤ Sg st * S.rho (sel y) ∧
        Sg st * S.rho (sel y) ≤ 5 / 3 * (Sg st * S.rho (sel x)) := by
  fin_cases st
  · exact DP.circle_spec.radius_mcb
  · exact DP.edge_spec.radius_mcb
  · exact DP.slim_spec.radius_mcb

theorem small_pp (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        DP.stagePlane st x ≤ LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) := by
  fin_cases st
  · exact DP.circle_spec.small_pp
  · exact DP.edge_spec.small_pp
  · exact DP.slim_spec.small_pp

end BoundaryAugmentedPlaneModel

section Near

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}

theorem contributor_rho_ge (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} {ε : ℝ} (hε : 0 < ε) (hsg : 0 < Sg st) (hsgε : Sg st ≤ ε / 10000)
    {q qi : W.pieceInterior ⊤}
    (hxE : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloudEnlarged st)
    (hiE : (actualSlots S).stageProj st (S.boundaryOriginalMap qi.val) ∈
      (actualSlots S).stageCloudEnlarged st)
    (hd : dist ((actualSlots S).stageProj st (S.boundaryOriginalMap qi.val))
        ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) <
      80 * ε⁻¹ * DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap qi.val)) +
        8 * ε⁻¹ * DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))) :
    3 / 5 * S.rho q ≤ S.rho qi := by
  set x := (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) with hxdef
  set i := (actualSlots S).stageProj st (S.boundaryOriginalMap qi.val) with hidef
  have hρq := S.rho_pos q.val
  have hρqi := S.rho_pos qi.val
  by_cases hix : i = x
  · have h := DP.preimage_comparable st x hxE q qi rfl (hix ▸ rfl)
    linarith
  · have hsel := stageSel_spec DP.toBoundaryAugmentedData st
    let sel' : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤ :=
      fun y => if y = x then q else if y = i then qi else DP.stageSel st y
    have hsx : sel' x = q := ite_eq_left rfl
    have hsi : sel' i = qi := by
      change (if i = x then q else if i = i then qi else DP.stageSel st i) = qi
      rw [ite_eq_right hix, ite_eq_left rfl]
    have hsel' : ∀ y ∈ (actualSlots S).stageCloudEnlarged st,
        (actualSlots S).stageProj st (S.boundaryOriginalMap (sel' y).val) = y := by
      intro y hy
      by_cases h1 : y = x
      · rw [h1, hsx]
      · by_cases h2 : y = i
        · rw [h2, hsi]
        · change (actualSlots S).stageProj st (S.boundaryOriginalMap
            (if y = x then q else if y = i then qi else DP.stageSel st y).val) = y
          rw [ite_eq_right h1, ite_eq_right h2]
          exact hsel y hy
    have hri : DP.stageRadius st (Sg st) i ≤ 5 / 3 * (Sg st * S.rho qi) := by
      have h := DP.preimage_comparable st i hiE (DP.stageSel st i) qi (hsel i hiE) rfl
      change Sg st * S.rho (DP.stageSel st i) ≤ 5 / 3 * (Sg st * S.rho qi)
      nlinarith
    have hrx : DP.stageRadius st (Sg st) x ≤ 5 / 3 * (Sg st * S.rho q) := by
      have h := DP.preimage_comparable st x hxE (DP.stageSel st x) q (hsel x hxE) rfl
      change Sg st * S.rho (DP.stageSel st x) ≤ 5 / 3 * (Sg st * S.rho q)
      nlinarith
    have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
    have hM1 : Sg st * S.rho qi ≤ max (Sg st * S.rho qi) (Sg st * S.rho q) := le_max_left _ _
    have hM2 : Sg st * S.rho q ≤ max (Sg st * S.rho qi) (Sg st * S.rho q) := le_max_right _ _
    have hdist : dist i x ≤ 440 / 3 * ε⁻¹ * max (Sg st * S.rho (sel' i)) (Sg st * S.rho (sel' x)) := by
      rw [hsx, hsi]
      have h1 : 80 * ε⁻¹ * DP.stageRadius st (Sg st) i ≤
          80 * ε⁻¹ * (5 / 3 * max (Sg st * S.rho qi) (Sg st * S.rho q)) :=
        mul_le_mul_of_nonneg_left (hri.trans (by linarith)) (by positivity)
      have h2 : 8 * ε⁻¹ * DP.stageRadius st (Sg st) x ≤
          8 * ε⁻¹ * (5 / 3 * max (Sg st * S.rho qi) (Sg st * S.rho q)) :=
        mul_le_mul_of_nonneg_left (hrx.trans (by linarith)) (by positivity)
      have h3 : 80 * ε⁻¹ * (5 / 3 * max (Sg st * S.rho qi) (Sg st * S.rho q)) +
          8 * ε⁻¹ * (5 / 3 * max (Sg st * S.rho qi) (Sg st * S.rho q)) =
          440 / 3 * ε⁻¹ * max (Sg st * S.rho qi) (Sg st * S.rho q) := by ring
      linarith
    have hL : 440 / 3 * ε⁻¹ * Sg st ≤ 1 / 5 := by
      have h1 : ε⁻¹ * Sg st ≤ ε⁻¹ * (ε / 10000) := mul_le_mul_of_nonneg_left hsgε hεi.le
      have h2 : ε⁻¹ * (ε / 10000) = 1 / 10000 := by field_simp
      nlinarith
    have h := (DP.radius_mcb st sel' hsel' (440 / 3 * ε⁻¹) (by positivity) hL x hxE i hiE
      hdist).1
    rw [hsx, hsi] at h
    have h' : Sg st * (3 / 5 * S.rho q) ≤ Sg st * S.rho qi := by
      have : Sg st * S.rho q / (5 / 3) = Sg st * (3 / 5 * S.rho q) := by ring
      linarith
    exact le_of_mul_le_mul_left h' hsg

theorem stage_marker_near (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {st : Fin 3} {Kj : ℕ} {Ξ cw : ℝ}
    (σ : BoundaryStageSlot DP.toBoundaryAugmentedData st Kj Ξ (Sg st) cw)
    (hsg : 0 < Sg st) (hsgΞ : Sg st ≤ Ξ / 10000) :
    ∀ x ∈ (actualSlots S).stageCloud st,
      ∀ z ∈ ball x (Sg st * S.rho (DP.stageSel st x).val), ∀ q : W.Carrier,
        ((actualSlots S).stageQ st).starProjection (S.boundaryOriginalMap q) = x →
        ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 16 →
          S.markerCLM m
            (((actualSlots S).stageQ st).starProjection (σ.map z)) = 0 := by
  intro x hx z hz q hq m hm
  have hΔ : 0 < Δ := by linarith
  have hqx : ((actualSlots S).stageQ st).starProjection (S.boundaryOriginalMap q) ∈
      (actualSlots S).stageCloud st := by
    rw [hq]; exact hx
  have hint := interior_of_stageCloud hΔ st q hqx
  rcases hint with ⟨q', hq'⟩
  have hm' : S.rho (S.markerCentre m) < S.rho q'.val / 16 := by rw [hq']; exact hm
  have hq2 : (actualSlots S).stageProj st (S.boundaryOriginalMap q'.val) = x := by
    have h1 : (actualSlots S).stageProj st (S.boundaryOriginalMap q'.val) =
        (actualSlots S).stageProj st (S.boundaryOriginalMap q) :=
      congrArg (fun p => (actualSlots S).stageProj st (S.boundaryOriginalMap p)) hq'
    exact h1.trans ((DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ
      (Φ := actualSlots S) st) _).symm.trans hq)
  clear hm hq hqx hq'
  cases σ with
  | inactive hcore _ =>
    obtain ⟨q₀, hq₀, -⟩ := hx
    rw [hcore] at hq₀
    exact absurd hq₀ (Set.notMem_empty _)
  | active O =>
    have hε := O.eps_pos
    have hρq := S.rho_pos q'.val
    have hxE : (actualSlots S).stageProj st (S.boundaryOriginalMap q'.val) ∈
        (actualSlots S).stageCloudEnlarged st := by
      obtain ⟨q₀, hq₀, hx₀⟩ := hx
      rw [hq2]
      exact ⟨q₀, DP.cloud_subset st hq₀, hx₀⟩
    have hcontrib : ∀ i ∈ (actualSlots S).stageCloud st,
        (closedBall i (80 * Ξ⁻¹ * DP.stageRadius st (Sg st) i) ∩
          ball x (8 * Ξ⁻¹ * DP.stageRadius st (Sg st) x)).Nonempty →
        S.markerCLM m i = 0 ∧
          DP.stagePlane st i ≤ LinearMap.ker ((S.markerCLM m :
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) := by
      intro i hi hwin
      obtain ⟨qi, hqi, rfl⟩ := hi
      have hρqi := S.rho_pos qi.val
      obtain ⟨w, hw1, hw2⟩ := hwin
      have hd : dist ((actualSlots S).stageProj st (S.boundaryOriginalMap qi.val))
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q'.val)) <
          80 * Ξ⁻¹ * DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap qi.val)) +
            8 * Ξ⁻¹ * DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q'.val)) := by
        rw [hq2]
        have h1 := mem_closedBall.mp hw1
        have h2 := mem_ball.mp hw2
        calc _ ≤ dist w _ + dist w x := dist_triangle_left _ _ _
          _ < _ := by linarith
      have hcmp := contributor_rho_ge DP hε hsg hsgΞ hxE
        ⟨qi, DP.cloud_subset st hqi, rfl⟩ hd
      have hR := S.rho_pos (S.markerCentre m)
      refine ⟨?_, DP.small_pp st _ ⟨qi, hqi, rfl⟩ qi rfl m (by linarith [hm'])⟩
      rw [markerCLM_stageProj]
      split_ifs with htag
      · rw [S.markerCLM_boundaryOriginalMap]
        have hζ0 := S.markerCutoffW_nonneg hΔ m qi.val
        rcases hζ0.lt_or_eq with hpos | hzero
        · have hc := S.marker_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb m qi.val hpos
          linarith [hc.2]
        · rw [← hzero, mul_zero]
      · rfl
    have hker := (O.linear_kernel_of_cloud hx (S.markerCLM m) hcontrib).2.2.1 z hz
    change S.markerCLM m (((actualSlots S).stageQ st).starProjection (O.ambient z)) = 0
    rw [BoundaryInteriorSlots.starProjection_stageQ, markerCLM_stageProj]
    split_ifs
    · exact hker
    · rfl

theorem stage_marker_sel (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (st : Fin 3) :
    ∀ x ∈ (actualSlots S).stageCloud st,
      ((actualSlots S).stageQ st).starProjection
        (S.boundaryOriginalMap (DP.stageSel st x).val) = x := by
  intro x hx
  obtain ⟨q₀, hq₀, hx₀⟩ := hx
  have hxE : x ∈ (actualSlots S).stageCloudEnlarged st :=
    ⟨q₀, DP.cloud_subset st hq₀, hx₀⟩
  rw [BoundaryInteriorSlots.starProjection_stageQ]
  exact stageSel_spec DP.toBoundaryAugmentedData st x hxE

theorem stage_marker_loc (st : Fin 3)
    (y : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (hloc : ∀ p : W.Carrier, y p ∈ tsupport ((actualSlots S).cutoff st) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st) :
    ∀ q : W.Carrier, (actualSlots S).cutoff st (y q) ≠ 0 →
      ((actualSlots S).stageQ st).starProjection (S.boundaryOriginalMap q) ∈
        (actualSlots S).stageCloud st := by
  intro q hq
  obtain ⟨q', hq', hcore⟩ := hloc q (subset_tsupport _ (Function.mem_support.mpr hq))
  have h1 : (actualSlots S).stageProj st (S.boundaryOriginalMap q'.val) =
      (actualSlots S).stageProj st (S.boundaryOriginalMap q) :=
    congrArg (fun p => (actualSlots S).stageProj st (S.boundaryOriginalMap p)) hq'
  refine ⟨q', hcore, h1.trans ?_⟩
  exact (DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) _).symm

theorem markers_stage_one (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ : ℝ}
    (σ₀ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀)
    (hsg₀ : 0 < Sg 0) (hsgΞ₀ : Sg 0 ≤ Ξ₀ / 10000)
    (hloc₀ : ∀ p : W.Carrier,
      S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0)
    {E : ℝ} (hE : 0 ≤ E) (hE512 : E ≤ 1 / 512)
    (hcum : ∀ p : W.Carrier, ‖(actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) -
      S.boundaryOriginalMap p‖ ≤ E * S.rho p) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q)) =
        0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p)
          ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  let H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  have hadj (Φ : BoundaryInteriorSlots S) (st : Fin 3) (f : H → H) (y : H) :
      Φ.adjust st f y = adjustmentMap (Φ.stageQ st)
        (fun z => (Φ.stageQ st).starProjection (f z)) (Φ.cutoff st) y := rfl
  have hadj₀ := hadj (actualSlots S) 0 σ₀.map
  have key := stage_markers_one (H := H)
    (fun m => S.markerCLM m) (fun _ => norm_blockMarkerCLM_le _)
    (fun m => S.rho (S.markerCentre m)) (fun m => S.rho_pos _) S.rho
    S.markerCutoffW (S.markerCutoffW_nonneg hΔ) S.boundaryOriginalMap
    S.markerCLM_boundaryOriginalMap (S.marker_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb)
    ((actualSlots S).stageQ 0)
    (fun y => ((actualSlots S).stageQ 0).starProjection (σ₀.map y))
    (fun _ => Submodule.coe_mem _) ((actualSlots S).cutoff 0)
    (stage_marker_retained 0) ((actualSlots S).stageCloud 0)
    (fun x => (DP.stageSel 0 x).val)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 0) (stage_marker_full hΔ 0)
    (stage_marker_sel DP 0) hsg₀
    (stage_marker_loc 0 S.boundaryOriginalMap hloc₀)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₀ hsg₀ hsgΞ₀) hE hE512
    (fun q => by rw [← hadj₀]; exact hcum q)
  refine ⟨fun q m hm => ?_, fun m p hp z hz => ?_⟩
  · rw [hadj₀]
    exact key.1 q m hm
  · rw [hadj₀] at hz
    exact key.2 m p hp z hz

theorem markers_stage_two (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ Ξ₁ cw₁ : ℝ}
    (σ₀ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀)
    (σ₁ : BoundaryStageSlot DP.toBoundaryAugmentedData 1 Kj Ξ₁ (Sg 1) cw₁)
    (hsg₀ : 0 < Sg 0) (hsgΞ₀ : Sg 0 ≤ Ξ₀ / 10000) (hsg₁ : 0 < Sg 1) (hsgΞ₁ : Sg 1 ≤ Ξ₁ / 10000)
    (hloc₀ : ∀ p : W.Carrier,
      S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0)
    (hloc₁ : ∀ p : W.Carrier,
      (actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) ∈
        tsupport ((actualSlots S).cutoff 1) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 1)
    {e₁ : ℝ} (he₁ : e₁ ≤ 3 * Sg 1 / 10)
    (herr₁ : ∀ p : W.Carrier, ‖(actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) -
      S.boundaryOriginalMap p‖ ≤ e₁ * S.rho p)
    {E : ℝ} (hE : 0 ≤ E) (hE512 : E ≤ 1 / 512)
    (hcum : ∀ p : W.Carrier, ‖(actualSlots S).adjust 1 σ₁.map
      ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)) -
        S.boundaryOriginalMap p‖ ≤ E * S.rho p) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q)) =
        0) ∧
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q))) = 0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) ((actualSlots S).adjust 1 σ₁.map
          ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p))),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  let H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  have hadj (Φ : BoundaryInteriorSlots S) (st : Fin 3) (f : H → H) (y : H) :
      Φ.adjust st f y = adjustmentMap (Φ.stageQ st)
        (fun z => (Φ.stageQ st).starProjection (f z)) (Φ.cutoff st) y := rfl
  have hadj₀ := hadj (actualSlots S) 0 σ₀.map
  have hadj₁ := hadj (actualSlots S) 1 σ₁.map
  have hadj₂ (y : H) :=
    (hadj₁ ((actualSlots S).adjust 0 σ₀.map y)).trans
      (congrArg
        (adjustmentMap ((actualSlots S).stageQ 1)
          (fun z => ((actualSlots S).stageQ 1).starProjection (σ₁.map z))
          ((actualSlots S).cutoff 1)) (hadj₀ y))
  have hl₁ := stage_marker_loc 1 (fun p => (actualSlots S).adjust 0 σ₀.map
    (S.boundaryOriginalMap p)) hloc₁
  have key := stage_markers_two (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (fun m => S.markerCLM m) (fun _ => norm_blockMarkerCLM_le _)
    (fun m => S.rho (S.markerCentre m)) (fun m => S.rho_pos _) S.rho
    S.markerCutoffW (S.markerCutoffW_nonneg hΔ) S.boundaryOriginalMap
    S.markerCLM_boundaryOriginalMap (S.marker_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb)
    ((actualSlots S).stageQ 0) ((actualSlots S).stageQ 1)
    (fun y => ((actualSlots S).stageQ 0).starProjection (σ₀.map y))
    (fun y => ((actualSlots S).stageQ 1).starProjection (σ₁.map y))
    (fun _ => Submodule.coe_mem _) (fun _ => Submodule.coe_mem _)
    ((actualSlots S).cutoff 0) ((actualSlots S).cutoff 1)
    (stage_marker_retained 0) (stage_marker_retained 1)
    ((actualSlots S).stageCloud 0) ((actualSlots S).stageCloud 1)
    (fun x => (DP.stageSel 0 x).val) (fun x => (DP.stageSel 1 x).val)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 0)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 1)
    (stage_marker_full hΔ 0) (stage_marker_full hΔ 1)
    (stage_marker_sel DP 0) (stage_marker_sel DP 1) hsg₀ hsg₁ he₁
    (stage_marker_loc 0 S.boundaryOriginalMap hloc₀)
    (fun q hq => hl₁ q (by rw [hadj₀]; exact hq))
    (fun q => by rw [← hadj₀]; exact herr₁ q)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₀ hsg₀ hsgΞ₀)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₁ hsg₁ hsgΞ₁) hE hE512
    (fun q => by rw [← hadj₂]; exact hcum q)
  refine ⟨fun q a ha => ?_, fun q a ha => ?_, fun a p hp z hz => ?_⟩
  · rw [hadj₀]
    exact key.1 q a ha
  · rw [hadj₂]
    exact key.2.1 q a ha
  · rw [hadj₂] at hz
    exact key.2.2 a p hp z hz

theorem adjust_three_eq {Kj : ℕ} {Ξ₀ cw₀ Ξ₁ cw₁ Ξ₂ cw₂ : ℝ}
    {D : BoundaryAugmentedData S (actualSlots S)}
    (σ₀ : BoundaryStageSlot D 0 Kj Ξ₀ (Sg 0) cw₀)
    (σ₁ : BoundaryStageSlot D 1 Kj Ξ₁ (Sg 1) cw₁)
    (σ₂ : BoundaryStageSlot D 2 Kj Ξ₂ (Sg 2) cw₂)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).adjust 2 σ₂.map ((actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map y)) =
      adjustmentMap ((actualSlots S).stageQ 2)
        (fun z => ((actualSlots S).stageQ 2).starProjection (σ₂.map z))
        ((actualSlots S).cutoff 2)
        (adjustmentMap ((actualSlots S).stageQ 1)
          (fun z => ((actualSlots S).stageQ 1).starProjection (σ₁.map z))
          ((actualSlots S).cutoff 1)
          (adjustmentMap ((actualSlots S).stageQ 0)
            (fun z => ((actualSlots S).stageQ 0).starProjection (σ₀.map z))
            ((actualSlots S).cutoff 0) y)) :=
  rfl

theorem markers_stage_three (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ Ξ₁ cw₁ Ξ₂ cw₂ : ℝ}
    (σ₀ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀)
    (σ₁ : BoundaryStageSlot DP.toBoundaryAugmentedData 1 Kj Ξ₁ (Sg 1) cw₁)
    (σ₂ : BoundaryStageSlot DP.toBoundaryAugmentedData 2 Kj Ξ₂ (Sg 2) cw₂)
    (hsg₀ : 0 < Sg 0) (hsgΞ₀ : Sg 0 ≤ Ξ₀ / 10000) (hsg₁ : 0 < Sg 1) (hsgΞ₁ : Sg 1 ≤ Ξ₁ / 10000)
    (hsg₂ : 0 < Sg 2) (hsgΞ₂ : Sg 2 ≤ Ξ₂ / 10000)
    (hloc₀ : ∀ p : W.Carrier,
      S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0)
    (hloc₁ : ∀ p : W.Carrier,
      (actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) ∈
        tsupport ((actualSlots S).cutoff 1) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 1)
    (hloc₂ : ∀ p : W.Carrier,
      (actualSlots S).adjust 1 σ₁.map
          ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)) ∈
        tsupport ((actualSlots S).cutoff 2) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 2)
    {e₁ e₂ : ℝ} (he₁ : e₁ ≤ 3 * Sg 1 / 10) (he₂ : e₂ ≤ 3 * Sg 2 / 10)
    (herr₁ : ∀ p : W.Carrier, ‖(actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) -
      S.boundaryOriginalMap p‖ ≤ e₁ * S.rho p)
    (herr₂ : ∀ p : W.Carrier, ‖(actualSlots S).adjust 1 σ₁.map
      ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)) -
        S.boundaryOriginalMap p‖ ≤ e₂ * S.rho p)
    {E : ℝ} (hE : 0 ≤ E) (hE512 : E ≤ 1 / 512)
    (hcum : ∀ p : W.Carrier, ‖(actualSlots S).adjust 2 σ₂.map
      ((actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p))) -
        S.boundaryOriginalMap p‖ ≤ E * S.rho p) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q)) =
        0) ∧
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q))) = 0) ∧
    (∀ (q : W.Carrier) (m : S.MarkerIdx), S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m ((actualSlots S).adjust 2 σ₂.map
        ((actualSlots S).adjust 1 σ₁.map
          ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap q)))) = 0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) ((actualSlots S).adjust 2 σ₂.map
          ((actualSlots S).adjust 1 σ₁.map
            ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)))),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  let H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)
  have hall : ∀ st : Fin 3, ((actualSlots S).stageQ st).HasOrthogonalProjection :=
    fun st => inferInstance
  have hQ₀ : ((actualSlots S).stageQ 0).HasOrthogonalProjection := hall 0
  have hQ₁ : ((actualSlots S).stageQ 1).HasOrthogonalProjection := hall 1
  have hQ₂ : ((actualSlots S).stageQ 2).HasOrthogonalProjection := hall 2
  have hadj₀ : ∀ y : H, (actualSlots S).adjust 0 σ₀.map y =
      adjustmentMap ((actualSlots S).stageQ 0)
        (fun z => ((actualSlots S).stageQ 0).starProjection (σ₀.map z))
        ((actualSlots S).cutoff 0) y := fun y => rfl
  have hadj₁ : ∀ y : H, (actualSlots S).adjust 1 σ₁.map y =
      adjustmentMap ((actualSlots S).stageQ 1)
        (fun z => ((actualSlots S).stageQ 1).starProjection (σ₁.map z))
        ((actualSlots S).cutoff 1) y := fun y => rfl
  have hadj₂ : ∀ y : H, (actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map y) =
      adjustmentMap ((actualSlots S).stageQ 1)
        (fun z => ((actualSlots S).stageQ 1).starProjection (σ₁.map z))
        ((actualSlots S).cutoff 1)
        (adjustmentMap ((actualSlots S).stageQ 0)
          (fun z => ((actualSlots S).stageQ 0).starProjection (σ₀.map z))
          ((actualSlots S).cutoff 0) y) := fun y => (hadj₁ _).trans (congrArg _ (hadj₀ y))
  have hl₁ := stage_marker_loc 1 (fun p => (actualSlots S).adjust 0 σ₀.map
    (S.boundaryOriginalMap p)) hloc₁
  have hl₂ := stage_marker_loc 2 (fun p => (actualSlots S).adjust 1 σ₁.map
    ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p))) hloc₂
  have key := stage_markers_three
    (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (fun m => S.markerCLM m) (fun _ => norm_blockMarkerCLM_le _)
    (fun m => S.rho (S.markerCentre m)) (fun m => S.rho_pos _) S.rho
    S.markerCutoffW (S.markerCutoffW_nonneg hΔ) S.boundaryOriginalMap
    S.markerCLM_boundaryOriginalMap (S.marker_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb)
    ((actualSlots S).stageQ 0) ((actualSlots S).stageQ 1)
    ((actualSlots S).stageQ 2)
    (fun y => ((actualSlots S).stageQ 0).starProjection (σ₀.map y))
    (fun y => ((actualSlots S).stageQ 1).starProjection (σ₁.map y))
    (fun y => ((actualSlots S).stageQ 2).starProjection (σ₂.map y))
    (fun _ => Submodule.coe_mem _) (fun _ => Submodule.coe_mem _) (fun _ => Submodule.coe_mem _)
    ((actualSlots S).cutoff 0) ((actualSlots S).cutoff 1)
    ((actualSlots S).cutoff 2)
    (stage_marker_retained 0) (stage_marker_retained 1)
    (stage_marker_retained 2)
    ((actualSlots S).stageCloud 0) ((actualSlots S).stageCloud 1)
    ((actualSlots S).stageCloud 2)
    (fun x => (DP.stageSel 0 x).val) (fun x => (DP.stageSel 1 x).val)
    (fun x => (DP.stageSel 2 x).val)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 0)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 1)
    (stage_marker_support hΛ hΔ1 hΛΔ hV hβ1 hb 2)
    (stage_marker_full hΔ 0) (stage_marker_full hΔ 1) (stage_marker_full hΔ 2)
    (stage_marker_sel DP 0) (stage_marker_sel DP 1) (stage_marker_sel DP 2)
    hsg₀ hsg₁ hsg₂ he₁ he₂
    (stage_marker_loc 0 S.boundaryOriginalMap hloc₀)
    (fun q hq => hl₁ q (by
      rw [hadj₀]
      exact hq))
    (fun q hq => hl₂ q (by
      rw [hadj₂]
      exact hq))
    (fun q => by
      rw [← hadj₀]
      exact herr₁ q)
    (fun q => by
      rw [← hadj₂]
      exact herr₂ q)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₀ hsg₀ hsgΞ₀)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₁ hsg₁ hsgΞ₁)
    (stage_marker_near DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₂ hsg₂ hsgΞ₂) hE hE512
    (fun q => by rw [← adjust_three_eq σ₀ σ₁ σ₂]; exact hcum q)
  exact ⟨fun q a ha => by rw [hadj₀]; exact key.1 q a ha,
    fun q a ha => by rw [hadj₂]; exact key.2.1 q a ha,
    fun q a ha => by rw [adjust_three_eq σ₀ σ₁ σ₂]; exact key.2.2.1 q a ha,
    fun a p hp z hz => by rw [adjust_three_eq σ₀ σ₁ σ₂] at hz; exact key.2.2.2 a p hp z hz⟩

end Near

end DifferentialGeometry.Geometry.Collapse
