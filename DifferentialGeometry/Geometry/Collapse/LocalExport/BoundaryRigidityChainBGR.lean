import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRigidityContributorBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryActualSlot

/-!
# BCG04 on the boundary chain, part 2: A3b's value errors, exact isolation, (BI) (lane B-BCG-ROWS)

Blueprint `master207B.tex`, BCG04 (B:9132); frozen target E1 of
`docs/geometrization/chapter14/evidence/boundary/TargetsBoundary.lean.txt` (with the register clause
`0 ≤ Λ`, `1 ≤ Δ`, `1000000 * Δ * Λ < 1 / 100000` approved by the lead 2026-10-05 13:3x).

* `BoundaryStageSlot_BIF.stage_step_BGR`: one stage of the chain (active: CFS15's output; inactive:
  identity) — `‖Ψ_j z − z‖ ≤ ‖z − F_∂ p‖ + Ξ_jΣ_jρ(p)` and `J_b`-isolation for `ρ(p) > 20r_∂`.
* `BoundaryGaf02Chain.stageCloud_{zero,one,two}_of_tsupport_BGR`: the chain's CFS31 bindings with
  the stage-core inclusion (A0a's `⊇`) put `π_j F_∂ p` into the stage cloud.
* `BoundaryGaf02Chain.chain_steps_BGR`: `‖g_j − F_∂‖ < c_{j−1}ρ` (tube membership at every stage)
  and `ρ > 20r_∂ ⟹ J_b g_j = 0`.
* **`BoundaryGaf02Chain.bcg04_kernel_BGR`**: E1's three clauses on any slot with the stage-core
  inclusion; `bcg04_BI_BGR`: BCG06's (BI)
  premise at
  `C.E` with `ε_∂ = 20c₃r_∂`; `markerPair_eq_chainBoundary_BGR` (review 72 D72-5: physical units).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian GC.MetricGeometry
open DifferentialGeometry GC.Endpoint DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2
variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
namespace BoundaryStageSlot_BIF

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ}
  {Γc Γe Γs ec ee es : ℝ} {Sg : Fin 3 → ℝ} {Kj : ℕ}

section StageStepAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

/-- Value half of the generic active-stage step (A3b): a general reusable form. -/
private theorem stage_step_value_aux_BGR
    (O : Cfs15StageOutput k K ε cw S T r P) (Q : Submodule ℝ H)
    (ψ : H → ℝ) (hψ : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (ℓ : H →L[ℝ] ℝ) {σ : ℝ}
    (hr : ∀ y ∈ S, r y = σ * ℓ y) (u z : H) {l : ℝ} (hℓu : ℓ (Q.starProjection u) = l)
    (hloc : z ∈ tsupport ψ → Q.starProjection u ∈ S) (hz : ‖z - u‖ < σ * l)
    (F : H → H)
    (hF : F = adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ) :
    ‖F z - z‖ ≤ ‖z - u‖ + ε * (σ * l) := by
  subst hF
  have hε : 0 < ε := O.eps_pos
  have hσl : 0 < σ * l := lt_of_le_of_lt (norm_nonneg _) hz
  by_cases hz0 : z ∈ tsupport ψ
  · have hx : Q.starProjection u ∈ S := hloc hz0
    have hrx : r (Q.starProjection u) = σ * l := by rw [hr _ hx, hℓu]
    have hdist : dist (Q.starProjection z) (Q.starProjection u) ≤ ‖z - u‖ := by
      rw [dist_eq_norm, ← map_sub]
      exact Submodule.norm_starProjection_apply_le _ _
    have hw : Q.starProjection z ∈ ball (Q.starProjection u) (r (Q.starProjection u)) := by
      rw [mem_ball, hrx]
      exact lt_of_le_of_lt hdist hz
    have hvalue := O.adjust_value_le_BGR Q ψ hψ hx hw
    rw [hrx] at hvalue
    exact le_of_le_of_eq (hvalue.trans (add_le_add le_rfl hdist)) (add_comm _ _)
  · have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz0
    have hid : adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z = z := by
      rw [adjustmentMap_apply, h0, zero_smul, add_zero]
    rw [hid]
    simp only [sub_self, norm_zero]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hε.le hσl.le)

/-- Isolation half of the generic active-stage step (BCG04): a general reusable form. -/
private theorem stage_step_isolation_aux_BGR {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (O : Cfs15StageOutput k K ε cw S T r P) (Q : Submodule ℝ H)
    (J : H →L[ℝ] F') (hQJ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F'))
    (ψ : H → ℝ) (ℓ : H →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) {σ : ℝ}
    (hσε : σ ≤ ε / 10000) (hr : ∀ y ∈ S, r y = σ * ℓ y) (hℓS : ∀ y ∈ S, 0 ≤ ℓ y)
    {rd : ℝ} (hcontrib : ∀ y ∈ S, 3 * rd ≤ ℓ y →
      J y = 0 ∧ P y ≤ LinearMap.ker (J : H →ₗ[ℝ] F'))
    (u z : H) {l : ℝ} (hℓu : ℓ (Q.starProjection u) = l)
    (hloc : z ∈ tsupport ψ → Q.starProjection u ∈ S) (hz : ‖z - u‖ < σ * l)
    (F : H → H)
    (hF : F = adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ) :
    20 * rd < l → J z = 0 → J (F z) = 0 := by
  subst hF
  intro hρ hJ
  have hε : 0 < ε := O.eps_pos
  have hσl : 0 < σ * l := lt_of_le_of_lt (norm_nonneg _) hz
  by_cases hz0 : z ∈ tsupport ψ
  · have hx : Q.starProjection u ∈ S := hloc hz0
    have hrx : r (Q.starProjection u) = σ * l := by rw [hr _ hx, hℓu]
    have hdist : dist (Q.starProjection z) (Q.starProjection u) ≤ ‖z - u‖ := by
      rw [dist_eq_norm, ← map_sub]
      exact Submodule.norm_starProjection_apply_le _ _
    have hw : Q.starProjection z ∈ ball (Q.starProjection u) (r (Q.starProjection u)) := by
      rw [mem_ball, hrx]
      exact lt_of_le_of_lt hdist hz
    refine O.adjustment_level_BLOC Q J hQJ ψ (x := Q.starProjection u) hJ fun _ => ⟨hx, hw, ?_⟩
    intro y hyI hwin
    have hy : y ∈ S := O.I_subset hyI
    obtain ⟨v, hv1, hv2⟩ := hwin
    have hdyx : dist y (Q.starProjection u) ≤ 80 * ε⁻¹ * (σ * ℓ y) + 8 * ε⁻¹ * (σ * l) := by
      have h1 : dist v y ≤ 80 * ε⁻¹ * r y := mem_closedBall.mp hv1
      have h2 : dist v (Q.starProjection u) < 8 * ε⁻¹ * r (Q.starProjection u) := mem_ball.mp hv2
      rw [hr y hy] at h1
      rw [hrx] at h2
      exact (dist_triangle_left y (Q.starProjection u) v).trans (add_le_add h1 h2.le)
    have hlip : |ℓ y - l| ≤ dist y (Q.starProjection u) := by
      rw [← hℓu, ← map_sub, dist_eq_norm, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
    have hl0 : 0 ≤ l := by rw [← hℓu]; exact hℓS _ hx
    have hσ : 0 < σ := lt_of_not_ge fun h =>
      (not_le_of_gt hσl) (mul_nonpos_of_nonpos_of_nonneg h hl0)
    have hscale : 99 / 100 * l ≤ ℓ y :=
      window_scale_ge_BGR hε hσ hσε hl0 (hℓS y hy) hdyx hlip
    have hthreshold : 3 * rd ≤ 99 / 100 * l := by
      linarith only [hρ, hl0]
    exact hcontrib y hy (hthreshold.trans hscale)
  · have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz0
    have hid : adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z = z := by
      rw [adjustmentMap_apply, h0, zero_smul, add_zero]
    rw [hid]
    exact hJ

end StageStepAux

/-- **One stage of the boundary chain** (A3b's value step and BCG04's isolation step): for an
input `z` within `Σ_j ρ(p)` of `F_∂ p`, whose cutoff support localizes `π_j F_∂ p` into the stage
cloud, `‖Ψ_j z − z‖ ≤ ‖z − F_∂ p‖ + Ξ_jΣ_jρ(p)`; if moreover `ρ(p) > 20r_∂` and `J_b z = 0`, then
`J_b(Ψ_j z) = 0` (every window contributor has `J_b y = 0`, `L_y ≤ ker J_b`). -/
theorem stage_step_BGR (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es)
    {st : Fin 3} {Ξs cws : ℝ} (sl : BoundaryStageSlot_BIF D st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hSgΞ : Sg st ≤ Ξs / 10000) (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (i : Fin S.packet.cusp.count)
    (p : W.Carrier) (z : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
    (hloc : z ∈ tsupport (Φ.cutoff st) →
      Φ.stageProj st (S.boundaryOriginalMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - S.boundaryOriginalMap p‖ < Sg st * S.rho p) :
    ‖Φ.adjust st sl.map z - z‖ ≤ ‖z - S.boundaryOriginalMap p‖ + Ξs * (Sg st * S.rho p) ∧
      (20 * rd < S.rho p → S.boundaryBlockCLM_BAUGC i z = 0 →
        S.boundaryBlockCLM_BAUGC i (Φ.adjust st sl.map z) = 0) := by
  cases sl with
  | inactive hcore henl =>
    have hid : Φ.adjust st (BoundaryStageSlot_BIF.map (.inactive hcore henl :
        BoundaryStageSlot_BIF D st Kj Ξs (Sg st) cws)) = id := Φ.adjust_id st
    rw [hid]
    refine ⟨?_, fun _ hz0 => hz0⟩
    simp only [id, sub_self, norm_zero]
    have hσl : 0 < Sg st * S.rho p := lt_of_le_of_lt (norm_nonneg _) hz
    positivity
  | active O =>
    have hπ := Φ.starProjection_stageQ_BGR st
    have hπ' : ∀ v, (Φ.stageQ st).starProjection v = Φ.stageProj st v :=
      fun v => DFunLike.congr_fun hπ v
    have hℓx : S.scaleMarker_BIF (Φ.stageProj st (S.boundaryOriginalMap p)) = S.rho p := by
      rw [Φ.scaleMarker_stageProj_BGR (D.scale_kept_BGR hc he hs st)]
      exact S.scaleMarker_boundaryOriginalMap_BIF p
    have hℓS : ∀ y ∈ Φ.stageCloud st, 0 ≤ S.scaleMarker_BIF y := fun y hy => by
      have h1 := D.stageRadius_eq_BGR hc he hs st 1 hy
      unfold BoundaryAugmentedData.stageRadius at h1
      rw [one_mul, one_mul] at h1
      rw [← h1]
      exact (S.rho_pos _).le
    have hr : ∀ y ∈ Φ.stageCloud st,
        D.stageRadius st (Sg st) y = Sg st * S.scaleMarker_BIF y :=
      fun y hy => D.stageRadius_eq_BGR hc he hs st (Sg st) hy
    have hcontrib : ∀ y ∈ Φ.stageCloud st, 3 * rd ≤ S.scaleMarker_BIF y →
        S.boundaryBlockCLM_BAUGC i y = 0 ∧
          D.stagePlane st y ≤ LinearMap.ker ((S.boundaryBlockCLM_BAUGC i :
            BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ]
              WithLp 2 (ℝ² × ℝ)) : BoundaryAmbient_BIF S.IntTag_BAUGA
                (Fin S.packet.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) :=
      fun y hy hρ => D.contributor_boundary_zero_BGR hc he hs hrd hprem hΛ hΔ hΛΔ st hy hρ i
    have hloc' : z ∈ tsupport (Φ.cutoff st) →
        (Φ.stageQ st).starProjection (S.boundaryOriginalMap p) ∈ Φ.stageCloud st :=
      fun h => (hπ' (S.boundaryOriginalMap p)).symm ▸ hloc h
    have hℓx' : S.scaleMarker_BIF ((Φ.stageQ st).starProjection (S.boundaryOriginalMap p)) =
        S.rho p := (hπ' (S.boundaryOriginalMap p)).symm ▸ hℓx
    have hv := stage_step_value_aux_BGR O (Φ.stageQ st) (Φ.cutoff st) hψ
      S.scaleMarker_BIF hr (S.boundaryOriginalMap p) z hℓx' hloc' hz
      (Φ.adjust st (BoundaryStageSlot_BIF.map (.active O))) rfl
    have hi := stage_step_isolation_aux_BGR O (Φ.stageQ st) (S.boundaryBlockCLM_BAUGC i)
      (Φ.orthogonal_stageQ_le_ker_BGR st i) (Φ.cutoff st) S.scaleMarker_BIF
      (norm_blockMarkerCLM_le _) hSgΞ hr hℓS hcontrib
      (S.boundaryOriginalMap p) z hℓx' hloc' hz
      (Φ.adjust st (BoundaryStageSlot_BIF.map (.active O))) rfl
    exact ⟨hv, hi⟩
end BoundaryStageSlot_BIF

namespace BoundarySupply

/-- `J_b F_∂ = 0` off the small scales (`ρ ≥ r_∂`). -/
theorem boundaryBlock_original_eq_zero_BGR (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b'
    s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (i : Fin S.packet.cusp.count) {p : W.Carrier} (hp : rd ≤ S.rho p) :
    S.boundaryBlockCLM_BAUGC i (S.boundaryOriginalMap p) = 0 := by
  change S.boundaryOriginalMap p (Sum.inr i) = 0
  rw [BoundarySupplyCore.boundaryOriginalMap_boundary_block,
    S.toBoundarySupplyCore.block_eq_zero_of_le_rho_BGR hrd hprem i hp, map_zero]

end BoundarySupply

namespace BoundaryGaf02Chain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) {Γc Γe Γs ec ee es : ℝ}

/-- `(u_b, v_b) = J_b(C.E)` in physical units is BCG6-K's pair (review 72, D72-5). -/
theorem markerPair_eq_chainBoundary_BGR (i : Fin S.packet.cusp.count) (x : W.Carrier) :
    C.markerPair i x = (chainBoundaryU_BCG6K C.E i x, chainBoundaryV_BCG6K C.E i x) :=
  rfl

include C in
/-- **Stage-`0` localization** (CFS31 binding + the stage-core inclusion A0a): if `F_∂ p` is in the
closed support of `ψ₀`, then `π₀ F_∂ p` is in the circle stage cloud. -/
theorem stageCloud_zero_of_tsupport_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : S.boundaryOriginalMap p ∈ tsupport (Φ.cutoff 0)) :
    Φ.stageProj 0 (S.boundaryOriginalMap p) ∈ Φ.stageCloud 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨q, hq, j, hj, hd, hη⟩ := C.cutoff_bindings.1.2.2.2.1 p h
  have hj' : j ∈ S.family.circle.finite_centres.toFinset :=
    S.family.circle.finite_centres.mem_toFinset.mpr hj
  have hmem : q ∈ S.markerCore7_BAUGC (Sum.inl ⟨j, hj'⟩) := ⟨hd, by linarith⟩
  exact ⟨q, hcore 0 (Set.mem_iUnion₂.mpr ⟨Sum.inl ⟨j, hj'⟩, rfl, hmem⟩),
    congrArg (fun y => Φ.stageProj 0 (S.boundaryOriginalMap y)) hq⟩

/-- **Stage-`1` localization**: `g₁ p ∈ tsupport ψ₁ ⟹ π₁ F_∂ p` is in the edge stage cloud. -/
theorem stageCloud_one_of_tsupport_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₁ p ∈ tsupport (Φ.cutoff 1)) :
    Φ.stageProj 1 (S.boundaryOriginalMap p) ∈ Φ.stageCloud 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨q, hq, j, hj, hd, hη, ht⟩ := C.cutoff_bindings.2.1.2.2.2.1 p h
  have hj' : j ∈ S.family.edgeB.finite_centres.toFinset :=
    S.family.edgeB.finite_centres.mem_toFinset.mpr hj
  have hmem : q ∈ S.markerCore7_BAUGC (Sum.inr (Sum.inr ⟨j, hj'⟩)) := ⟨hd, hη.le, ht.le⟩
  exact ⟨q, hcore 1 (Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr ⟨j, hj'⟩), rfl, hmem⟩),
    congrArg (fun y => Φ.stageProj 1 (S.boundaryOriginalMap y)) hq⟩

/-- **Stage-`2` localization**: `g₂ p ∈ tsupport ψ₂ ⟹ π₂ F_∂ p` is in the slim stage cloud. -/
theorem stageCloud_two_of_tsupport_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₂ p ∈ tsupport (Φ.cutoff 2)) :
    Φ.stageProj 2 (S.boundaryOriginalMap p) ∈ Φ.stageCloud 2 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hB := C.cutoff_bindings
  simp only [BoundaryGaf02Chain.g₂, BoundaryGaf02Chain.g₁, BoundaryGaf02Chain.Ψ,
    Function.comp_apply] at h
  obtain ⟨q, hq, j, hj, hd, hη⟩ := hB.2.2.2.2.2.1 p h
  have hη' : |S.slimEta_BIF j q| ≤ 7 * (100000 * Δ) := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num]
    exact hη.le
  have hq_core : q ∈ ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = 2},
      S.markerCore7_BAUGC m :=
    mem_actualSlots_stageCore_slim_BAUGD S hj hd hη'
  exact ⟨q, hcore 2 hq_core,
    congrArg (fun y => Φ.stageProj 2 (S.boundaryOriginalMap y)) hq⟩

include C in
/-- **A3b with BCG04's isolation along the chain** (value errors `‖g_j − F_∂‖ < c_jρ` in the
ORIGINAL metric of `H^∂`, tube membership at every stage, and exact isolation `ρ > 20r_∂ ⟹ J_b g_j =
0`). -/
theorem chain_steps_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (i : Fin S.packet.cusp.count) (p : W.Carrier) :
    ‖C.g₁ p - S.boundaryOriginalMap p‖ < c 0 * S.rho p ∧
      ‖C.g₂ p - S.boundaryOriginalMap p‖ < c 1 * S.rho p ∧
      ‖C.E p - S.boundaryOriginalMap p‖ < c 2 * S.rho p ∧
      (20 * rd < S.rho p → S.boundaryBlockCLM_BAUGC i (C.g₁ p) = 0 ∧
        S.boundaryBlockCLM_BAUGC i (C.g₂ p) = 0 ∧ S.boundaryBlockCLM_BAUGC i (C.E p) = 0) := by
  obtain ⟨hj, h0, -, -, -, hc01, h1, -, -, -, hc12, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -, -, hSΞ0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -, -, hSΞ1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -, -, hSΞ2, -⟩ := hj 2
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hρ := S.rho_pos p
  -- stage 0
  have hz0 : ‖S.boundaryOriginalMap p - S.boundaryOriginalMap p‖ < Sg 0 * S.rho p := by
    rw [sub_self, norm_zero]; positivity
  have st0 := (C.slot 0).stage_step_BGR hc he hs hΞ0 hSΞ0 hψ0 hrd hprem hΛ hΔ hΛΔ i p
    (S.boundaryOriginalMap p) (C.stageCloud_zero_of_tsupport_BGR hcore p) hz0
  have hg1 : Φ.adjust 0 (C.slot 0).map (S.boundaryOriginalMap p) = C.g₁ p := rfl
  rw [hg1, sub_self, norm_zero, zero_add] at st0
  have hx0 : 0 < Ξ 0 * Sg 0 := mul_pos hΞ0 hS0
  have hc0 : 0 < c 0 := by linarith only [hx0, h0]
  have he0 : ‖C.g₁ p - S.boundaryOriginalMap p‖ < c 0 * S.rho p := by
    have h3 : Ξ 0 * Sg 0 * S.rho p < c 0 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [hx0, h0]) hρ
    have st01 := st0.1
    linarith only [st01, h3]
  -- stage 1
  have hz1 : ‖C.g₁ p - S.boundaryOriginalMap p‖ < Sg 1 * S.rho p := by
    have h3 : c 0 * S.rho p < Sg 1 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [hc01, hS1]) hρ
    linarith only [h3, he0]
  have st1 := (C.slot 1).stage_step_BGR hc he hs hΞ1 hSΞ1 hψ1 hrd hprem hΛ hΔ hΛΔ i p
    (C.g₁ p) (C.stageCloud_one_of_tsupport_BGR hcore p) hz1
  have hg2 : Φ.adjust 1 (C.slot 1).map (C.g₁ p) = C.g₂ p := rfl
  rw [hg2] at st1
  have hΞc0 : 0 ≤ Ξ 1 * c 0 := mul_nonneg hΞ1.le hc0.le
  have hΞS1 : 0 ≤ Ξ 1 * Sg 1 := (mul_pos hΞ1 hS1).le
  have hc1 : c 0 < c 1 := by linarith only [h1, hΞc0, hΞS1, hc0]
  have he1 : ‖C.g₂ p - S.boundaryOriginalMap p‖ < c 1 * S.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.g₂ p) (C.g₁ p) (S.boundaryOriginalMap p)
    have hb : (2 * c 0 + Ξ 1 * Sg 1) * S.rho p < c 1 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h1, hΞc0, hΞS1]) hρ
    have st11 := st1.1
    linarith only [htri, st11, he0, hb]
  -- stage 2
  have hz2 : ‖C.g₂ p - S.boundaryOriginalMap p‖ < Sg 2 * S.rho p := by
    have h3 : c 1 * S.rho p < Sg 2 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [hc12, hS2]) hρ
    linarith only [h3, he1]
  have st2 := (C.slot 2).stage_step_BGR hc he hs hΞ2 hSΞ2 hψ2 hrd hprem hΛ hΔ hΛΔ i p
    (C.g₂ p) (C.stageCloud_two_of_tsupport_BGR hcore p) hz2
  have hg3 : Φ.adjust 2 (C.slot 2).map (C.g₂ p) = C.E p := rfl
  rw [hg3] at st2
  have hc1p : 0 < c 1 := lt_trans hc0 hc1
  have hΞc1 : 0 ≤ Ξ 2 * c 1 := mul_nonneg hΞ2.le hc1p.le
  have hΞS2 : 0 ≤ Ξ 2 * Sg 2 := (mul_pos hΞ2 hS2).le
  have he2 : ‖C.E p - S.boundaryOriginalMap p‖ < c 2 * S.rho p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (C.E p) (C.g₂ p) (S.boundaryOriginalMap p)
    have hb : (2 * c 1 + Ξ 2 * Sg 2) * S.rho p < c 2 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [h2, hΞc1, hΞS2]) hρ
    have st21 := st2.1
    linarith only [htri, st21, he1, hb]
  refine ⟨he0, he1, he2, fun hρ20 => ?_⟩
  have hJ0 := S.boundaryBlock_original_eq_zero_BGR hrd hprem i (p := p)
    (by linarith only [hρ20, hrd])
  have hJ1 := st0.2 hρ20 hJ0
  have hJ2 := st1.2 hρ20 hJ1
  exact ⟨hJ1, hJ2, st2.2 hρ20 hJ2⟩

include C in
/-- **BCG04 (BI) on the boundary chain, kernel form** (frozen target E1 of
`TargetsBoundary.lean.txt` on any slot `Φ` whose stage cores contain the threshold-`7` marker cores
— A0a's `⊇` — and any augmented data `D` with BAUG-C's plane spec on the three tables; the register
clause `0 ≤ Λ`, `1 ≤ Δ`, `10⁶ΔΛ < 10⁻⁵` approved by the lead 2026-10-05): exact isolation
`ρ(p) > 20r_∂ ⟹ J_b g_j(p) = J_b F_∂(p) = 0`, `|J_b(g_j − F_∂)| < 20c₃r_∂` componentwise everywhere
(`c₃ = c 2`), and on the segment `[F_∂ p, E p]`. -/
theorem bcg04_kernel_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord_BC7C i (C.stage k p) = (0, 0) ∧
        S.packet.toBoundaryCollarPacket.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord_BC7C i (C.stage k p)).1 -
          (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i (C.stage k p)).2 -
          (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.packet.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.E p),
      |(augmentedBoundaryCoord_BC7C i z).1 - (S.packet.toBoundaryCollarPacket.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i z).2 - (S.packet.toBoundaryCollarPacket.block i p).2| <
          20 * c 2 * rd := by
  obtain ⟨hj, h0, -, -, -, -, h1, -, -, -, -, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 : 0 < c 0 := by
    have := mul_pos hΞ0 hS0
    linarith only [this, h0]
  have hc01 : c 0 ≤ c 1 := by
    have := mul_nonneg hΞ1.le hc0.le
    have := (mul_pos hΞ1 hS1).le
    linarith only [h1, this, hc0, ‹0 ≤ Ξ 1 * c 0›]
  have hc12 : c 1 ≤ c 2 := by
    have := mul_nonneg hΞ2.le (hc0.trans_le hc01).le
    have := (mul_pos hΞ2 hS2).le
    linarith only [h2, this, hc0, hc01, ‹0 ≤ Ξ 2 * c 1›]
  have hc2 : 0 < c 2 := by linarith only [hc0, hc01, hc12]
  have hsteps := fun i p => C.chain_steps_BGR hcore hc he hs hrd hprem hΛ hΔ hΛΔ i p
  have hblock : ∀ (i : Fin S.packet.cusp.count) (p : W.Carrier),
      S.packet.toBoundaryCollarPacket.block i p =
        augmentedBoundaryCoord_BC7C i (S.boundaryOriginalMap p) := fun i p =>
    (S.augmentedBoundaryCoord_boundaryOriginalMap_BIF p i).symm
  -- clause 1
  have cl1 : ∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord_BC7C i (C.stage k p) = (0, 0) ∧
        S.packet.toBoundaryCollarPacket.block i p = (0, 0) := by
    intro k i p hρ
    have hρ' : rd ≤ S.rho p := by linarith only [hρ, hrd]
    have hb := S.toBoundarySupplyCore.block_eq_zero_of_le_rho_BGR hrd hprem i hρ'
    have hJ0 := S.boundaryBlock_original_eq_zero_BGR hrd hprem i hρ'
    obtain ⟨hJ1, hJ2, hJ3⟩ := (hsteps i p).2.2.2 hρ
    refine ⟨?_, hb⟩
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun k => Fin.cases ?_ (fun k => Fin.elim0 k) k) k) k) k
    · exact augmentedBoundaryCoord_eq_zero_BGR hJ0
    · exact augmentedBoundaryCoord_eq_zero_BGR hJ1
    · exact augmentedBoundaryCoord_eq_zero_BGR hJ2
    · exact augmentedBoundaryCoord_eq_zero_BGR hJ3
  -- the stage distances at small scales
  have hdist : ∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier), S.rho p ≤ 20 * rd →
      ‖C.stage k p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd := by
    intro k i p hρ
    have hρp := S.rho_pos p
    have hm : c 2 * S.rho p ≤ c 2 * (20 * rd) := mul_le_mul_of_nonneg_left hρ hc2.le
    obtain ⟨he0, he1, he2, -⟩ := hsteps i p
    have hm0 : c 0 * S.rho p ≤ c 2 * S.rho p :=
      mul_le_mul_of_nonneg_right (hc01.trans hc12) hρp.le
    have hm1 : c 1 * S.rho p ≤ c 2 * S.rho p := mul_le_mul_of_nonneg_right hc12 hρp.le
    have hpos : 0 < 20 * c 2 * rd := by positivity
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun k => Fin.cases ?_ (fun k => Fin.elim0 k) k) k) k) k
    · change ‖S.boundaryOriginalMap p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
      rw [sub_self, norm_zero]
      exact hpos
    · change ‖C.g₁ p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
      linarith only [he0, hm0, hm]
    · change ‖C.g₂ p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
      linarith only [he1, hm1, hm]
    · change ‖C.E p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
      linarith only [he2, hm]
  -- clause 2
  have cl2 : ∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord_BC7C i (C.stage k p)).1 -
          (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i (C.stage k p)).2 -
          (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd := by
    intro k i p
    have hpos : 0 < 20 * c 2 * rd := by positivity
    by_cases hρ : 20 * rd < S.rho p
    · obtain ⟨h1', h2'⟩ := cl1 k i p hρ
      rw [h1', h2']
      simp only [sub_self, abs_zero]
      exact ⟨hpos, hpos⟩
    · have hd := hdist k i p (not_lt.mp hρ)
      rw [hblock]
      exact ⟨(abs_augmentedBoundaryCoord_fst_sub_le_BGR _ _ i).trans_lt hd,
        (abs_augmentedBoundaryCoord_snd_sub_le_BGR _ _ i).trans_lt hd⟩
  refine ⟨cl1, cl2, fun i p z hz => ?_⟩
  obtain ⟨a, bb, ha, hbb, hab, rfl⟩ := hz
  have h3 := cl2 3 i p
  change |(augmentedBoundaryCoord_BC7C i (C.E p)).1 -
      (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
    |(augmentedBoundaryCoord_BC7C i (C.E p)).2 -
      (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd at h3
  rw [hblock] at h3 ⊢
  have key : ∀ L : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ,
      L (a • S.boundaryOriginalMap p + bb • C.E p) - L (S.boundaryOriginalMap p) =
        bb * (L (C.E p) - L (S.boundaryOriginalMap p)) := by
    intro L
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show a = 1 - bb by linarith only [hab]]
    ring
  have hU := key (chainBoundaryUCLM_BCG6K i)
  have hV := key (blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inr i))
  have hb1 : bb ≤ 1 := by linarith only [ha, hab]
  refine ⟨?_, ?_⟩
  · change |chainBoundaryUCLM_BCG6K i (a • S.boundaryOriginalMap p + bb • C.E p) -
      chainBoundaryUCLM_BCG6K i (S.boundaryOriginalMap p)| < 20 * c 2 * rd
    rw [hU, abs_mul, abs_of_nonneg hbb]
    have h31 : |chainBoundaryUCLM_BCG6K i (C.E p) -
        chainBoundaryUCLM_BCG6K i (S.boundaryOriginalMap p)| < 20 * c 2 * rd := h3.1
    calc bb * |chainBoundaryUCLM_BCG6K i (C.E p) -
          chainBoundaryUCLM_BCG6K i (S.boundaryOriginalMap p)| ≤
          1 * |chainBoundaryUCLM_BCG6K i (C.E p) -
            chainBoundaryUCLM_BCG6K i (S.boundaryOriginalMap p)| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      _ < 20 * c 2 * rd := by rw [one_mul]; exact h31
  · change |blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
        (Sum.inr i) (a • S.boundaryOriginalMap p + bb • C.E p) -
      blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
        (Sum.inr i) (S.boundaryOriginalMap p)| < 20 * c 2 * rd
    rw [hV, abs_mul, abs_of_nonneg hbb]
    have h32 : |blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
        (Sum.inr i) (C.E p) - blockMarkerCLM
          (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inr i)
          (S.boundaryOriginalMap p)| < 20 * c 2 * rd := h3.2
    calc bb * |blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
          (Sum.inr i) (C.E p) - blockMarkerCLM
            (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inr i)
            (S.boundaryOriginalMap p)| ≤
          1 * |blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
            (Sum.inr i) (C.E p) - blockMarkerCLM
              (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inr i)
              (S.boundaryOriginalMap p)| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      _ < 20 * c 2 * rd := by rw [one_mul]; exact h32


include C in
/-- **BCG06's (BI) premise from E1** (review 72 D72-2 form): globally, `|u_b(E) − (P.block b).1| <
ε_∂` and `|v_b(E) − (P.block b).2| < ε_∂` with `ε_∂ = 20c₃r_∂`, against the ACTUAL block
`P.block b` (zero off the band). -/
theorem bcg04_BI_BGR
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx_BAUGC | S.markerStage_BAUGC m = st},
      S.markerCore7_BAUGC m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (i : Fin S.packet.cusp.count) (p : W.Carrier) :
    |(augmentedBoundaryCoord_BC7C i (C.E p)).1 -
        (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i (C.E p)).2 -
        (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd :=
  (C.bcg04_kernel_BGR hcore hc he hs hrd hprem hΛ hΔ hΛΔ).2.1 3 i p

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

