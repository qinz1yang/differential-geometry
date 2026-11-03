module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeClauses
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTransport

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

section GenericAxis

variable {τ : Type*} [Fintype τ]

def blockAxisCLM (t : τ) : BlockSpace (fun _ : τ => ℝ²) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => (z t).fst 0
      map_add' := fun z w => by simp
      map_smul' := fun r z => by simp } 1 (fun z => by
        rw [one_mul]
        calc ‖(z t).fst 0‖ ≤ ‖(z t).fst‖ := PiLp.norm_apply_le _ 0
          _ ≤ ‖z t‖ := WithLp.norm_fst_le _ _
          _ ≤ ‖z‖ := PiLp.norm_apply_le _ _)

theorem blockAxisCLM_apply (t : τ) (z : BlockSpace (fun _ : τ => ℝ²)) :
    blockAxisCLM t z = (z t).fst 0 :=
  rfl

theorem norm_blockAxisCLM_apply_le (t : τ) (z : BlockSpace (fun _ : τ => ℝ²)) :
    ‖blockAxisCLM t z‖ ≤ ‖z‖ := by
  rw [blockAxisCLM_apply]
  calc ‖(z t).fst 0‖ ≤ ‖(z t).fst‖ := PiLp.norm_apply_le _ 0
    _ ≤ ‖z t‖ := WithLp.norm_fst_le _ _
    _ ≤ ‖z‖ := PiLp.norm_apply_le _ _

end GenericAxis

private theorem edgeTable_scalar_seven_le_eight_BPE (d : ℝ) (hd : 0 < d) :
    7 * d ≤ 8 * d := by
  linarith only [hd]

private theorem edgeTable_scalar_mul_div_BPE (s r d : ℝ) :
    s * r / d = s / d * r := by
  ring

private theorem edgeTable_scalar_lower_scale_BPE (s r : ℝ) :
    s * r / (5 / 3) = s * (3 / 5 * r) := by
  ring

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf : S.EdgeIdx → S.IntTag → ℝ)

theorem stageCentres_one :
    S.stageCentres 1 = (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) :=
  rfl

open Classical in
def edgeStageModel (a : W.pieceInterior ⊤) : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.edgeB.centres then
    S.edgeModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩
      (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (cf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
  else 0

theorem edgeStageModel_comp {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres)) :
    ⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.edgeStageModel sgnf cf a =
      S.edgeModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
        (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (cf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) := by
  unfold edgeStageModel
  rw [dite_eq_left ha]
  rfl

open Classical in
def edgeStageOwn (a : W.pieceInterior ⊤) : BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.edgeB.centres then
    blockAxisCLM (.inr (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩))) else 0

theorem edgeStageOwn_of_mem {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres)) :
    S.edgeStageOwn a =
      blockAxisCLM (.inr (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩))) := by
  unfold edgeStageOwn
  rw [dite_eq_left ha]

theorem blockRestrict_interiorMapOn_apply (q : W.pieceInterior ⊤) (t : S.IntTag) :
    blockRestrict (S.stageTags 1) (S.interiorMapOn q) t =
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) (Sum.inl t) := by
  rw [← S.augIntProj_stageOne q, augIntProjCLM_apply]

theorem interiorMapOn_edge_block (i : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff i.1 q) = 1) :
    blockRestrict (S.stageTags 1) (S.interiorMapOn q) (.inr (.inr (.inl i))) =
      WithLp.toLp 2 ((S.rho i.1 * 1) • planeAxis (S.edgeEta i.1 q), S.rho i.1 * 1) := by
  rw [S.blockRestrict_interiorMapOn_apply q, S.edgeBlock_stageOne i q, hq]

theorem edgeTable_M
    (hM : ∀ i : S.EdgeIdx, ContDiff ℝ ∞ (S.edgeModelOf i (sgnf i) (cf i)) ∧
      ∀ u, ‖fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i)) u‖ ≤ egpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i))) u‖ ≤ egpGraphConst) :
    ∀ a ∈ S.stageCentres 1,
      ContDiff ℝ 2 (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.edgeStageModel sgnf cf a) ∧ ∀ u,
        ‖fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.edgeStageModel sgnf cf a) u‖ ≤ egpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (⇑(ContinuousLinearMap.id ℝ
          (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a)) u‖ ≤
            egpGraphConst := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageModel_comp sgnf cf ha']
  exact ⟨(hM _).1.of_le (by simp), (hM _).2⟩

theorem edgeStageOwn_norm_le_one_and_left_inverse (hΔ : 0 < Δ) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 1, (∀ z, ‖S.edgeStageOwn a z‖ ≤ ‖z‖) ∧
      (∀ u, S.edgeStageOwn a ((⇑(ContinuousLinearMap.id ℝ
        (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a) u) = u) ∧
      ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧
          S.edgeHeightRaw x ≤ 8 * Δ) →
        S.edgeStageOwn a ((S.rho a)⁻¹ • blockRestrict (S.stageTags 1)
          (S.interiorMapOn x)) = S.edgeEta a x := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageOwn_of_mem ha', S.edgeStageModel_comp sgnf cf ha']
  refine ⟨fun z => norm_blockAxisCLM_apply_le _ z, fun u => ?_, fun x hx => ?_⟩
  · rw [blockAxisCLM_apply, S.edgeModelOf_own]
    simp [planeAxis_apply]
  · have hc := S.edge_cutoff_eq_one hΔ ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ hx.1 hx.2.1
      hx.2.2
    rw [blockAxisCLM_apply, PiLp.smul_apply, S.interiorMapOn_edge_block _ hc]
    have hra := S.rho_pos a
    have hk : (S.rho a)⁻¹ * (S.rho a * S.edgeEta a x) = S.edgeEta a x := by
      rw [← mul_assoc, inv_mul_cancel₀ hra.ne', one_mul]
    simpa [planeAxis_apply] using hk

theorem edgeTable_Q :
    ∀ a ∈ S.stageCentres 1, ∀ u,
      blockRestrict (S.stageTags 1) ((⇑(ContinuousLinearMap.id ℝ
        (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a) u) =
        (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.edgeStageModel sgnf cf a) u := by
  intro a ha u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageModel_comp sgnf cf ha']
  exact S.edgeModelOf_blockRestrict _ _ _ u

theorem edgeStageModel_value_derivative_close {eg : ℝ}
    (hTG : ∀ i : S.EdgeIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 100 * Δ * S.rho i.1) →
      |S.edgeEta i.1 x| ≤ 8 * Δ → S.edgeHeightRaw x ≤ 8 * Δ →
      ‖(S.rho i.1)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
        S.edgeModelOf i (sgnf i) (cf i) (S.edgeEta i.1 x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
          fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i)) (S.edgeEta i.1 x)
            (mvfderiv 𝓘(ℝ, E3) (S.edgeEta i.1) x w)‖ ≤
          eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 1, ∀ x : W.pieceInterior ⊤,
      (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
      ‖(S.rho a)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
          (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf a) (S.edgeEta a x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
          fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf a) (S.edgeEta a x)
            (mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) x w)‖ ≤
          eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  intro a ha x hx
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  simp only [S.edgeStageModel_comp sgnf cf ha']
  exact hTG ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ x hx.1 hx.2.1 hx.2.2

variable (jref : (actualSlots S).stageCloud 1 → S.EdgeIdx)
  (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)

theorem edgeStage_selection_mem_and_bounds (hΛ : 0 ≤ Λ) (hΔ0 : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x, (jref x).1 ∈ S.stageCentres 1 ∧ (dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1 ∧
        |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ) ∧
      dist (pre x) (jref x).1 < boundaryStageDomain Δ 1 * S.rho (jref x).1 ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1 := by
  intro x
  have h := hpre x
  exact ⟨(Set.Finite.mem_toFinset _).mp (jref x).2, ⟨h.1, h.2.1, h.2.2.1⟩,
    S.edge_core_dist_lt hΛ hΔ0 hμ hτ hΔΛ (jref x) h.1
      (h.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0))
      (h.2.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0)), h.2.2.2⟩

theorem exists_edgeStage_preimage_of_close {Γ sg : ℝ} (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hR : sg / Γ < 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1),
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
        ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (jref ⟨x, hx⟩).1 / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
            |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
          dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = y := by
  intro x hx y hy hxy
  obtain ⟨j', q, -, -, htq, hq⟩ := S.exists_core_of_mem_stageCloudEnlarged_one hy
  have h := hpre ⟨x, hx⟩
  have hb : ‖augIntProjCLM ((actualSlots S).stageProj 1
      (S.boundaryOriginalMap q.val) - (actualSlots S).stageProj 1
      (S.boundaryOriginalMap (pre ⟨x, hx⟩).val))‖ ≤ sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by
    have he : sg * S.rho (jref ⟨x, hx⟩).1 / Γ = sg / Γ * S.rho (jref ⟨x, hx⟩).1 :=
      edgeTable_scalar_mul_div_BPE _ _ _
    rw [hq, h.2.2.2, ← he]
    exact hxy
  have hloc := S.edge_localization hΛ hΔ1 hμ hτ hΔΛ (jref ⟨x, hx⟩) h.1 h.2.1 h.2.2.1 htq hR hb
  exact ⟨q, hloc.1, hloc.2, hq⟩

theorem edgeTable {Γ sg : ℝ} (hΔ1 : 1 ≤ Δ) (h2sg : 2 * sg / Γ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ u : ℝ,
      ‖u - S.edgeEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
      ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.edgeEta (jref ⟨x, hx⟩).1 q = u ∧
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
          (actualSlots S).stageCloudEnlarged 1 := by
  intro x hx u hu
  have h := hpre ⟨x, hx⟩
  rw [Real.norm_eq_abs] at hu
  exact S.edge_coverage hΔ1 (jref ⟨x, hx⟩) h.2.1 (hu.trans h2sg)

theorem edgeStage_preimage_bounds_and_eta_eq (hΛ : 0 ≤ Λ) (hΔ0 : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
      (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.edgeEta (jref ⟨x, hx⟩).1 q = S.edgeEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩) := by
  intro x hx q hq
  have h := hpre ⟨x, hx⟩
  exact (S.edge_preimage_core hΛ hΔ0 hμ hτ hΔΛ (jref ⟨x, hx⟩) h.1
    (h.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0))
    (h.2.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0)) (hq.trans h.2.2.2.symm)).1

theorem edgeStage_scale_ratio_bounds {sg : ℝ} (hsg : 0 ≤ sg) (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x)) := by
  intro sel hsel L' hL' hLsg x hx y hy hd
  have hpx : (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by rw [hsel x hx]; exact hx
  have hpy : (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel y).val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by rw [hsel y hy]; exact hy
  have hd' : dist ((actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel y).val))
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val)) ≤
      L' * max (sg * S.rho (sel y).val) (sg * S.rho (sel x).val) := by
    rw [hsel y hy, hsel x hx]
    exact hd
  have hr := S.edge_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb hsg hL' hLsg hpx hpy hd'
  have h1 := mul_le_mul_of_nonneg_left hr.1 hsg
  have h2 := mul_le_mul_of_nonneg_left hr.2 hsg
  have e1 : sg * S.rho (sel x).val / (5 / 3) = sg * (3 / 5 * S.rho (sel x).val) :=
    edgeTable_scalar_lower_scale_BPE _ _
  have e2 : 5 / 3 * (sg * S.rho (sel x).val) = sg * (5 / 3 * S.rho (sel x).val) :=
    mul_left_comm _ _ _
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
