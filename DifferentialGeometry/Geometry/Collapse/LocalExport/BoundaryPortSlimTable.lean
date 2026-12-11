module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimClausesB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section GenericAxis

variable {τ : Type*} [Fintype τ]

def blockAxisCLM (t : τ) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => (z t).fst 0
      map_add' := fun z w => by simp
      map_smul' := fun r z => by simp } 1 (fun z => by
        rw [one_mul]
        calc ‖(z t).fst 0‖ ≤ ‖(z t).fst‖ := PiLp.norm_apply_le _ 0
          _ ≤ ‖z t‖ := WithLp.norm_fst_le _ _
          _ ≤ ‖z‖ := PiLp.norm_apply_le _ _)

theorem block_axis_clm_apply (t : τ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²)) :
    blockAxisCLM t z = (z t).fst 0 :=
  rfl

theorem norm_block_axis_clm_apply_le (t : τ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²)) :
    ‖blockAxisCLM t z‖ ≤ ‖z‖ := by
  rw [block_axis_clm_apply]
  calc ‖(z t).fst 0‖ ≤ ‖(z t).fst‖ := PiLp.norm_apply_le _ 0
    _ ≤ ‖z t‖ := WithLp.norm_fst_le _ _
    _ ≤ ‖z‖ := PiLp.norm_apply_le _ _

end GenericAxis

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf zsgnf zcf : S.SlimIdx → W.pieceInterior ⊤ → ℝ)

theorem stageCentres_two :
    S.stageCentres 2 = (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) :=
  rfl

open Classical in
def slimStageModel (a : W.pieceInterior ⊤) : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.slim.centres then
    S.slimModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩ (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
      (cf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (zsgnf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
      (zcf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
  else 0

theorem slimStageModel_comp {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres)) :
    ⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.slimStageModel sgnf cf zsgnf zcf a =
      S.slimModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
        (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) (cf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (zsgnf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) (zcf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) := by
  unfold slimStageModel
  rw [dite_eq_left ha]
  rfl

open Classical in
def slimStageOwn (a : W.pieceInterior ⊤) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.slim.centres then
    blockAxisCLM (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)) else 0

theorem slimStageOwn_of_mem {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres)) :
    S.slimStageOwn a = blockAxisCLM (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)) := by
  unfold slimStageOwn
  rw [dite_eq_left ha]

theorem slimTable_M (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hsgn : ∀ i j, |sgnf i j| ≤ 1) (hzsgn : ∀ i k, |zsgnf i k| ≤ 1) :
    ∀ a ∈ S.stageCentres 2,
      ContDiff ℝ 2 (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.slimStageModel sgnf cf zsgnf zcf a) ∧ ∀ u,
        ‖fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.slimStageModel sgnf cf zsgnf zcf a) u‖ ≤ sgpGraphBound ∧
        ‖fderiv ℝ (fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.slimStageModel sgnf cf zsgnf zcf a)) u‖ ≤ sgpGraphBound := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) := ha
  rw [S.slimStageModel_comp sgnf cf zsgnf zcf ha']
  exact ⟨(S.contDiff_slimModelOf _ _ _ _ _).of_le (by simp), fun u =>
    S.slimModelOf_bounds _ _ _ _ _ hΔ1 hΛ hΛΔ he hT hσs hσs1 (hsgn _) (hzsgn _) u⟩

theorem slim_own_coordinate :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 2, (∀ z, ‖S.slimStageOwn a z‖ ≤ ‖z‖) ∧
      (∀ u, S.slimStageOwn a ((⇑(ContinuousLinearMap.id ℝ
        (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.slimStageModel sgnf cf zsgnf zcf a) u) = u) ∧
      ∀ x : W.pieceInterior ⊤, (dist x a < 1000000 * Δ * S.rho a ∧
          |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
        S.slimStageOwn a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2)
          (S.interiorMapOn x)) = S.slimEta a x := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) := ha
  rw [S.slimStageOwn_of_mem ha', S.slimStageModel_comp sgnf cf zsgnf zcf ha']
  refine ⟨fun z => norm_block_axis_clm_apply_le _ z, fun u => ?_, fun x hx => ?_⟩
  · rw [block_axis_clm_apply, S.slimModelOf_own]
    simp [planeAxis_apply]
  · have hc := S.slim_cutoff_eq_one ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ hx.1 hx.2
    rw [block_axis_clm_apply, PiLp.smul_apply, S.interiorMapOn_slim_block _ hc]
    have hra := S.rho_pos a
    have hk : (S.rho a)⁻¹ * (S.rho a * S.slimEta a x) = S.slimEta a x := by
      rw [← mul_assoc, inv_mul_cancel₀ hra.ne', one_mul]
    simpa [planeAxis_apply] using hk

theorem slimTable_Q :
    ∀ a ∈ S.stageCentres 2, ∀ u,
      DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) ((⇑(ContinuousLinearMap.id ℝ
        (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.slimStageModel sgnf cf zsgnf zcf a) u) =
        (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.slimStageModel sgnf cf zsgnf zcf a) u := by
  intro a ha u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) := ha
  rw [S.slimStageModel_comp sgnf cf zsgnf zcf ha']
  exact S.slimModelOf_blockRestrict _ _ _ _ _ u

theorem slim_model_comparison {eg : ℝ}
    (hTG : ∀ i : S.SlimIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 1000000 * Δ * S.rho i.1) →
      |S.slimEta i.1 x| ≤ 8 * (100000 * Δ) →
      ‖(S.rho i.1)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
        S.slimModelOf i (sgnf i) (cf i) (zsgnf i) (zcf i) (S.slimEta i.1 x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w -
          fderiv ℝ (S.slimModelOf i (sgnf i) (cf i) (zsgnf i) (zcf i)) (S.slimEta i.1 x)
            (mvfderiv 𝓘(ℝ, E3) (S.slimEta i.1) x w)‖ ≤
          eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 2, ∀ x : W.pieceInterior ⊤,
      (dist x a < 1000000 * Δ * S.rho a ∧ |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
      ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
          (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.slimStageModel sgnf cf zsgnf zcf a) (S.slimEta a x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w -
          fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.slimStageModel sgnf cf zsgnf zcf a) (S.slimEta a x)
            (mvfderiv 𝓘(ℝ, E3) (S.slimEta a) x w)‖ ≤
          eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  intro a ha x hx
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) := ha
  simp only [S.slimStageModel_comp sgnf cf zsgnf zcf ha']
  exact hTG ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ x hx.1 hx.2

variable (jref : (actualSlots S).stageCloud 2 → S.SlimIdx)
  (pre : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 2 → W.pieceInterior ⊤)

theorem slim_selection (hΔ0 : 0 < Δ)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x, (jref x).1 ∈ S.stageCentres 2 ∧ (dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1 ∧
        |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ)) ∧
      dist (pre x) (jref x).1 < boundaryStageDomain Δ 2 * S.rho (jref x).1 ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1 := by
  intro x
  have h := hpre x
  have hd := S.slimEta_abs_le (jref x) h.1 (by linarith only [h.2.1, hΔ0])
  have hrj := S.rho_pos (jref x).1
  have h1 : 910000 * Δ * S.rho (jref x).1 < 950000 * Δ * S.rho (jref x).1 := by
    nlinarith only [mul_pos hΔ0 hrj]
  refine ⟨(Set.Finite.mem_toFinset _).mp (jref x).2, ⟨h.1, h.2.1⟩, ?_, h.2.2⟩
  rw [stageDomain_two]
  exact hd.trans h1

theorem slim_localization {Γ sg : ℝ} (hΔ1 : 1 ≤ Δ) (hR : sg / Γ < 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 2),
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
        ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (jref ⟨x, hx⟩).1 / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 1000000 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
            |S.slimEta (jref ⟨x, hx⟩).1 q| ≤ 8 * (100000 * Δ)) ∧
          dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 2 * S.rho (jref ⟨x, hx⟩).1 ∧
          (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y := by
  intro x hx y hy hxy
  obtain ⟨q, -, hq⟩ := hy
  have h := hpre ⟨x, hx⟩
  have hb : ‖augIntProjCLM ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) -
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre ⟨x, hx⟩).val))‖ ≤
      sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by
    have he : sg * S.rho (jref ⟨x, hx⟩).1 / Γ = sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by ring
    have hq' : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y := hq
    rw [hq', h.2.2, ← he]
    exact hxy
  have hloc := S.slim_localization_of_projection_close hΔ1 (jref ⟨x, hx⟩) h.1 h.2.1 hR hb
  exact ⟨q, hloc.1, hloc.2, hq⟩

theorem slimTable {Γ sg : ℝ} (hΔ1 : 1 ≤ Δ) (h2sg : 2 * sg / Γ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ u : ℝ,
      ‖u - S.slimEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
      ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 1000000 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.slimEta (jref ⟨x, hx⟩).1 q| ≤ 8 * (100000 * Δ)) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 2 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.slimEta (jref ⟨x, hx⟩).1 q = u ∧
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
          (actualSlots S).stageCloudEnlarged 2 := by
  intro x hx u hu
  have h := hpre ⟨x, hx⟩
  rw [Real.norm_eq_abs] at hu
  exact S.slim_coverage hΔ1 (jref ⟨x, hx⟩) h.2.1 (hu.trans h2sg)

theorem slim_preimage_core (hΔ0 : 0 < Δ)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = x →
      (dist q (jref ⟨x, hx⟩).1 < 1000000 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.slimEta (jref ⟨x, hx⟩).1 q| ≤ 8 * (100000 * Δ)) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 2 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.slimEta (jref ⟨x, hx⟩).1 q = S.slimEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩) := by
  intro x hx q hq
  have h := hpre ⟨x, hx⟩
  exact (S.slim_preimage_mem_core hΔ0 (jref ⟨x, hx⟩) h.1 (by linarith only [h.2.1, hΔ0])
    (hq.trans h.2.2.symm)).1

theorem slim_metric_comparability {sg : ℝ} (hsg : 0 ≤ sg) (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x)) := by
  intro sel hsel L' hL' hLsg x hx y hy hd
  have hpx : (actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel x).val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by rw [hsel x hx]; exact hx
  have hpy : (actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel y).val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by rw [hsel y hy]; exact hy
  have hd' : dist ((actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel y).val))
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel x).val)) ≤
      L' * max (sg * S.rho (sel y).val) (sg * S.rho (sel x).val) := by
    rw [hsel y hy, hsel x hx]
    exact hd
  have hr := S.slim_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb hsg hL' hLsg hpx hpy hd'
  have h1 := mul_le_mul_of_nonneg_left hr.1 hsg
  have h2 := mul_le_mul_of_nonneg_left hr.2 hsg
  have e1 : sg * S.rho (sel x).val / (5 / 3) = sg * (3 / 5 * S.rho (sel x).val) := by ring
  have e2 : 5 / 3 * (sg * S.rho (sel x).val) = sg * (5 / 3 * S.rho (sel x).val) := by ring
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩

theorem slim_small_marker_kernel (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) :
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        ∀ v : ℝ, ((fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.slimStageModel sgnf cf zsgnf zcf (jref ⟨x, hx⟩).1)
          (S.slimEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0 := by
  intro x hx q hq m hm v
  have h := hpre ⟨x, hx⟩
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨x, hx⟩).2
  rw [S.slimStageModel_comp sgnf cf zsgnf zcf hj]
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  exact S.slim_pp_point hΔ1 hΛ hΛΔ hV hβ1 hb
    (jref ⟨x, hx⟩) (sgnf (jref ⟨x, hx⟩)) (cf (jref ⟨x, hx⟩))
    (S.slimModelOf (jref ⟨x, hx⟩) (sgnf (jref ⟨x, hx⟩)) (cf (jref ⟨x, hx⟩))
      (zsgnf (jref ⟨x, hx⟩)) (zcf (jref ⟨x, hx⟩)))
    (S.slimModelOf_circle (jref ⟨x, hx⟩) (sgnf (jref ⟨x, hx⟩)) (cf (jref ⟨x, hx⟩))
      (zsgnf (jref ⟨x, hx⟩)) (zcf (jref ⟨x, hx⟩)))
    (S.slimModelOf_edge (jref ⟨x, hx⟩) (sgnf (jref ⟨x, hx⟩)) (cf (jref ⟨x, hx⟩))
      (zsgnf (jref ⟨x, hx⟩)) (zcf (jref ⟨x, hx⟩)))
    (S.slimModelOf_slim (jref ⟨x, hx⟩) (sgnf (jref ⟨x, hx⟩)) (cf (jref ⟨x, hx⟩))
      (zsgnf (jref ⟨x, hx⟩)) (zcf (jref ⟨x, hx⟩)))
    h.1 (by linarith only [h.2.1, hΔ0]) (hq.trans h.2.2.symm) m hm
    (S.slimEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) v

theorem slim_small_block_zero (hΔ0 : 0 < Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ a ∈ S.stageCentres 2, ∀ m : S.MarkerIdx,
      S.rho (S.markerCentre m) ≤ smallBlockFactor 2 * S.rho a →
      ∀ u, (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.slimStageModel sgnf cf zsgnf zcf a) u (S.markerTag m) = 0 := by
  intro a ha m hm u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.centres) := ha
  rw [S.slimStageModel_comp sgnf cf zsgnf zcf ha']
  let i : S.SlimIdx := ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩
  exact S.slim_small_block hΔ0 hΛ hΛΔ i (sgnf i) (cf i)
    (S.slimModelOf i (sgnf i) (cf i) (zsgnf i) (zcf i))
    (S.slimModelOf_circle i (sgnf i) (cf i) (zsgnf i) (zcf i))
    (S.slimModelOf_edge i (sgnf i) (cf i) (zsgnf i) (zcf i))
    (S.slimModelOf_slim i (sgnf i) (cf i) (zsgnf i) (zcf i)) m
    (show S.rho (S.markerCentre m) ≤ 99 / 100 * S.rho a from hm) u

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse

section PortSlimInteriorTableBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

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

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf zsgnf zcf : S.SlimIdx → W.pieceInterior ⊤ → ℝ)
  (jref : (actualSlots S).stageCloud 2 → S.SlimIdx)
  (pre : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 2 → W.pieceInterior ⊤)

open Classical in
theorem slim_full_marker_value_and_derivative (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ} (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hTG : ∀ i : S.SlimIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 1000000 * Δ * S.rho i.1) →
      |S.slimEta i.1 x| ≤ 8 * (100000 * Δ) →
      ‖(S.rho i.1)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
        S.slimModelOf i (sgnf i) (cf i) (zsgnf i) (zcf i) (S.slimEta i.1 x)‖ < eg)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 2 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (m : S.MarkerIdx), S.markerStage m = 2 → ∀ p ∈ S.markerCore7 m,
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 2),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 2
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 2
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 2
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.markerCLM m y = S.rho (S.markerCentre m) ∧
        ∀ v : ℝ, ((fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.slimStageModel sgnf cf zsgnf zcf (jref ⟨y, hy⟩).1)
          (S.slimEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0 := by
  intro εc σ' hε hσ hσε x₀ m hm p hp y hy hwin
  rcases m with i | i | i
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · have hp' : (letI := inducedMetricSpace S.completion.metric
        dist p i.1 < 1000000 * Δ * S.rho i.1) ∧ |S.slimEta i.1 p| ≤ 7 * (100000 * Δ) := hp
    have h := hpre ⟨y, hy⟩
    have hΔ0 : 0 < Δ := by linarith only [hΔ1]
    have hyT : y ∈ (actualSlots S).stageCloudEnlarged 2 :=
      actualSlots_stageCloud_subset S hΔ0.le 2 hy
    have hpT := S.stageProj_mem_stageCloudEnlarged_two i hp'.1 (by linarith only [hp'.2, hΔ0])
    rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
    have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
    rw [S.slimStageModel_comp sgnf cf zsgnf zcf hj]
    exact S.slim_full_marker_point hΔ1 hΛ hΛΔ hV hβ1 hb heg0 heg hε hσ hσε i hp'.1 hp'.2
      (jref ⟨y, hy⟩) (sgnf _) (cf _) (S.slimModelOf _ _ _ _ _)
      ((S.contDiff_slimModelOf _ _ _ _ _).differentiable (by simp))
      (fun w => S.slimModelOf_slim _ _ _ _ _ i w) h.1 h.2.1 h.2.2 (hrpre ⟨y, hyT⟩)
      (hrpre ⟨_, hpT⟩) hwin (hTG _ (pre ⟨y, hy⟩) h.1 (by linarith only [h.2.1, hΔ0]))
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])

open Classical in
theorem slim_zero_block (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 1000000 * Δ * S.rho (jref x).1) ∧
      |S.slimEta (jref x).1 (pre x)| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 2 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
        (actualSlots S).stageCloud 2 →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 2),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 2
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 2
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 2
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.zeroBlockCLM k y = 0 ∧
        ∀ v : ℝ, (fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.slimStageModel sgnf cf zsgnf zcf (jref ⟨y, hy⟩).1)
          (S.slimEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0 := by
  intro εc σ' hε hσε x₀ k p hp hρp y hy hwin
  have h := hpre ⟨y, hy⟩
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hyT : y ∈ (actualSlots S).stageCloudEnlarged 2 :=
    actualSlots_stageCloud_subset S hΔ0.le 2 hy
  have hpT : (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 2 :=
    actualSlots_stageCloud_subset S hΔ0.le 2 hp
  rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
  rw [S.slimStageModel_comp sgnf cf zsgnf zcf hj]
  exact S.slim_zero_block_point hΔ1 hΛ hΛΔ hV hβ1 hb hT he hε hσε k hp hρp
    (jref ⟨y, hy⟩) (zsgnf _) (zcf _) (S.slimModelOf _ _ _ _ _)
    (fun w => S.slimModelOf_zero _ _ _ _ _ k w) h.1 h.2.1 h.2.2 (hrpre ⟨y, hyT⟩)
    (hrpre ⟨_, hpT⟩) hwin

end BoundarySupply

open Classical in
theorem port_slim_interior_table {Γ sg eg : ℝ} (hΓ : 0 < Γ)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∃ θs : ℝ, 0 < θs ∧ θs < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
      e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
      β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 < σs → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
      0 < ζ → ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
      εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      S.SeparatedCollarZero →
      letI := inducedMetricSpace S.completion.metric
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ)
        (rpre : (actualSlots S).stageCloudEnlarged 2 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 2, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ sgpGraphBound ∧
            ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤ sgpGraphBound) ∧
      (∀ a ∈ S.stageCentres 2, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 1000000 * Δ * S.rho a ∧
            |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
          Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x)) =
            S.slimEta a x) ∧
      (∀ a ∈ S.stageCentres 2, ∀ u,
        DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 2, ∀ x : W.pieceInterior ⊤, (dist x a < 1000000 * Δ * S.rho a ∧
          |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
        ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.slimEta a x)‖ < eg ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.slimEta a x)
                (mvfderiv 𝓘(ℝ, E3) (S.slimEta a) x w)‖ ≤
            eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 2 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 2 ∧ (dist (pre x) (ref x) < 1000000 * Δ * S.rho (ref x) ∧
          |S.slimEta (ref x) (pre x)| ≤ 7 * (100000 * Δ)) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 2 * S.rho (ref x) ∧
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
          ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧
              |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ u : ℝ,
        ‖u - S.slimEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧
            |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
          S.slimEta (ref ⟨x, hx⟩) q = u ∧
          (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloudEnlarged 2) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = x →
        (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧
            |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
          S.slimEta (ref ⟨x, hx⟩) q = S.slimEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
      (∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
        (∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
          (actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel x).val) = x) →
        ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
        ∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
          dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
          sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
            sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x))) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = x →
        ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
            (S.slimEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ a ∈ S.stageCentres 2, ∀ m : S.MarkerIdx,
        S.rho (S.markerCentre m) ≤ smallBlockFactor 2 * S.rho a →
        ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (m : S.MarkerIdx), S.markerStage m = 2 → ∀ p ∈ S.markerCore7 m,
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 2),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
              (actualSlots S).stageCloudEnlarged 2
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 2
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 2
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.markerCLM m y = S.rho (S.markerCentre m) ∧
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.slimEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
          (actualSlots S).stageCloud 2 →
        200 * S.zeroRadius k / T < S.rho p →
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 2),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
              (actualSlots S).stageCloudEnlarged 2
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 2
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 2
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.zeroBlockCLM k y = 0 ∧
          ∀ v : ℝ, (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.slimEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) := by
  have hR : sg / Γ < 1 / 100 := by
    rw [div_lt_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  have h2sg : 2 * sg / Γ ≤ 1 / 100 := by
    rw [div_le_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  intro β₂ hβ₂ hβ₂1 Δ hΔ
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  refine (slim_row_supply hΔ1 hβ₂ hβ₂1 heg heg1).elim fun θs hθs =>
    hθs.2.2.elim fun Lc hLcη => hLcη.elim fun η₀ hrow => ?_
  have hθ := hθs.1
  have hθ1 := hθs.2.1
  have hLc := hrow.1
  have hη₀ := hrow.2.1
  have hsup := @hrow.2.2
  refine ⟨θs, hθ, hθ1, Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ _ _ hΛΔ' he hT hΛzT hβ2 hβ1η hLc' hσs hσθ hvθ hζ hζθ hζL hεr _ hΔ0 _ hV hβ1 hb _ _
  have h6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  have h5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
  rw [h6, h5] at hΛΔ'
  have hθ2 : θs ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1.le
  have hσs1 : σs ≤ 1 / 100 := by
    have h : θs ^ 2 / 10 ^ 6 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [hθ2]
    linarith only [hσθ, h]
  choose sgnf cf zsgnf zcf hsgn hzsgn hTG using
    hsup S hβ2 hβ1η hLc' hΛ hΛΔ' he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  choose jref pre hpre using fun x : (actualSlots S).stageCloud 2 =>
    S.exists_core_of_mem_stageCloud_two x.2
  have hrp : ∀ x : (actualSlots S).stageCloudEnlarged 2, ∃ r : W.pieceInterior ⊤,
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap r.val) = x.1 := by
    intro x
    obtain ⟨r, -, hr⟩ := x.2
    exact ⟨r, hr⟩
  choose rpre hrpre using hrp
  have hTableM := S.slimTable_M sgnf cf zsgnf zcf hΔ1 hΛ hΛΔ' he hT hσs.le hσs1 hsgn hzsgn
  have hTableOWN := S.slim_own_coordinate sgnf cf zsgnf zcf
  have hTableQ := S.slimTable_Q sgnf cf zsgnf zcf
  have hTableTG := S.slim_model_comparison sgnf cf zsgnf zcf hTG
  have hTableSEL := S.slim_selection jref pre hΔ0 hpre
  have hTableLOC := S.slim_localization jref pre hΔ1 hR hpre
  have hTableCOV := S.slimTable jref pre hΔ1 h2sg hpre
  have hTablePRE := S.slim_preimage_core jref pre hΔ0 hpre
  have hTableMCb := S.slim_metric_comparability hsg.le hΔ1 hΛ hΛΔ' hV hβ1 hb
  have hTablePP := S.slim_small_marker_kernel sgnf cf zsgnf zcf jref pre hΔ1 hΛ hΛΔ' hV hβ1 hb hpre
  have hTableSB := S.slim_small_block_zero sgnf cf zsgnf zcf hΔ0 hΛ hΛΔ'
  have hTableFM := S.slim_full_marker_value_and_derivative sgnf cf zsgnf zcf jref pre rpre hΔ1 hΛ hΛΔ' hV hβ1 hb heg.le heg1
    (fun i x h1 h2 => (hTG i x h1 h2).1) hpre hrpre
  have hTableZB := S.slim_zero_block sgnf cf zsgnf zcf jref pre rpre hΔ1 hΛ hΛΔ' hV hβ1 hb hT he hpre hrpre
  exact ⟨S.slimStageModel sgnf cf zsgnf zcf, fun _ => ContinuousLinearMap.id ℝ _,
    S.slimStageOwn, rpre, pre, fun x => (jref x).1,
    hTableM, hTableOWN, hTableQ, hTableTG, hrpre, hTableSEL, hTableLOC, hTableCOV, hTablePRE,
    hTableMCb, hTablePP, hTableSB, hTableFM, hTableZB⟩

theorem port_slim_cloud_scale :
    ∀ Δ : ℝ, 1200 ≤ Δ →
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
      e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      S.SeparatedCollarZero →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 2, ∀ q₁ q₂ : W.pieceInterior ⊤,
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₁.val) = x →
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₂.val) = x →
        S.rho q₁ ≤ 5 / 3 * S.rho q₂ := by
  intro Δ hΔ K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM
    S hΛ _ _ hΛΔ' _ _ _ _ _ hV hβ1 hb _ _ x hx q₁ q₂ h1 h2
  have h6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  have h5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
  rw [h6, h5] at hΛΔ'
  have hp : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₂.val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by
    rw [h2]
    exact hx
  have hq : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₁.val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by
    rw [h1]
    exact hx
  have hd : dist ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q₁.val))
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q₂.val)) ≤
      0 * max (0 * S.rho q₁.val) (0 * S.rho q₂.val) := by
    rw [h1, h2, dist_self, zero_mul]
  exact (S.slim_scale_ratio hΛ (by linarith only [hΔ]) hΛΔ' hV hβ1 hb le_rfl le_rfl
    (by norm_num) hp hq hd).2

end DifferentialGeometry.Geometry.Collapse

end PortSlimInteriorTableBody
