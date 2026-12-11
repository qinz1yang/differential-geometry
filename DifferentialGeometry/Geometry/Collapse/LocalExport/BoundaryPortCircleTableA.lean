module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleClausesB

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

section GenericOwn

variable {τ : Type*} [Fintype τ]

def blockOwnCLM (t : τ) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²) →L[ℝ] ℝ² :=
  (WithLp.fstL 2 ℝ ℝ² ℝ).comp (PiLp.proj 2 (fun _ : τ => WithLp 2 (ℝ² × ℝ)) t)

omit [Fintype τ] in
theorem blockOwnCLM_apply (t : τ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²)) :
    blockOwnCLM t z = (z t).fst :=
  rfl

theorem norm_blockOwnCLM_apply_le (t : τ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : τ => ℝ²)) :
    ‖blockOwnCLM t z‖ ≤ ‖z‖ := by
  rw [blockOwnCLM_apply]
  exact (WithLp.norm_fst_le _ _).trans (PiLp.norm_apply_le _ _)

end GenericOwn

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (Acf : S.CircleIdx → S.IntTag → ℝ² →L[ℝ] ℝ²)
  (ccf : S.CircleIdx → S.IntTag → ℝ²)
  (A1f : S.CircleIdx → S.IntTag → ℝ² →L[ℝ] ℝ)
  (c1f : S.CircleIdx → S.IntTag → ℝ) (Bτf : S.CircleIdx → ℝ² →L[ℝ] ℝ)
  (cτf : S.CircleIdx → ℝ)

open Classical in
def circleStageModel (a : W.pieceInterior ⊤) :
    ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.circle.centres then
    S.circleModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩
      (Acf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (ccf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
      (A1f ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (c1f ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
      (Bτf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (cτf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
  else 0

theorem circleStageModel_comp {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres)) :
    ⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.circleStageModel Acf ccf A1f c1f Bτf cτf a =
      S.circleModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
        (Acf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) (ccf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (A1f ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) (c1f ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (Bτf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (cτf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) := by
  unfold circleStageModel
  rw [dite_eq_left ha]
  rfl

open Classical in
def circleStageOwn (a : W.pieceInterior ⊤) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.circle.centres then
    blockOwnCLM (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) else 0

theorem circleStageOwn_of_mem {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres)) :
    S.circleStageOwn a = blockOwnCLM (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) := by
  unfold circleStageOwn
  rw [dite_eq_left ha]

theorem circleTable_M
    (hM : ∀ i : S.CircleIdx,
      ContDiff ℝ ∞ (S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i)) ∧
      ∀ u, ‖fderiv ℝ (S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i)) u‖ ≤
          tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i)
          (cτf i))) u‖ ≤ tcpGraphConst) :
    ∀ a ∈ S.stageCentres 0,
      ContDiff ℝ 2 (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.circleStageModel Acf ccf A1f c1f Bτf cτf a) ∧ ∀ u,
        ‖fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u‖ ≤ tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (⇑(ContinuousLinearMap.id ℝ
          (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.circleStageModel Acf ccf A1f c1f Bτf cτf a)) u‖ ≤ tcpGraphConst := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf ha']
  exact ⟨(hM _).1.of_le (by simp), (hM _).2⟩

theorem own_block_core (i : S.CircleIdx) {x : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist x i.1 < 200 * S.rho i.1)
    (hη : ‖S.circleEta i.1 x‖ ≤ 8) :
    blockOwnCLM (.inl i) ((S.rho i.1)⁻¹ • S.interiorMapOn x) = S.circleEta i.1 x := by
  have hra := S.rho_pos i.1
  rw [blockOwnCLM_apply, PiLp.smul_apply, S.interiorMapOn_circle_block i x,
    S.circle_cutoff_eq_one i hd hη]
  change (S.rho i.1)⁻¹ • ((S.rho i.1 * 1) • S.circleEta i.1 x) = _
  rw [smul_smul, mul_one, inv_mul_cancel₀ hra.ne', one_smul]

theorem circleStageOwn_spec
    (hown : ∀ (i : S.CircleIdx) (u : ℝ²),
      S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i) u (.inl i) =
        WithLp.toLp 2 (u, 1)) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 0, (∀ z, ‖S.circleStageOwn a z‖ ≤ ‖z‖) ∧
      (∀ u, S.circleStageOwn a ((⇑(ContinuousLinearMap.id ℝ
        (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u) = u) ∧
      ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
        S.circleStageOwn a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0)
          (S.interiorMapOn x)) = S.circleEta a x := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  rw [S.circleStageOwn_of_mem ha', S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf ha']
  refine ⟨fun z => norm_blockOwnCLM_apply_le _ z, fun u => ?_, fun x hx => ?_⟩
  · rw [blockOwnCLM_apply, hown]
    rfl
  · rw [S.blockRestrict_stageTags_zero]
    exact S.own_block_core ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ hx.1 hx.2

theorem circleTable_Q :
    ∀ a ∈ S.stageCentres 0, ∀ u,
      DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) ((⇑(ContinuousLinearMap.id ℝ
        (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u) =
        (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u :=
  fun _ _ _ => S.blockRestrict_stageTags_zero _

theorem circleStageModel_value_derivative_comparison {eg : ℝ}
    (hTG : ∀ i : S.CircleIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 200 * S.rho i.1) → ‖S.circleEta i.1 x‖ ≤ 8 →
      ‖(S.rho i.1)⁻¹ • S.interiorMapOn x -
          S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i)
            (S.circleEta i.1 x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x w -
            fderiv ℝ (S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i))
              (S.circleEta i.1 x) (mvfderiv 𝓘(ℝ, E3) (S.circleEta i.1) x w)‖ ≤
          eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 0, ∀ x : W.pieceInterior ⊤,
      (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
      ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x) -
          (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.circleStageModel Acf ccf A1f c1f Bτf cτf a) (S.circleEta a x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn y)) x w -
          fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.circleStageModel Acf ccf A1f c1f Bτf cτf a) (S.circleEta a x)
            (mvfderiv 𝓘(ℝ, E3) (S.circleEta a) x w)‖ ≤
          eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  intro a ha x hx
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  let i : S.CircleIdx := ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩
  have hi : i.1 = a := rfl
  rw [← hi] at hx ⊢
  rw [← hi] at ha
  have hi_mem : i.1 ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  have h := hTG i x hx.1 hx.2
  have hmodel : (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
      S.circleStageModel Acf ccf A1f c1f Bτf cτf i.1) =
      S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i) := by
    rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf hi_mem]
  constructor
  · rw [hmodel, S.blockRestrict_stageTags_zero]
    exact h.1
  · intro w
    have hderiv := DifferentialGeometry.Analysis.mvfderiv_congr (Iint := 𝓘(ℝ, E3))
      (f := fun y : W.pieceInterior ⊤ => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0)
        (S.interiorMapOn y)) (f' := S.interiorMapOn)
      (Filter.Eventually.of_forall (fun y =>
        S.blockRestrict_stageTags_zero (S.interiorMapOn y))) w
    rw [hmodel, hderiv]
    exact h.2 w

theorem circleStageModel_scale_derivative_eq_zero
    (hscl : ∀ (i : S.CircleIdx) (u v : ℝ²),
      ((fderiv ℝ (S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i)) u v)
        S.scaleTag).snd = 0) :
    ∀ a ∈ S.stageCentres 0, ∀ u v : ℝ²,
      ((fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u v) S.scaleTag).snd = 0 := by
  intro a ha u v
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf ha']
  exact hscl _ u v

theorem circleStageModel_marker_eq_zero_of_small_radius :
    ∀ a ∈ S.stageCentres 0, ∀ m : S.MarkerIdx,
      S.rho (S.markerCentre m) ≤ smallBlockFactor 0 * S.rho a →
      ∀ u, (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.circleStageModel Acf ccf A1f c1f Bτf cτf a) u (S.markerTag m) = 0 := by
  intro a ha m hm u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) := ha
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf ha']
  have hm' : S.rho (S.markerCentre m) ≤ S.rho a / 2 := by
    have h : smallBlockFactor 0 = 1 / 2 := rfl
    rw [h] at hm
    linarith only [hm]
  exact S.circleModelOf_marker _ _ _ _ _ _ _ m hm' u

variable (jref : (actualSlots S).stageCloud 0 → S.CircleIdx)
  (pre : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)

theorem circleStage_preimage_selection
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x, (jref x).1 ∈ S.stageCentres 0 ∧ (dist (pre x) (jref x).1 < 200 * S.rho (jref x).1 ∧
        ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7) ∧
      dist (pre x) (jref x).1 < boundaryStageDomain Δ 0 * S.rho (jref x).1 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1 := by
  intro x
  have h := hpre x
  exact ⟨(Set.Finite.mem_toFinset _).mp (jref x).2, ⟨h.1, h.2.1⟩,
    S.circle_dist_lt_ten (jref x) h.1 (by linarith only [h.2.1]), h.2.2⟩

theorem circleStage_localization {Γ sg : ℝ} (hR0 : 0 ≤ sg / Γ) (hR : sg / Γ < 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 0),
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 0,
        ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (jref ⟨x, hx⟩).1 / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 200 * S.rho (jref ⟨x, hx⟩).1 ∧
            ‖S.circleEta (jref ⟨x, hx⟩).1 q‖ ≤ 8) ∧
          dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 0 * S.rho (jref ⟨x, hx⟩).1 ∧
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y := by
  intro x hx y hy hxy
  obtain ⟨-, q, -, -, hq⟩ := S.exists_core_of_mem_stageCloudEnlarged_zero hy
  have h := hpre ⟨x, hx⟩
  have hb : ‖augIntProjCLM ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val) - (actualSlots S).stageProj 0
      (S.boundaryOriginalMap (pre ⟨x, hx⟩).val))‖ ≤ sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by
    have he : sg * S.rho (jref ⟨x, hx⟩).1 / Γ = sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by ring
    rw [hq, h.2.2, ← he]
    exact hxy
  have hloc := S.circle_localization (jref ⟨x, hx⟩) h.1 h.2.1 hR0 hR hb
  exact ⟨q, hloc.1, hloc.2, hq⟩

theorem circleTable {Γ sg : ℝ} (h2sg : 2 * sg / Γ ≤ 1)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ u : ℝ²,
      ‖u - S.circleEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
      ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 200 * S.rho (jref ⟨x, hx⟩).1 ∧
          ‖S.circleEta (jref ⟨x, hx⟩).1 q‖ ≤ 8) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 0 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.circleEta (jref ⟨x, hx⟩).1 q = u ∧
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
          (actualSlots S).stageCloudEnlarged 0 := by
  intro x hx u hu
  have h := hpre ⟨x, hx⟩
  exact S.circle_coverage (jref ⟨x, hx⟩) h.2.1 (hu.trans h2sg)

theorem circleStage_preimage_core
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
      (dist q (jref ⟨x, hx⟩).1 < 200 * S.rho (jref ⟨x, hx⟩).1 ∧
          ‖S.circleEta (jref ⟨x, hx⟩).1 q‖ ≤ 8) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 0 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.circleEta (jref ⟨x, hx⟩).1 q = S.circleEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩) := by
  intro x hx q hq
  have h := hpre ⟨x, hx⟩
  exact S.circle_preimage_core (jref ⟨x, hx⟩) h.1 (by linarith only [h.2.1])
    (hq.trans h.2.2.symm)

theorem circleStage_small_marker_derivative_eq_zero (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hΔ1 : 1 ≤ Δ)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) :
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        ∀ v : ℝ², ((fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
              S.circleStageModel Acf ccf A1f c1f Bτf cτf (jref ⟨x, hx⟩).1)
          (S.circleEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro x hx q hq m hm v
  have h := hpre ⟨x, hx⟩
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨x, hx⟩).2
  have hpc := (S.circle_preimage_core (jref ⟨x, hx⟩) h.1 (by linarith only [h.2.1])
    (hq.trans h.2.2.symm)).2.1
  rw [stageDomain_zero] at hpc
  have hra := S.rho_pos (jref ⟨x, hx⟩).1
  have hqa := (scale_mem_of_dist_lt (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hpc (by nlinarith only [hΛΔ, hΛ, hΔ1])).2
  change S.rho q.val ≤ 5 / 4 * S.rho (jref ⟨x, hx⟩).1 at hqa
  have hsmall : S.rho (S.markerCentre m) ≤ S.rho (jref ⟨x, hx⟩).1 / 2 := by
    have h1 : S.rho q.val / 5 ≤ S.rho (jref ⟨x, hx⟩).1 / 2 := by linarith only [hqa, hra]
    exact (hm.trans_le h1).le
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf hj]
  rw [DifferentialGeometry.Geometry.Metric.BlockSpace.fderiv_eq_zero_of_eq_zero _ _
    (S.circleModelOf_marker _ _ _ _ _ _ _ m hsmall) _ v]
  rfl

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
