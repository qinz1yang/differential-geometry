module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransferCloud
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpecWithComparableRadii
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraph

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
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

theorem sgpGraphBound_pos : 0 < sgpGraphBound := by
  have hV : ∀ K r : ℝ, K < 0 → 0 < r → 0 < Comparison.Volume.Model.modelVolume K 3 r := fun K r hK hr =>
    Comparison.Volume.Model.modelVolume_pos (by norm_num) hr ⟨hr.le, fun h => absurd h (not_lt.mpr hK.le)⟩
  have hs : 0 < slimChartCountBound := by
    unfold slimChartCountBound
    exact div_pos (hV _ _ (by norm_num) (by norm_num)) (hV _ _ (by norm_num) (by norm_num))
  have h1 : 0 < max sgpProfileBound zeroProfileBound + 1 := by
    linarith [le_max_left sgpProfileBound zeroProfileBound, sgpProfileBound_spec.1]
  have h2 : 0 < slimChartCountBound + 2 := by linarith
  rw [sgpGraphBound]
  exact mul_pos (mul_pos (by norm_num) h2) h1

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem circleEta_deriv_le (hγ1 : γ ≤ 1) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres 0) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q a < 200 * S.rho a)
    (u : TangentSpace 𝓘(ℝ, E3) q) :
    ‖mvfderiv 𝓘(ℝ, E3) (S.circleEta a) q u‖ ≤
      2 * Real.sqrt ((scaleMetric ((S.rho a)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (S.rho_pos a)) 2)
        S.completion.metric).inner q u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have ha' : a ∈ S.family.circle.centres := ha
  have heta : S.circleEta a =
      (let c := S.family.circle.chart a ha'
       letI := (inducedMetricSpace S.completion.metric).rescale (S.rho a)⁻¹
         (inv_pos.mpr (S.rho_pos a))
       c.coord) := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left ha']
  have ad := S.family.circleAdapted a ha'
  have hγ0 : 0 ≤ γ := by
    have h := ad.adapted a (by
      let _ := (inducedMetricSpace S.completion.metric).rescale (S.rho a)⁻¹
        (inv_pos.mpr (S.rho_pos a))
      exact mem_ball_self (by norm_num))
    exact (norm_nonneg _).trans h.le
  rw [heta]
  refine (norm_mvfderiv_circle_coord_le S.family.circle ha' ad hγ0 hq u).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem edgeEta_deriv_le (hσc0 : 0 ≤ σc) (hσc1 : σc ≤ 1) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres 1) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q a < 100 * Δ * S.rho a)
    (u : TangentSpace 𝓘(ℝ, E3) q) :
    ‖mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) q u‖ ≤
      2 * Real.sqrt ((scaleMetric ((S.rho a)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (S.rho_pos a)) 2)
        S.completion.metric).inner q u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have ha' : a ∈ S.family.edgeB.centres := ha
  have heta : S.edgeEta a = S.family.edgeB.coordOfMem a ha' := by
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left ha']
  rw [heta, Real.norm_eq_abs]
  refine (abs_mvfderiv_edge_coord_le S.family.edgeB ha' hσc0 hq u).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem slimEta_deriv_le (hσs0 : 0 ≤ σs) (hσs1 : σs ≤ 1) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres 2) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q a < 1000000 * Δ * S.rho a)
    (u : TangentSpace 𝓘(ℝ, E3) q) :
    ‖mvfderiv 𝓘(ℝ, E3) (S.slimEta a) q u‖ ≤
      2 * Real.sqrt ((scaleMetric ((S.rho a)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (S.rho_pos a)) 2)
        S.completion.metric).inner q u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have ha' : a ∈ S.family.slim.centres := ha
  have heta : S.slimEta a = (S.family.slim.centre a ha').coord := by
    unfold BoundarySupplyCore.slimEta
    rw [dite_eq_left ha']
  have hq' : dist q a < 10 ^ 6 * Δ * S.rho a := by norm_num; exact hq
  rw [heta, Real.norm_eq_abs]
  refine (abs_mvfderiv_slim_coord_le (S.family.slim.centre a ha') hσs0 hq' u).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

open Classical in
theorem exists_boundaryCircleSpec_of_port {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 250)
    (hsgC : sg < Γ ^ 3 / (125 * (tcpGraphConst + 2 * bmConst))) (heg : 0 < eg)
    (hegΓ : eg < Γ * sg / 100) (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1) (hγ1 : γ ≤ 1)
    (hθ : 0 ≤ θ) (h16 : 16 * bmConst * θ ≤ eg) (hsep : S.SeparatedCollarZero)
    (hport :
      letI := inducedMetricSpace S.completion.metric
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ²)
        (rpre : (actualSlots S).stageCloudEnlarged 0 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 0, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤ tcpGraphConst) ∧
      (∀ a ∈ S.stageCentres 0, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
          Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x)) =
            S.circleEta a x) ∧
      (∀ a ∈ S.stageCentres 0, ∀ u,
        DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 0, ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
        ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.circleEta a x)‖ < eg / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.circleEta a x) (mvfderiv 𝓘(ℝ, E3) (S.circleEta a) x w)‖ ≤
            eg / 2 * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 0 ∧ (dist (pre x) (ref x) < 200 * S.rho (ref x) ∧ ‖S.circleEta (ref x) (pre x)‖ ≤ 7) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 0 * S.rho (ref x) ∧
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 0),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 0,
          ‖augIntProjCLM (y - x)‖ ≤ 5 / 4 * sg * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ u : ℝ²,
        ‖u - S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * (5 / 4 * sg) / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
          S.circleEta (ref ⟨x, hx⟩) q = u ∧
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloudEnlarged 0) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
        (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
          S.circleEta (ref ⟨x, hx⟩) q = S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
        ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
          ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
            (S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ a ∈ S.stageCentres 0, ∀ m : S.MarkerIdx,
        S.rho (S.markerCentre m) ≤ smallBlockFactor 0 * S.rho a →
        ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (m : S.MarkerIdx), S.markerStage m = 0 → ∀ p ∈ S.markerCore7 m,
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 0
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.markerCLM m y = S.rho (S.markerCentre m) ∧
          ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
          (actualSlots S).stageCloud 0 →
        200 * S.zeroRadius k / T < S.rho p →
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 0
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.zeroBlockCLM k y = 0 ∧
          ∀ v : ℝ², (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) ∧
      (∀ a ∈ S.stageCentres 0, ∀ u v : ℝ²,
        ((fderiv ℝ (Kint a ∘ Ψ a) u v) S.scaleTag).snd = 0)) :
    ∃ R : BoundaryStageReferences (actualSlots S) 0 ℝ² S.circleEta
      S.circleRow, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  obtain ⟨Ψ, Kint, Pc, rpre, pre, ref, hM, hOWN, hQ, hTG, hSEL1, hSEL2, hLOC, hCOV, hPRE, hPP, hSB,
    hFM, hZB, hSCL⟩ := hport
  rw [← actualSlots_stageTags] at hOWN hQ hTG
  have href : ∀ x, ref x ∈ S.stageCentres 0 := fun x => (hSEL2 x).1
  have hpre : ∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (pre x) (ref x) < boundaryStageDomain Δ 0 * S.rho (ref x)) :=
    fun x => ⟨(hSEL2 x).2.2.2, (hSEL2 x).2.2.1⟩
  have hnum := transfer_numbers hΓ (lt_of_lt_of_le one_pos one_le_tcpGraphConst) hsgΓ hsgC
    heg hegΓ h16
  have hM' : ∀ a ∈ S.stageCentres 0, ContDiff ℝ 2 (Kint a ∘ Ψ a) := fun a ha => (hM a ha).1
  have hin := S.circle_normal_inputs
  refine ⟨portTable (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre
    pre ref href hSEL1 hpre, ?_⟩
  refine
    { prune_slot := ?_
      cloud_subset := ?_
      radius_mcb := ?_
      preimage_comparable := ?_
      dimension := ?_
      cloudy := ?_
      normal := ?_
      small_pp := ?_
      scale_zero := ?_
      small_block := ?_
      full_marker := ?_
      zero_block := ?_ }
  · exact portTable_prune_slot (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre
  · exact actualSlots_cloud_subset S (zero_le_one.trans hΔ1) 0
  · exact fun sel hsel L' _ hL x hx y hy hd => radius_mcb_of_scale_kept (actualSlots_scale_kept S) hsg sel hsel L' hL x hx y hy hd
  · exact fun x _ q₁ q₂ h₁ h₂ => preimage_comparable_of_scale_kept (actualSlots_scale_kept S) x q₁ q₂ h₁ h₂
  · exact portTable_dimension (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre finrank_euclideanSpace_fin Pc hM' (fun a ha => (hOWN a ha).2.1) hQ
  · exact portTable_cloudy (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hΛ hΔ1 hβ1 hΛΔ hreq hsep hθ (lt_of_lt_of_le one_pos one_le_tcpGraphConst) hΓ hΓ1 hsg hsgΓ hsgC hnum.2.2.2.2.2 hnum.2.2.2.1 (fun a y => (letI := inducedMetricSpace S.completion.metric; dist y a < 200 * S.rho a) ∧ ‖S.circleEta a y‖ ≤ 8) Pc (fun a ha => ⟨(hM a ha).1, fun u => ((hM a ha).2 u).2⟩) hOWN (fun a ha y hy => (hTG a ha y hy).1) (fun x => ⟨(hSEL2 x).2.1.1, (hSEL2 x).2.1.2.trans (by norm_num)⟩) hLOC hCOV (fun x hx q hq => (hPRE x hx q hq).2.1) (actualSlots_stageCloud_subset S (zero_le_one.trans hΔ1) 0) hin.2.1 hin.2.2.1
  · exact portTable_normal (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hΛ hΔ1 hμ hτ hΔΛ hV hβ1 hb he hΛΔ hreq hsep hθ hnum.2.2.2.2.1 hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hM' (fun x hx q hq => ⟨(hPRE x hx q hq).2.1, (hPRE x hx q hq).2.2⟩) (fun x hx q hq w => (hTG _ (href _) q (hPRE x hx q hq).1).2 w) (fun x hx q hq u => S.circleEta_deriv_le hγ1 (href _) (hPRE x hx q hq).1.1 u)
  · exact portTable_small_pp (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hPP
  · exact portTable_scale_zero (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hM' (fun _ => hSCL)
  · exact portTable_small_block (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hSB
  · exact portTable_full_marker (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hFM
  · exact portTable_zero_block (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hZB

open Classical in
theorem exists_boundaryEdgeSpec_of_port {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 250)
    (hsgC : sg < Γ ^ 3 / (125 * (egpGraphConst + 2 * bmConst))) (heg : 0 < eg)
    (hegΓ : eg < Γ * sg / 100) (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1) (hσc0 : 0 ≤ σc) (hσc1 : σc ≤ 1)
    (hθ : 0 ≤ θ) (h16 : 16 * bmConst * θ ≤ eg) (hsep : S.SeparatedCollarZero)
    (hport :
      letI := inducedMetricSpace S.completion.metric
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ)
        (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 1, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ egpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤ egpGraphConst) ∧
      (∀ a ∈ S.stageCentres 1, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
          Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn x)) =
            S.edgeEta a x) ∧
      (∀ a ∈ S.stageCentres 1, ∀ u,
        DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 1, ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
        ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.edgeEta a x)‖ < eg / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.edgeEta a x) (mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) x w)‖ ≤
            eg / 2 * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 1 ∧ (dist (pre x) (ref x) < 100 * Δ * S.rho (ref x) ∧ |S.edgeEta (ref x) (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 1 * S.rho (ref x) ∧
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          ‖augIntProjCLM (y - x)‖ ≤ 5 / 4 * sg * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ u : ℝ,
        ‖u - S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * (5 / 4 * sg) / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
          S.edgeEta (ref ⟨x, hx⟩) q = u ∧
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloudEnlarged 1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
        (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
          S.edgeEta (ref ⟨x, hx⟩) q = S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
      (∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
        (∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) = x) →
        ∀ L' : ℝ, 0 ≤ L' → L' * (5 / 4 * sg) ≤ 1 / 5 →
        ∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          dist y x ≤ L' * max (5 / 4 * sg * S.rho (sel y)) (5 / 4 * sg * S.rho (sel x)) →
          5 / 4 * sg * S.rho (sel x) / (5 / 3) ≤ 5 / 4 * sg * S.rho (sel y) ∧
            5 / 4 * sg * S.rho (sel y) ≤ 5 / 3 * (5 / 4 * sg * S.rho (sel x))) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
        ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
            (S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ a ∈ S.stageCentres 1, ∀ m : S.MarkerIdx,
        S.rho (S.markerCentre m) ≤ smallBlockFactor 1 * S.rho a →
        ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (m : S.MarkerIdx), S.markerStage m = 1 → ∀ p ∈ S.markerCore7 m,
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 1
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.markerCLM m y = S.rho (S.markerCentre m) ∧
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.edgeEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
          (actualSlots S).stageCloud 1 →
        200 * S.zeroRadius k / T < S.rho p →
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 1
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.zeroBlockCLM k y = 0 ∧
          ∀ v : ℝ, (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.edgeEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0))
    (hPREt : ∀ x ∈ (actualSlots S).stageCloudEnlarged 1, ∀ q₁ q₂ : W.pieceInterior ⊤,
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₁.val) = x →
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₂.val) = x →
      S.rho q₁ ≤ 5 / 3 * S.rho q₂) :
    ∃ R : BoundaryStageReferences (actualSlots S) 1 ℝ S.edgeEta
      S.edgeRow, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  obtain ⟨Ψ, Kint, Pc, rpre, pre, ref, hM, hOWN, hQ, hTG, hSEL1, hSEL2, hLOC, hCOV, hPRE, hMCb, hPP,
    hSB, hFM, hZB⟩ := hport
  rw [← actualSlots_stageTags S] at hOWN hQ hTG
  have href : ∀ x, ref x ∈ S.stageCentres 1 := fun x => (hSEL2 x).1
  have hpre : ∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (pre x) (ref x) < boundaryStageDomain Δ 1 * S.rho (ref x)) :=
    fun x => ⟨(hSEL2 x).2.2.2, (hSEL2 x).2.2.1⟩
  have hnum := transfer_numbers hΓ DifferentialGeometry.Geometry.Collapse.edgeGraphBound_pos hsgΓ hsgC heg hegΓ h16
  have hM' : ∀ a ∈ S.stageCentres 1, ContDiff ℝ 2 (Kint a ∘ Ψ a) := fun a ha => (hM a ha).1
  have hin := S.edge_normal_inputs
  have hΔ0 : (0 : ℝ) ≤ Δ := zero_le_one.trans hΔ1
  refine ⟨portTable (S := S) (E := ℝ) (actualSlots S) 1
    S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact portTable_prune_slot (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre
  · exact actualSlots_cloud_subset S hΔ0 1
  · exact radius_mcb_of_port (S := S) (Φ := actualSlots S) (st := 1) (sg := sg) hMCb
  · exact hPREt
  · exact portTable_dimension (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre
      (by rw [Module.finrank_self]; rfl) Pc hM' (fun a ha => (hOWN a ha).2.1) hQ
  · exact portTable_cloudy (S := S) (E := ℝ) (Cj := egpGraphConst) (eg' := eg / 2) (Γ := Γ) (sg := sg)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre
      hΛ hΔ1 hβ1 hΛΔ hreq hsep hθ DifferentialGeometry.Geometry.Collapse.edgeGraphBound_pos hΓ hΓ1 hsg hsgΓ hsgC hnum.2.2.2.2.2 hnum.2.2.2.1
      (fun a y => (letI := inducedMetricSpace S.completion.metric; dist y a < 100 * Δ * S.rho a) ∧
          |S.edgeEta a y| ≤ 8 * Δ ∧ S.edgeHeightRaw y ≤ 8 * Δ) Pc
      (fun a ha => ⟨(hM a ha).1, fun u => ((hM a ha).2 u).2⟩) hOWN
      (fun a ha y hy => (hTG a ha y hy).1)
      (fun x => ⟨(hSEL2 x).2.1.1, (hSEL2 x).2.1.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) hΔ0),
        (hSEL2 x).2.1.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) hΔ0)⟩) hLOC hCOV
      (fun x hx q hq => (hPRE x hx q hq).2.1)
      (actualSlots_stageCloud_subset S hΔ0 1) hin.2.1 hin.2.2.1
  · exact portTable_normal (S := S) (E := ℝ) (eg := eg) (eg' := eg / 2)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre
      hΛ hΔ1 hμ hτ hΔΛ hV hβ1 hb he hΛΔ hreq hsep hθ hnum.2.2.2.2.1 hin.1 hin.2.1 hin.2.2.1
      hin.2.2.2 hM' (fun x hx q hq => ⟨(hPRE x hx q hq).2.1, (hPRE x hx q hq).2.2⟩)
      (fun x hx q hq w => (hTG (ref ⟨x, hx⟩) (href ⟨x, hx⟩) q (hPRE x hx q hq).1).2 w)
      (fun x hx q hq u => S.edgeEta_deriv_le hσc0 hσc1 (a := ref ⟨x, hx⟩) (q := q)
        (href ⟨x, hx⟩) (hPRE x hx q hq).1.1 u)
  · exact portTable_small_pp (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hPP
  · exact portTable_scale_zero (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre hM'
      (fun h => absurd h (by decide))
  · exact portTable_small_block (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hSB
  · exact portTable_full_marker (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hFM
  · exact portTable_zero_block (S := S) (E := ℝ)
      (actualSlots S) 1 S.edgeEta S.edgeRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hZB

open Classical in
theorem exists_boundarySlimSpec_of_port {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 250)
    (hsgC : sg < Γ ^ 3 / (125 * (sgpGraphBound + 2 * bmConst))) (heg : 0 < eg)
    (hegΓ : eg < Γ * sg / 100) (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1) (hσs0 : 0 ≤ σs) (hσs1 : σs ≤ 1)
    (hθ : 0 ≤ θ) (h16 : 16 * bmConst * θ ≤ eg) (hsep : S.SeparatedCollarZero)
    (hport :
      letI := inducedMetricSpace S.completion.metric
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ)
        (rpre : (actualSlots S).stageCloudEnlarged 2 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 2 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 2, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ sgpGraphBound ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤ sgpGraphBound) ∧
      (∀ a ∈ S.stageCentres 2, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 1000000 * Δ * S.rho a ∧ |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
          Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x)) =
            S.slimEta a x) ∧
      (∀ a ∈ S.stageCentres 2, ∀ u,
        DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 2, ∀ x : W.pieceInterior ⊤, (dist x a < 1000000 * Δ * S.rho a ∧ |S.slimEta a x| ≤ 8 * (100000 * Δ)) →
        ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.slimEta a x)‖ < eg / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.slimEta a x) (mvfderiv 𝓘(ℝ, E3) (S.slimEta a) x w)‖ ≤
            eg / 2 * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 2 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 2 ∧ (dist (pre x) (ref x) < 1000000 * Δ * S.rho (ref x) ∧ |S.slimEta (ref x) (pre x)| ≤ 7 * (100000 * Δ)) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 2 * S.rho (ref x) ∧
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
          ‖augIntProjCLM (y - x)‖ ≤ 5 / 4 * sg * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ u : ℝ,
        ‖u - S.slimEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * (5 / 4 * sg) / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
          S.slimEta (ref ⟨x, hx⟩) q = u ∧
          (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloudEnlarged 2) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 2), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = x →
        (dist q (ref ⟨x, hx⟩) < 1000000 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.slimEta (ref ⟨x, hx⟩) q| ≤ 8 * (100000 * Δ)) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 2 * S.rho (ref ⟨x, hx⟩) ∧
          S.slimEta (ref ⟨x, hx⟩) q = S.slimEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
      (∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
        (∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
          (actualSlots S).stageProj 2 (S.boundaryOriginalMap (sel x).val) = x) →
        ∀ L' : ℝ, 0 ≤ L' → L' * (5 / 4 * sg) ≤ 1 / 5 →
        ∀ x ∈ (actualSlots S).stageCloudEnlarged 2,
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 2,
          dist y x ≤ L' * max (5 / 4 * sg * S.rho (sel y)) (5 / 4 * sg * S.rho (sel x)) →
          5 / 4 * sg * S.rho (sel x) / (5 / 3) ≤ 5 / 4 * sg * S.rho (sel y) ∧
            5 / 4 * sg * S.rho (sel y) ≤ 5 / 3 * (5 / 4 * sg * S.rho (sel x))) ∧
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
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 2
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
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots S).stageCloudEnlarged 2
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 2
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 2
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.zeroBlockCLM k y = 0 ∧
          ∀ v : ℝ, (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.slimEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0))
    (hPREt : ∀ x ∈ (actualSlots S).stageCloudEnlarged 2, ∀ q₁ q₂ : W.pieceInterior ⊤,
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₁.val) = x →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q₂.val) = x →
      S.rho q₁ ≤ 5 / 3 * S.rho q₂) :
    ∃ R : BoundaryStageReferences (actualSlots S) 2 ℝ S.slimEta
      S.slimRow, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  obtain ⟨Ψ, Kint, Pc, rpre, pre, ref, hM, hOWN, hQ, hTG, hSEL1, hSEL2, hLOC, hCOV, hPRE, hMCb, hPP,
    hSB, hFM, hZB⟩ := hport
  rw [← actualSlots_stageTags] at hOWN hQ hTG
  have href : ∀ x, ref x ∈ S.stageCentres 2 := fun x => (hSEL2 x).1
  have hpre : ∀ x, (actualSlots S).stageProj 2 (S.boundaryOriginalMap (pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (pre x) (ref x) < boundaryStageDomain Δ 2 * S.rho (ref x)) :=
    fun x => ⟨(hSEL2 x).2.2.2, (hSEL2 x).2.2.1⟩
  have hnum := transfer_numbers hΓ DifferentialGeometry.Geometry.Collapse.sgpGraphBound_pos hsgΓ hsgC heg hegΓ h16
  have hM' : ∀ a ∈ S.stageCentres 2, ContDiff ℝ 2 (Kint a ∘ Ψ a) := fun a ha => (hM a ha).1
  have hin := S.slim_normal_inputs
  have hΔ0 : (0 : ℝ) ≤ Δ := zero_le_one.trans hΔ1
  refine ⟨portTable (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre
    pre ref href hSEL1 hpre, ?_⟩
  refine
    { prune_slot := ?_
      cloud_subset := ?_
      radius_mcb := ?_
      preimage_comparable := ?_
      dimension := ?_
      cloudy := ?_
      normal := ?_
      small_pp := ?_
      scale_zero := ?_
      small_block := ?_
      full_marker := ?_
      zero_block := ?_ }
  · exact portTable_prune_slot (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre
  · exact actualSlots_cloud_subset S hΔ0 2
  · exact radius_mcb_of_port hMCb
  · exact hPREt
  · exact portTable_dimension (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre
      (by rw [Module.finrank_self]; rfl) Pc hM' (fun a ha => (hOWN a ha).2.1) hQ
  · exact portTable_cloudy (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre
      hΛ hΔ1 hβ1 hΛΔ hreq hsep hθ DifferentialGeometry.Geometry.Collapse.sgpGraphBound_pos hΓ hΓ1 hsg hsgΓ hsgC hnum.2.2.2.2.2 hnum.2.2.2.1
      (fun a y => (letI := inducedMetricSpace S.completion.metric; dist y a < 1000000 * Δ * S.rho a) ∧
          |S.slimEta a y| ≤ 8 * (100000 * Δ)) Pc
      (fun a ha => ⟨(hM a ha).1, fun u => ((hM a ha).2 u).2⟩) hOWN
      (fun a ha y hy => (hTG a ha y hy).1)
      (fun x => ⟨(hSEL2 x).2.1.1, (hSEL2 x).2.1.2.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hΔ0))⟩) hLOC hCOV
      (fun x hx q hq => (hPRE x hx q hq).2.1)
      (actualSlots_stageCloud_subset S hΔ0 2) hin.2.1 hin.2.2.1
  · exact portTable_normal (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre
      hΛ hΔ1 hμ hτ hΔΛ hV hβ1 hb he hΛΔ hreq hsep hθ hnum.2.2.2.2.1 hin.1 hin.2.1 hin.2.2.1
      hin.2.2.2 hM' (fun x hx q hq => ⟨(hPRE x hx q hq).2.1, (hPRE x hx q hq).2.2⟩)
      (fun x hx q hq w => (hTG _ (href _) q (hPRE x hx q hq).1).2 w)
      (fun x hx q hq u => S.slimEta_deriv_le hσs0 hσs1 (href _) (hPRE x hx q hq).1.1 u)
  · exact portTable_small_pp (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hPP
  · exact portTable_scale_zero (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre hM'
      (fun h => absurd h (by decide))
  · exact portTable_small_block (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hSB
  · exact portTable_full_marker (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hFM
  · exact portTable_zero_block (actualSlots S) 2 S.slimEta S.slimRow Ψ Kint rpre pre ref href hSEL1 hpre hM' hZB

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
