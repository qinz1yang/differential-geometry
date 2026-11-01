import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedOriginalMap
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Carrier

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

namespace LocalPacketsOnB

variable (F : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
  V vs U₁ U₂ Ue₁ Ue₂)

def edgeBHeight (x : X) : ℝ :=
  F.edgeB.smoothing x / ρ x

def edgeBSum (x : X) : ℝ :=
  ∑ j : F.edgeB.finite_centres.toFinset, F.edgeB.cutoff j x

def edgeBMarker (x : X) : ℝ :=
  cgpEdgeH (F.edgeBHeight x / Δ) * cfsRamp lc87EdgeTransition (1 / 2) 1 (F.edgeBSum x)

def edgeBDomain : Set X :=
  {x | ∃ j ∈ F.edgeB.centres, x ∈ ball j (100 * Δ * ρ j) ∧ |F.edgeB.coord j x| < 10 * Δ ∧
    Δ / 10 < F.edgeBHeight x ∧ F.edgeBHeight x < 10 * Δ}

def weakEdgeBlockOn (x : X) : ℝ × ℝ :=
  (ρ x * F.edgeBHeight x * F.edgeBMarker x, ρ x * F.edgeBMarker x)

theorem weakEdgeBlockOn_eq (x : X) :
    F.weakEdgeBlockOn x =
      (F.edgeB.smoothing x * F.edgeBMarker x, ρ x * F.edgeBMarker x) := by
  have h := (hρ x).ne'
  unfold weakEdgeBlockOn edgeBHeight
  rw [mul_comm (ρ x) (F.edgeB.smoothing x / ρ x), div_mul_cancel₀ _ h]

theorem continuous_edgeBHeight : Continuous F.edgeBHeight :=
  F.edgeB.lipschitz_smoothing.continuous.div F.contMDiff_scale.continuous fun x => (hρ x).ne'

theorem isOpen_edgeBDomain : IsOpen F.edgeBDomain := by
  have h : F.edgeBDomain = ⋃ j ∈ F.edgeB.centres, (ball j (100 * Δ * ρ j) ∩
      F.edgeB.coord j ⁻¹' Ioo (-(10 * Δ)) (10 * Δ)) ∩
      F.edgeBHeight ⁻¹' Ioo (Δ / 10) (10 * Δ) := by
    ext x
    simp only [edgeBDomain, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioo,
      abs_lt, exists_prop]
    constructor
    · rintro ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
    · rintro ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
  rw [h]
  refine isOpen_biUnion fun j hj => IsOpen.inter ?_
    (isOpen_Ioo.preimage F.continuous_edgeBHeight)
  exact (F.edgeB.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball
    isOpen_Ioo

theorem contMDiff_edgeBSum (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F.edgeBSum := by
  unfold edgeBSum
  exact contMDiff_finsetSum fun j _ => F.contMDiff_edgeB_cutoff hΛ hΔ hμ hτ hΔΛ j.1

theorem exists_edgeB_cutoff_ne_zero_of_half_le {x : X} (hx : 1 / 2 ≤ F.edgeBSum x) :
    ∃ j ∈ F.edgeB.centres, F.edgeB.cutoff j x ≠ 0 := by
  have hne : F.edgeBSum x ≠ 0 := by linarith only [hx]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨j.1, (Set.Finite.mem_toFinset _).mp j.2, hj⟩

theorem mem_edgeBDomain_of_cutoff_ne_zero (hΔ : 0 < Δ) {j x : X} (hjx : F.edgeB.cutoff j x ≠ 0)
    (h1 : Δ / 5 ≤ F.edgeBHeight x) (h2 : F.edgeBHeight x ≤ 9 * Δ) :
    x ∈ F.edgeBDomain := by
  obtain ⟨hj, hball, hcoord, -⟩ := F.edgeB.mem_of_cutoff_ne_zero hΔ hjx
  have hrj := hρ j
  refine ⟨j, hj, ?_, by linarith only [hΔ, hcoord], by linarith only [hΔ, h1],
    by linarith only [hΔ, h2]⟩
  have h := (inv_mul_lt_iff₀ hrj).mp hball
  rw [mem_ball]
  linarith only [h]

omit [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] in
private theorem contMDiff_edgeMarker_of_height_BAUGA
    {height cutoffSum : X → ℝ} {scale : ℝ} (hscale : 0 < scale)
    (hheight : Continuous height)
    (hsum : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ cutoffSum)
    (hheight_smooth : ∀ x, 1 / 2 ≤ cutoffSum x → scale / 5 ≤ height x →
      height x ≤ 9 * scale → ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ height x) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun x => cgpEdgeH (height x / scale) *
        cfsRamp lc87EdgeTransition (1 / 2) 1 (cutoffSum x)) := by
  intro x
  by_cases hx : cutoffSum x < 1 / 2
  · have h0 : (fun y => cgpEdgeH (height y / scale) *
        cfsRamp lc87EdgeTransition (1 / 2) 1 (cutoffSum y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hsum.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      rw [cfsRamp_eq_zero (fun y hy => lc87EdgeTransition_eq_zero hy)
        (by norm_num1) hy.le, mul_zero]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  have hx' : 1 / 2 ≤ cutoffSum x := not_lt.mp hx
  have hcont : Continuous fun y => height y / scale := hheight.div_const scale
  by_cases hlow : height x / scale < 1 / 5
  · have h0 : (fun y => cgpEdgeH (height y / scale) *
        cfsRamp lc87EdgeTransition (1 / 2) 1 (cutoffSum y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlow)] with y hy
      rw [cgpEdgeH_eq_zero_of_le hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  by_cases hhigh : 9 < height x / scale
  · have h0 : (fun y => cgpEdgeH (height y / scale) *
        cfsRamp lc87EdgeTransition (1 / 2) 1 (cutoffSum y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hhigh)] with y hy
      rw [cgpEdgeH_eq_zero_of_ge hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  have h1 : scale / 5 ≤ height x := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      (le_div_iff₀ hscale).mp (not_lt.mp hlow)
  have h2 : height x ≤ 9 * scale := (div_le_iff₀ hscale).mp (not_lt.mp hhigh)
  have hH := hheight_smooth x hx' h1 h2
  have hA : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => cgpEdgeH (height y / scale)) x :=
    (cgpEdgeH_contDiff.comp (contDiff_id.div_const scale)).contMDiff.contMDiffAt.comp x hH
  have hB : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => cfsRamp lc87EdgeTransition (1 / 2) 1 (cutoffSum y)) x :=
    (contDiff_cfsRamp lc87EdgeTransition_contDiff _ _).contMDiff.contMDiffAt.comp x (hsum x)
  exact hA.mul hB

theorem contMDiff_edgeBMarker (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F.edgeBMarker := by
  refine contMDiff_edgeMarker_of_height_BAUGA
    (height := F.edgeBHeight) (cutoffSum := F.edgeBSum)
    hΔ F.continuous_edgeBHeight
    (F.contMDiff_edgeBSum hΛ hΔ hμ hτ hΔΛ) ?_
  intro x hx h1 h2
  obtain ⟨j, -, hjx⟩ := F.exists_edgeB_cutoff_ne_zero_of_half_le hx
  obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := F.mem_edgeBDomain_of_cutoff_ne_zero hΔ hjx h1 h2
  exact F.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le hk2.le

theorem edgeBMarker_ne_zero (hΔ : 0 < Δ) {x : X} (hx : F.edgeBMarker x ≠ 0) :
    Δ / 5 ≤ F.edgeBHeight x ∧ F.edgeBHeight x ≤ 9 * Δ ∧
      1 / 2 ≤ F.edgeBSum x := by
  rw [edgeBMarker] at hx
  have hH : cgpEdgeH (F.edgeBHeight x / Δ) ≠ 0 := left_ne_zero_of_mul hx
  have hR : cfsRamp lc87EdgeTransition (1 / 2) 1 (F.edgeBSum x) ≠ 0 :=
    right_ne_zero_of_mul hx
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    apply hH
    refine cgpEdgeH_eq_zero_of_le ?_
    rw [div_le_iff₀ hΔ]
    linarith only [hΔ, not_le.mp hlt]
  · by_contra hlt
    apply hH
    refine cgpEdgeH_eq_zero_of_ge ?_
    rw [le_div_iff₀ hΔ]
    linarith only [hΔ, not_le.mp hlt]
  · by_contra hlt
    exact hR (cfsRamp_eq_zero (fun y hy => lc87EdgeTransition_eq_zero hy) (by norm_num1)
      (not_le.mp hlt).le)

theorem tsupport_edgeBMarker_subset_domain (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    tsupport F.edgeBMarker ⊆ F.edgeBDomain := by
  have hsum := (F.contMDiff_edgeBSum hΛ hΔ hμ hτ hΔΛ).continuous
  have hht := F.continuous_edgeBHeight
  let S : Set X := {x | Δ / 5 ≤ F.edgeBHeight x ∧ F.edgeBHeight x ≤ 9 * Δ ∧
    1 / 2 ≤ F.edgeBSum x}
  have hS : IsClosed S :=
    (isClosed_le continuous_const hht).inter ((isClosed_le hht continuous_const).inter
      (isClosed_le continuous_const hsum))
  have hsupp : Function.support F.edgeBMarker ⊆ S := fun x hx =>
    F.edgeBMarker_ne_zero hΔ hx
  intro x hx
  obtain ⟨h1, h2, h3⟩ := closure_minimal hsupp hS hx
  obtain ⟨j, -, hjx⟩ := F.exists_edgeB_cutoff_ne_zero_of_half_le h3
  exact F.mem_edgeBDomain_of_cutoff_ne_zero hΔ hjx h1 h2

theorem tsupport_edgeBMarker_subset_closedBalls (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    tsupport F.edgeBMarker ⊆ ⋃ j ∈ F.edgeB.centres, closedBall j (14 * Δ * ρ j) := by
  have hsum := (F.contMDiff_edgeBSum hΛ hΔ hμ hτ hΔΛ).continuous
  have hclosed : IsClosed (⋃ j ∈ F.edgeB.centres, closedBall j (14 * Δ * ρ j)) :=
    F.edgeB.finite_centres.isClosed_biUnion fun _ _ => isClosed_closedBall
  have hS : IsClosed {x | 1 / 2 ≤ F.edgeBSum x} := isClosed_le continuous_const hsum
  have hsub : tsupport F.edgeBMarker ⊆ {x | 1 / 2 ≤ F.edgeBSum x} :=
    closure_minimal (fun x hx => (F.edgeBMarker_ne_zero hΔ hx).2.2) hS
  intro x hx
  obtain ⟨j, hj, hjx⟩ := F.exists_edgeB_cutoff_ne_zero_of_half_le (hsub hx)
  exact mem_biUnion hj
    ((F.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).1 (subset_tsupport _ hjx))

theorem tsupport_edgeBMarker_subset_region (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    tsupport F.edgeBMarker ⊆ U₁ := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp
    (F.tsupport_edgeBMarker_subset_closedBalls hΛ hΔ hμ hτ hΔΛ hx)
  refine F.edgeB_domain j hj (closedBall_subset_ball ?_ hxj)
  exact mul_lt_mul_of_pos_right (by linarith only [hΔ]) (hρ j)

theorem edgeBMarker_mem_Icc (x : X) : F.edgeBMarker x ∈ Icc (0 : ℝ) 1 := by
  have h1 := cgpEdgeH_mem_Icc (F.edgeBHeight x / Δ)
  have h2 := cfsRamp_mem_Icc lc87EdgeTransition_mem_Icc (1 / 2) 1 (F.edgeBSum x)
  rw [edgeBMarker]
  constructor
  · exact mul_nonneg h1.1 h2.1
  · exact (mul_le_mul_of_nonneg_right h1.2 h2.1).trans (by rw [one_mul]; exact h2.2)

theorem contMDiff_weakEdgeBlockOn (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) ∞ F.weakEdgeBlockOn := by
  have hz := F.contMDiff_edgeBMarker hΛ hΔ hμ hτ hΔΛ
  have hρs := F.contMDiff_scale
  have hfst : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      fun x => ρ x * F.edgeBHeight x * F.edgeBMarker x := by
    intro x
    by_cases hx : x ∈ tsupport F.edgeBMarker
    · obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ :=
        F.tsupport_edgeBMarker_subset_domain hΛ hΔ hμ hτ hΔΛ hx
      have hH : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F.edgeBHeight x :=
        F.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le hk2.le
      exact ((hρs x).mul hH).mul (hz x)
    · have h0 : (fun x => ρ x * F.edgeBHeight x * F.edgeBMarker x) =ᶠ[𝓝 x]
          fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  exact hfst.prodMk_space (hρs.mul hz)

theorem tsupport_weakEdgeBlockOn_subset :
    tsupport F.weakEdgeBlockOn ⊆ tsupport F.edgeBMarker := by
  refine closure_mono fun x hx => ?_
  rw [mem_support] at hx ⊢
  intro h0
  apply hx
  rw [weakEdgeBlockOn, h0, mul_zero, mul_zero]
  rfl

end LocalPacketsOnB

end Carrier

section Original

attribute [local instance] interiorCharted interiorManifold

variable {W : CompactCarrier.{0}} (g : SmoothRiemannianMetric W.model W.Carrier)
  [ConnectedSpace (W.pieceInterior ⊤)] (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤))
  {ρ : W.pieceInterior ⊤ → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤)}

theorem contMDiff_weakEdgeBlockW :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : LocalPacketsOnB (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) ρ hρ Λ β Δ σs K σc
        μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        {x | ENNReal.ofReal 10 < distanceToBoundary W g x} U₂ Ue₁ Ue₂),
      0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 →
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val.extend F.weakEdgeBlockOn 0) := by
  let _ := inducedMetricSpace ĝ
  intro _ F hΛ hΔ hμ hτ hΔΛ
  refine contMDiff_extend_zero_of_tsupport_subset_distanceToBoundary g
    (c := 10) (by norm_num1) ?_ (F.contMDiff_weakEdgeBlockOn hΛ hΔ hμ hτ hΔΛ)
  intro x hx
  have h : ENNReal.ofReal 10 < distanceToBoundary W g x :=
    F.tsupport_edgeBMarker_subset_region hΛ hΔ hμ hτ hΔΛ
      (F.tsupport_weakEdgeBlockOn_subset hx)
  exact h.le

theorem weakEdgeBlockW_edgePrime_formula :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : LocalPacketsOnB (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) ρ hρ Λ β Δ σs K σc
        μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        {x | ENNReal.ofReal 10 < distanceToBoundary W g x} U₂ Ue₁ Ue₂) (x : W.pieceInterior ⊤),
      Subtype.val.extend F.weakEdgeBlockOn 0 x.val =
        (ρ x * F.edgeBHeight x * F.edgeBMarker x, ρ x * F.edgeBMarker x) := by
  intro _ F x
  exact Subtype.val_injective.extend_apply _ _ x

theorem weakEdgeBlockW_eq_zero_of_notMem :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : LocalPacketsOnB (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) ρ hρ Λ β Δ σs K σc
        μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        {x | ENNReal.ofReal 10 < distanceToBoundary W g x} U₂ Ue₁ Ue₂) {y : W.Carrier},
      y ∉ (W.pieceInterior ⊤ : Set W.Carrier) →
      Subtype.val.extend F.weakEdgeBlockOn 0 y = 0 := by
  intro _ F y hy
  exact extend_apply' _ _ y fun ⟨a, ha⟩ => hy (ha ▸ a.2)

end Original

end DifferentialGeometry.Geometry.Collapse
