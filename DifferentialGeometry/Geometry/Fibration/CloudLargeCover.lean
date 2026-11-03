module

public import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherence
public import DifferentialGeometry.Geometry.Fibration.EdgeSupportLink
public import DifferentialGeometry.Geometry.Metric.LargeCloudCoverBindings

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_cloud_cover_of_scale_ratio (S St : Set H) (hSSt : S ⊆ St) (hS : TotallyBounded S)
    (r : H → ℝ) {rmin R : ℝ} (hrmin : 0 < rmin) (hlower : ∀ x ∈ S, rmin ≤ r x)
    (hupper : ∀ x ∈ S, r x ≤ R) (k : ℕ) (plane : H → Submodule ℝ H)
    [∀ x, FiniteDimensional ℝ (plane x)] (hdim : ∀ x ∈ S, Module.finrank ℝ (plane x) = k)
    {bb δc : ℝ} (hbb : 1 ≤ bb)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * bb * max (r y) (r x) →
      r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ S, hausdorffEDist (St ∩ ball x (r x / δc))
      ((AffineSubspace.mk' x (plane x) : Set H) ∩ ball x (r x / δc)) ≤
        ENNReal.ofReal (δc * r x)) :
    ∃ T : Set H, T ⊆ S ∧ T.Finite ∧ T.PairwiseDisjoint (fun i => ball i (r i)) ∧
      (∀ x ∈ S, ∃ i ∈ T, dist x i < 3 * r i ∧ r x ≤ 2 * r i) ∧
      (⋃ x ∈ S, ball x (8 * bb * r x)) ⊆ ⋃ i ∈ T, ball i (20 * bb * r i) ∧
      (⋃ i ∈ T, ball i (20 * bb * r i)) ⊆ ⋃ i ∈ T, ball i (30 * bb * r i) ∧
      ∀ x ∈ S,
        ((T ∩ {i | (closedBall i (80 * bb * r i) ∩ ball x (30 * bb * r x)).Nonempty}).ncard : ℝ) ≤
          (1 + 2 * (5 / 3) * 165 * bb) ^ k ∧
        ∀ i ∈ T, (closedBall i (80 * bb * r i) ∩ ball x (30 * bb * r x)).Nonempty →
          r x / (5 / 3) ≤ r i ∧ r i ≤ (5 / 3) * r x ∧ dist i x < 165 * bb * r x ∧
          ‖(plane x)ᗮ.starProjection (i - x)‖ ≤ δc * r x ∧
          ‖(plane i)ᗮ.starProjection - (plane x)ᗮ.starProjection‖ ≤ 6 * (5 / 3 + 1) * δc := by
  have hbpos : 0 < bb := zero_lt_one.trans_le hbb
  obtain ⟨T, hTS, hfin, hdisj, hcover, htube, hJ⟩ :=
    exists_large_cloud_cover_of_blueprint_smallness S St hSSt hS r (fun x : S => plane x) k
      (fun x => hdim x x.2) rmin R bb (5 / 3) δc hrmin hlower hupper hbb (by norm_num) hδ hds
      hscale (fun x => hcloud x x.2)
  refine ⟨T, hTS, hfin, hdisj, fun x hx => ?_, htube, ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1, h2⟩ := hcover x hx
    exact ⟨i, hi, h2, h1⟩
  · refine iUnion₂_mono fun i hi => _root_.Metric.ball_subset_ball ?_
    have hri : 0 < r i := hrmin.trans_le (hlower i (hTS hi))
    nlinarith
  · obtain ⟨hcard, hloc⟩ := hJ ⟨x, hx⟩
    have hrx : 0 < r x := hrmin.trans_le (hlower x hx)
    refine ⟨hcard.trans (pow_le_pow_left₀ (by positivity) ?_ k), fun i hi hmeet => ?_⟩
    · have : (80 : ℝ) * (5 / 3) + 31 ≤ 165 := by norm_num
      nlinarith
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hloc i ⟨hi, hmeet⟩
      refine ⟨h1, h2, h3.trans_le ?_, h4, h5⟩
      have : (80 : ℝ) * (5 / 3) + 31 ≤ 165 := by norm_num
      have h0 : 0 ≤ bb * r x := by positivity
      nlinarith

end Generic

theorem exists_pos_bounds {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (f : Y → ℝ)
    (hf : Continuous f) (hpos : ∀ p, 0 < f p) : ∃ m M : ℝ, 0 < m ∧ ∀ p, m ≤ f p ∧ f p ≤ M := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, 1, one_pos, fun p => (IsEmpty.false p).elim⟩
  · obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    obtain ⟨p₁, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    exact ⟨f p₀, f p₁, hpos p₀, fun p => ⟨hmin (mem_univ p), hmax (mem_univ p)⟩⟩

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN''
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN''
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC''
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem continuous_cgpGlobalMap_and_cgpProjMap
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8)
    (t : Finset (GlobalBlockIndex P.toLocalChartFamily P.zero)) :
    Continuous (cgpGlobalMap P.toLocalChartFamily P.zero) ∧
      Continuous (cgpProjMap P.toLocalChartFamily P.zero t) := by
  have hc : Continuous (cgpGlobalMap P.toLocalChartFamily P.zero) :=
    (rowE P.toLocalChartFamilyE P.zero hΛ hΔ hμ hτ hΔΛ he).continuous
  refine ⟨hc, ?_⟩
  classical
  exact (ContinuousLinearMap.continuous _).comp hc

theorem exists_finite_circle_cloud_cover
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) {bb sg δc : ℝ} (hbb : 1 ≤ bb) (hsg : 0 < sg)
    (hbsg : 128 * bb * sg ≤ 1 / 5)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7, Module.finrank ℝ (plane x) = 2)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7,
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc)) ≤
        ENNReal.ofReal (δc * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) :
    ∃ T' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      T' ⊆ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7 ∧
      T'.Finite ∧
      T'.PairwiseDisjoint
        (fun i => ball i (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i)) ∧
      (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ∃ i ∈ T', dist x i < 3 * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i ∧
          scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ≤
            2 * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i) ∧
      (⋃ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ball x (8 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) ⊆
        ⋃ i ∈ T', ball i (20 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i) ∧
      (⋃ i ∈ T', ball i (20 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i)) ⊆
        ⋃ i ∈ T', ball i (30 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i) ∧
      ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ((T' ∩ {i | (closedBall i (80 * bb *
            scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i) ∩
          ball x (30 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)).Nonempty}
          ).ncard : ℝ) ≤ (1 + 2 * (5 / 3) * 165 * bb) ^ 2 ∧
        ∀ i ∈ T', (closedBall i (80 * bb *
            scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i) ∩
          ball x (30 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)).Nonempty →
          scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / (5 / 3) ≤
            scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i ∧
          scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg i ≤
            (5 / 3) * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ∧
          dist i x < 165 * bb * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ∧
          ‖(plane x)ᗮ.starProjection (i - x)‖ ≤
            δc * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ∧
          ‖(plane i)ᗮ.starProjection - (plane x)ᗮ.starProjection‖ ≤ 6 * (5 / 3 + 1) * δc := by
  obtain ⟨hc, -⟩ := continuous_cgpGlobalMap_and_cgpProjMap P hΛ hΔ hμ hτ hΔΛ he ∅
  obtain ⟨m, M, hm, hmM⟩ := exists_pos_bounds ρ P.contMDiff_scale.continuous hρ
  obtain ⟨hr, -, hmc⟩ := first_cloud_scale P.toLocalChartFamily P.zero hsg.le hbsg
  have hsub : cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7 ⊆
      range (cgpGlobalMap P.toLocalChartFamily P.zero) := image_subset_range _ _
  refine exists_cloud_cover_of_scale_ratio _ _ (image_mono (circleCloudSet_mono _ _ (by norm_num)))
    ((isCompact_range hc).totallyBounded.subset hsub) _ (R := sg * M) (mul_pos hsg hm) ?_ ?_ 2 plane
    hdim hbb
    (fun x hx y hy hd => hmc x (hsub hx) y (hsub hy) hd) hδ hds hcloud
  · rintro _ ⟨p, -, rfl⟩
    rw [hr]
    exact mul_le_mul_of_nonneg_left (hmM p).1 hsg.le
  · rintro _ ⟨p, -, rfl⟩
    rw [hr]
    exact mul_le_mul_of_nonneg_left (hmM p).2 hsg.le

theorem exists_finite_edge_cloud_cover
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (he : e ≤ 1 / 8)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hselect : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) (select x) = x)
    {bb sg δc : ℝ} (hbb : 1 ≤ bb) (hsg : 0 < sg) (hbsg : 128 * bb * sg ≤ 1 / 5)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
        edgeCloudSet P.toLocalChartFamily 7, Module.finrank ℝ (plane x) = 1)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7,
      hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
          (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
          ball x (sg * ρ (select x) / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (sg * ρ (select x) / δc)) ≤ ENNReal.ofReal (δc * (sg * ρ (select x)))) :
    ∃ T' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      T' ⊆ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
        edgeCloudSet P.toLocalChartFamily 7 ∧
      T'.Finite ∧ T'.PairwiseDisjoint (fun i => ball i (sg * ρ (select i))) ∧
      (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
          edgeCloudSet P.toLocalChartFamily 7,
        ∃ i ∈ T', dist x i < 3 * (sg * ρ (select i)) ∧
          sg * ρ (select x) ≤ 2 * (sg * ρ (select i))) ∧
      (⋃ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
          edgeCloudSet P.toLocalChartFamily 7, ball x (8 * bb * (sg * ρ (select x)))) ⊆
        ⋃ i ∈ T', ball i (20 * bb * (sg * ρ (select i))) ∧
      (⋃ i ∈ T', ball i (20 * bb * (sg * ρ (select i)))) ⊆
        ⋃ i ∈ T', ball i (30 * bb * (sg * ρ (select i))) ∧
      ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
          edgeCloudSet P.toLocalChartFamily 7,
        ((T' ∩ {i | (closedBall i (80 * bb * (sg * ρ (select i))) ∩
          ball x (30 * bb * (sg * ρ (select x)))).Nonempty}).ncard : ℝ) ≤
          (1 + 2 * (5 / 3) * 165 * bb) ^ 1 ∧
        ∀ i ∈ T', (closedBall i (80 * bb * (sg * ρ (select i))) ∩
          ball x (30 * bb * (sg * ρ (select x)))).Nonempty →
          sg * ρ (select x) / (5 / 3) ≤ sg * ρ (select i) ∧
          sg * ρ (select i) ≤ (5 / 3) * (sg * ρ (select x)) ∧
          dist i x < 165 * bb * (sg * ρ (select x)) ∧
          ‖(plane x)ᗮ.starProjection (i - x)‖ ≤ δc * (sg * ρ (select x)) ∧
          ‖(plane i)ᗮ.starProjection - (plane x)ᗮ.starProjection‖ ≤ 6 * (5 / 3 + 1) * δc := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hsmall]
  obtain ⟨-, hc⟩ := continuous_cgpGlobalMap_and_cgpProjMap P hΛ hΔ0 hμ hτ hΔΛ he
    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
  obtain ⟨m, M, hm, hmM⟩ := exists_pos_bounds ρ P.contMDiff_scale.continuous hρ
  have hsub := image_mono (f := cgpProjMap P.toLocalChartFamily P.zero
    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) (edgeCloudSet_mono P.toLocalChartFamily hΔ0.le
      (by norm_num : (7 : ℝ) ≤ 8))
  have hmc := edge_cloud_mcb P.toLocalChartFamily P.zero hΔ hΛ hsmall select hselect hsg.le
    (by linarith only [hbb] : (0 : ℝ) ≤ 128 * bb) hbsg
  refine exists_cloud_cover_of_scale_ratio _ _ hsub
    ((isCompact_range hc).totallyBounded.subset (image_subset_range _ _))
    (fun x => sg * ρ (select x)) (R := sg * M) (mul_pos hsg hm)
    (fun x _ => mul_le_mul_of_nonneg_left (hmM _).1 hsg.le)
    (fun x _ => mul_le_mul_of_nonneg_left (hmM _).2 hsg.le) 1 plane hdim hbb
    (fun x hx y hy hd => hmc x (hsub hx) y (hsub hy) hd) hδ hds hcloud

theorem exists_finite_slim_cloud_cover
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (he : e ≤ 1 / 8)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hselect : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) '' slimCloudSet P.toLocalChartFamily 8,
      cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (select x) = x)
    {bb sg δc : ℝ} (hbb : 1 ≤ bb) (hsg : 0 < sg) (hbsg : 128 * bb * sg ≤ 1 / 5)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
        slimCloudSet P.toLocalChartFamily 7, Module.finrank ℝ (plane x) = 1)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) '' slimCloudSet P.toLocalChartFamily 7,
      hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) '' slimCloudSet P.toLocalChartFamily 8 ∩
          ball x (sg * ρ (select x) / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (sg * ρ (select x) / δc)) ≤ ENNReal.ofReal (δc * (sg * ρ (select x)))) :
    ∃ T' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      T' ⊆ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
        slimCloudSet P.toLocalChartFamily 7 ∧
      T'.Finite ∧ T'.PairwiseDisjoint (fun i => ball i (sg * ρ (select i))) ∧
      (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
          slimCloudSet P.toLocalChartFamily 7,
        ∃ i ∈ T', dist x i < 3 * (sg * ρ (select i)) ∧
          sg * ρ (select x) ≤ 2 * (sg * ρ (select i))) ∧
      (⋃ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
          slimCloudSet P.toLocalChartFamily 7, ball x (8 * bb * (sg * ρ (select x)))) ⊆
        ⋃ i ∈ T', ball i (20 * bb * (sg * ρ (select i))) ∧
      (⋃ i ∈ T', ball i (20 * bb * (sg * ρ (select i)))) ⊆
        ⋃ i ∈ T', ball i (30 * bb * (sg * ρ (select i))) ∧
      ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) ''
          slimCloudSet P.toLocalChartFamily 7,
        ((T' ∩ {i | (closedBall i (80 * bb * (sg * ρ (select i))) ∩
          ball x (30 * bb * (sg * ρ (select x)))).Nonempty}).ncard : ℝ) ≤
          (1 + 2 * (5 / 3) * 165 * bb) ^ 1 ∧
        ∀ i ∈ T', (closedBall i (80 * bb * (sg * ρ (select i))) ∩
          ball x (30 * bb * (sg * ρ (select x)))).Nonempty →
          sg * ρ (select x) / (5 / 3) ≤ sg * ρ (select i) ∧
          sg * ρ (select i) ≤ (5 / 3) * (sg * ρ (select x)) ∧
          dist i x < 165 * bb * (sg * ρ (select x)) ∧
          ‖(plane x)ᗮ.starProjection (i - x)‖ ≤ δc * (sg * ρ (select x)) ∧
          ‖(plane i)ᗮ.starProjection - (plane x)ᗮ.starProjection‖ ≤ 6 * (5 / 3 + 1) * δc := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hsmall]
  obtain ⟨-, hc⟩ := continuous_cgpGlobalMap_and_cgpProjMap P hΛ hΔ0 hμ hτ hΔΛ he
    (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
  obtain ⟨m, M, hm, hmM⟩ := exists_pos_bounds ρ P.contMDiff_scale.continuous hρ
  have hsub := image_mono (f := cgpProjMap P.toLocalChartFamily P.zero
    (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) (slimCloudSet_mono P.toLocalChartFamily hΔ0.le
      (by norm_num : (7 : ℝ) ≤ 8))
  have hmc := slim_cloud_mcb P.toLocalChartFamily P.zero hΔ hΛ hsmall select hselect hsg.le
    (by linarith only [hbb] : (0 : ℝ) ≤ 128 * bb) hbsg
  refine exists_cloud_cover_of_scale_ratio _ _ hsub
    ((isCompact_range hc).totallyBounded.subset (image_subset_range _ _))
    (fun x => sg * ρ (select x)) (R := sg * M) (mul_pos hsg hm)
    (fun x _ => mul_le_mul_of_nonneg_left (hmM _).1 hsg.le)
    (fun x _ => mul_le_mul_of_nonneg_left (hmM _).2 hsg.le) 1 plane hdim hbb
    (fun x hx y hy hd => hmc x (hsub hx) y (hsub hy) hd) hδ hds hcloud

end DifferentialGeometry.Geometry.Collapse
