module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudLargeCover
public import DifferentialGeometry.Geometry.Metric.LargeCloudSpectralJets
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section CloudLargeCoverApplications

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_finite_edge_cloud_cover_with_constant_bound
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (he : e < 1 / 40)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hselect : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) (select x) = x)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7,
      Module.finrank ℝ (plane x) = 1)
    {δc : ℝ} (hδ : 0 < δc) (hδ' : δc ≤ 3 / 2596)
    (hcloud : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7,
      hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
          (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
          ball x (1 / 640 * ρ (select x) / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (1 / 640 * ρ (select x) / δc)) ≤ ENNReal.ofReal (δc * (1 / 640 * ρ (select x)))) :
    ∃ T' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      T' ⊆ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
        edgeCloudSet P.toLocalChartFamily 7 ∧ T'.Finite ∧
      (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
          edgeCloudSet P.toLocalChartFamily 7,
        ∃ i ∈ T', dist x i < 3 * (1 / 640 * ρ (select i))) ∧
      ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
          edgeCloudSet P.toLocalChartFamily 7,
        ((T' ∩ {i | (closedBall i (80 * (1 / 640 * ρ (select i))) ∩
          ball x (8 * (1 / 640 * ρ (select x)))).Nonempty}).ncard : ℝ) ≤ 551 := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * 1 * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))) := by
    refine le_min ?_ (le_min ?_ ?_) <;> norm_num <;> linarith
  obtain ⟨T', hTS, hfin, -, hcover, -, -, hJ⟩ := exists_finite_edge_cloud_cover P hΛ hΔ hμ hτ (by linarith)
    hsmall select hselect le_rfl (by norm_num : (0 : ℝ) < 1 / 640) (by norm_num) plane hdim hδ
    hds hcloud
  refine ⟨T', hTS, hfin, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1, -⟩ := hcover x hx
    exact ⟨i, hi, h1⟩
  · have hrx : 0 < 1 / 640 * ρ (select x) := by have := hρ (select x); positivity
    have hsub : T' ∩ {i | (closedBall i (80 * (1 / 640 * ρ (select i))) ∩
          ball x (8 * (1 / 640 * ρ (select x)))).Nonempty} ⊆
        T' ∩ {i | (closedBall i (80 * 1 * (1 / 640 * ρ (select i))) ∩
          ball x (30 * 1 * (1 / 640 * ρ (select x)))).Nonempty} := by
      rintro i ⟨hi, z, hz1, hz2⟩
      refine ⟨hi, z, by rw [mul_one]; exact hz1, ?_⟩
      exact _root_.Metric.ball_subset_ball (by nlinarith) hz2
    have hle := (Set.ncard_le_ncard hsub (hfin.subset inter_subset_left))
    calc ((T' ∩ {i | (closedBall i (80 * (1 / 640 * ρ (select i))) ∩
          ball x (8 * (1 / 640 * ρ (select x)))).Nonempty}).ncard : ℝ) ≤
        ((T' ∩ {i | (closedBall i (80 * 1 * (1 / 640 * ρ (select i))) ∩
          ball x (30 * 1 * (1 / 640 * ρ (select x)))).Nonempty}).ncard : ℝ) := by
          exact_mod_cast hle
      _ ≤ 551 := by
          have h' := (hJ x hx).1
          norm_num at h' ⊢
          exact h'

end CloudLargeCoverApplications

local instance instMetricNSJ {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSJ {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSJ {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section Inputs

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem first_cloud_spectral_inputs
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) {L' sg : ℝ} (hsg : 0 < sg)
    (hLsg : L' * sg ≤ 1 / 5) :
    cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7 ⊆
        cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 8 ∧
      TotallyBounded
        (cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7) ∧
      (∃ rmin R : ℝ, 0 < rmin ∧
        (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
          rmin ≤ scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x) ∧
        ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
          scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ≤ R) ∧
      ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        ∀ y ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
        dist y x ≤ L' * max (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg y)
          (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x) →
        scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / (5 / 3) ≤
            scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg y ∧
          scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg y ≤
            (5 / 3) * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x := by
  obtain ⟨hc, -⟩ := continuous_cgpGlobalMap_and_cgpProjMap P hΛ hΔ hμ hτ hΔΛ he ∅
  obtain ⟨m, M, hm, hmM⟩ := DifferentialGeometry.Topology.Continuous.exists_pos_bounds_of_continuous ρ P.contMDiff_scale.continuous hρ
  obtain ⟨hr, -, hmc⟩ := first_cloud_scale P.toLocalChartFamily P.zero hsg.le hLsg
  have hsub : cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7 ⊆
      range (cgpGlobalMap P.toLocalChartFamily P.zero) := image_subset_range _ _
  refine ⟨image_mono (circleCloudSet_mono _ _ (by norm_num)),
    (isCompact_range hc).totallyBounded.subset hsub, ⟨sg * m, sg * M, mul_pos hsg hm, ?_, ?_⟩,
    fun x hx y hy hd => hmc x (hsub hx) y (hsub hy) hd⟩
  · rintro _ ⟨p, -, rfl⟩
    rw [hr]
    exact mul_le_mul_of_nonneg_left (hmM p).1 hsg.le
  · rintro _ ⟨p, -, rfl⟩
    rw [hr]
    exact mul_le_mul_of_nonneg_left (hmM p).2 hsg.le

end Inputs

theorem exists_circle_cloud_cutoff_jet_bound (bb : ℝ) (hbb : 1 ≤ bb) :
    ∃ C : ℕ → ℝ≥0,
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ)
        (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
          T V),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → e ≤ 1 / 8 →
        ∀ sg δc : ℝ, 0 < sg → 128 * bb * sg ≤ 1 / 5 →
        ∀ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
          Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
          Module.finrank ℝ (plane x) = 2) →
        0 < δc → δc * ((80 * (5 / 3) + 31) * bb + 2) < 1 →
        (∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
          hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
              circleCloudSet P.toLocalChartFamily P.zero 8 ∩
              ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc))
            ((AffineSubspace.mk' x (plane x) :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
              ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc)) ≤
            ENNReal.ofReal (δc * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) →
        let S₁ := cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7
        let r := scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg
        ∃ (I : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hI : I.Finite),
          I ⊆ S₁ ∧ I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S₁, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S₁, ball x (8 * bb * r x)) ⊆ ⋃ i ∈ I, ball i (20 * bb * r i)) ∧
          let w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
            fun i y => ballCutoff i (40 * bb * r i) (2 * (40 * bb * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * bb * r a) (2 * (40 * bb * r a)) y)
          (∀ m, ∀ x ∈ S₁, ∀ j ≤ m, ∀ z ∈ ball x (8 * bb * r x),
            (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w i) z‖) ≤ (C m : ℝ) / (r x) ^ j) ∧
          ∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30 * bb * r i),
            (∑ a ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w a) z‖) ≤ (C m : ℝ) / (r i) ^ j := by
  obtain ⟨C, hC⟩ := exists_uniform_large_cloud_spectral_projection_jets.{0} 2 bb (5 / 3) hbb
    (by norm_num)
  refine ⟨C, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V P hΛ hΔ
    hμ hτ hΔΛ he sg δc hsg hbsg plane hdim hδ hδc hcloud
  have hin := first_cloud_spectral_inputs P hΛ hΔ hμ hτ hΔΛ he hsg hbsg
  have hR := Classical.choose_spec (Classical.choose_spec hin.2.2.1)
  have h := hC _ _ _ hin.1 hin.2.1 _ plane hdim _ _ δc hR.1 hR.2.1 hR.2.2 hδ hδc hin.2.2.2 hcloud
  obtain ⟨I, hI, h1, h2, h3, h4, h5⟩ := h
  exact ⟨I, hI, h1, h2, h3, h4, h5.1, h5.2.1⟩

end DifferentialGeometry.Geometry.Collapse
