module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}

theorem SlimChart.abs_coord_lt_of_dist_lt (c : SlimChart g hEnorm Δ σ α) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) {x : M} (hx : dist x p < 2 * Δ) : |c.coord x| < 3 * Δ := by
  have hK : ((Real.toNNReal (1 + σ) : NNReal) : ℝ) = 1 + σ := Real.coe_toNNReal _ (by linarith)
  have hlip := c.lipschitz.dist_le_mul x p
  rw [hK, c.coord_center, Real.dist_eq, sub_zero] at hlip
  have h1 : (1 + σ) * dist x p ≤ (1 + σ) * (2 * Δ) :=
    mul_le_mul_of_nonneg_left hx.le (by linarith)
  have h2 : (1 + σ) * dist x p < 3 * Δ ∨ (1 + σ) * dist x p ≤ (1 + σ) * (2 * Δ) := Or.inr h1
  rcases h2 with h2 | h2
  · linarith
  · have h3 : (1 + σ) * dist x p < (1 + σ) * (2 * Δ) :=
      mul_lt_mul_of_pos_left hx (by linarith)
    nlinarith

theorem SlimChart.cutoff_eq_one_of_dist_lt (c : SlimChart g hEnorm Δ σ α) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) {x : M} (hx : dist x p < 2 * Δ) : c.cutoff x = 1 := by
  have hc := c.abs_coord_lt_of_dist_lt hΔ hσ hσ1 hx
  refine c.cutoff_eq_one x (mem_ball.mpr (by nlinarith)) (by nlinarith)

end Abstract

theorem inv_mul_dist_lt_of_mem_ball {X : Type*} [MetricSpace X] {ρ : X → ℝ} {j x : X}
    {k : ℝ} (hj : 0 < ρ j) (hx : x ∈ ball j (k * ρ j)) : (ρ j)⁻¹ * dist x j < k := by
  rw [inv_mul_lt_iff₀ hj]
  have := mem_ball.mp hx
  linarith

section Family

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

namespace SlimCentre

variable {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

def coord (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) : X → ℝ :=
  let P := c.zeroLevelChart
  letI := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  P.coord

def cutoff (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) : X → ℝ :=
  let P := c.zeroLevelChart
  letI := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  P.cutoff

theorem abs_coord_lt (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hΔ : 0 < Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) {x : X} (hx : x ∈ ball j (2 * (Δ * ρ j))) : |c.coord x| < 3 * Δ := by
  have hd : (ρ j)⁻¹ * dist x j < 2 * Δ :=
    inv_mul_dist_lt_of_mem_ball (hρ j) (by rwa [← mul_assoc] at hx)
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.abs_coord_lt_of_dist_lt hΔ hσs (by linarith) hd

theorem cutoff_eq_one (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hΔ : 0 < Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) {x : X} (hx : x ∈ ball j (2 * (Δ * ρ j))) : c.cutoff x = 1 := by
  have hd : (ρ j)⁻¹ * dist x j < 2 * Δ :=
    inv_mul_dist_lt_of_mem_ball (hρ j) (by rwa [← mul_assoc] at hx)
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.cutoff_eq_one_of_dist_lt hΔ hσs (by linarith) hd

theorem tsupport_cutoff_subset (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) :
    tsupport c.cutoff ⊆ closedBall j (91 / 100 * (10 ^ 6 * Δ) * ρ j) := by
  intro x hx
  have hr := hρ j
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have h := (P.tsupport_cutoff hx).1
  have h' : (ρ j)⁻¹ * @dist X mX.toDist x j ≤ 91 / 100 * (10 ^ 6 * Δ) := h
  rw [inv_mul_le_iff₀ hr] at h'
  change @dist X mX.toDist x j ≤ 91 / 100 * (10 ^ 6 * Δ) * ρ j
  linarith

theorem contMDiffOn_coord (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ c.coord (ball j (10 ^ 6 * Δ * ρ j)) := by
  have hr := hρ j
  have hsub : ball j (10 ^ 6 * Δ * ρ j) ⊆
      {x | (ρ j)⁻¹ * dist x j ≤ 10 ^ 6 * Δ} := fun x hx =>
    (inv_mul_dist_lt_of_mem_ball hr hx).le
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.contMDiffOn_coord.mono (hsub.trans P.closedBall_subset_domain)

theorem contMDiff_cutoff (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ c.cutoff := by
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.contMDiff_cutoff

theorem cutoff_mem_Icc (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (x : X) :
    c.cutoff x ∈ Icc (0 : ℝ) 1 := by
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.cutoff_mem_Icc x

end SlimCentre

open Classical in
def SlimFamily.cutoff {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    (S : SlimFamily X g hmetric ρ hρ β Δ σs K) (j : X) : X → ℝ :=
  if hj : j ∈ S.centres then (S.centre j hj).cutoff else 0

namespace EdgeFamily

variable {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

open Classical in
def cutoff (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (j : X) : X → ℝ :=
  if hj : j ∈ F.centres then
    let C := F.chart j hj
    let Fs := F.smoothing
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    (Subtype.val : ball C.center (100 * Δ) → X).extend
      (fun x => edgeCoordinateProfile (C.coord x.val / Δ) *
        edgeHeightProfile (Fs x.val / ρ j / (Δ * (ρ x.val / ρ j)))) 0
  else 0

theorem cutoff_eq_one (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X}
    (hj : j ∈ F.centres) {x : X} (hx : dist x j < 3 * Δ * ρ j) : F.cutoff j x = 1 := by
  have hd : (ρ j)⁻¹ * dist x j < 3 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have hc := F.chart_center j hj
  unfold cutoff
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  have hmem : x ∈ ball C.center (3 * Δ) := by
    rw [hc']
    exact hd
  exact C.cutoff_eq_one hmem

theorem tsupport_cutoff_subset (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc)
    (j : X) : tsupport (F.cutoff j) ⊆ closedBall j (100 * Δ * ρ j) := by
  by_cases hj : j ∈ F.centres
  · refine (closure_mono ?_).trans closure_ball_subset_closedBall
    intro x hx
    by_contra hxb
    apply hx
    have hd : ¬ (ρ j)⁻¹ * dist x j < 100 * Δ := by
      intro h
      apply hxb
      have h' := (inv_mul_lt_iff₀ (hρ j)).mp h
      rw [mem_ball]
      linarith
    have hc := F.chart_center j hj
    unfold cutoff
    rw [dite_eq_left hj]
    let C := F.chart j hj
    let hMc : CompleteSpace X := complete_of_compact
    let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let kR : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    have hc' : C.center = j := hc
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨a, ha⟩
    apply hd
    have hx' : x ∈ ball C.center (100 * Δ) := ha ▸ a.2
    rw [hc'] at hx'
    exact hx'
  · have h0 : F.cutoff j = 0 := by
      unfold cutoff
      rw [dite_eq_right hj]
    rw [h0, tsupport_zero]
    exact empty_subset _

end EdgeFamily

namespace LocalChartFamily

variable {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc : ℝ}

theorem exists_cutoff_eq_one
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (x : X) :
    x ∈ scaledSplittingStratum.{u, 0} ρ hρ β 0 ∨
      (∃ j ∈ L.circle.centres, L.circle.cutoff j x = 1) ∨
      (∃ j ∈ L.slim.centres, L.slim.cutoff j x = 1) ∨
      ∃ j ∈ L.edge.centres, L.edge.cutoff j x = 1 := by
  rcases L.exhaustion x with h0 | ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨j, hj, L.circle.plateau j hj x hx⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨j, hj, ?_⟩))
    unfold SlimFamily.cutoff
    rw [dite_eq_left hj]
    exact (L.slim.centre j hj).cutoff_eq_one hΔ hσs hσs1 hx
  · refine Or.inr (Or.inr (Or.inr ⟨j, hj, L.edge.cutoff_eq_one hj ?_⟩))
    have hr := hρ j
    nlinarith

theorem support_multiplicity
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (x : X) :
    ((L.circle.centres ∩ {j | x ∈ tsupport (L.circle.cutoff j)}).ncard : ℝ) +
      ((L.slim.centres ∩ {j | x ∈ tsupport (L.slim.cutoff j)}).ncard : ℝ) +
      ((L.edge.centres ∩ {j | x ∈ tsupport (L.edge.cutoff j)}).ncard : ℝ) ≤
    2 * (modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) +
      modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
          (4 * (1 + 2 * 2000000 + 1 / 3)) /
        modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3) := by
  have hc := L.circle.multiplicity x
  have hsl : ((L.slim.centres ∩ {j | x ∈ tsupport (L.slim.cutoff j)}).ncard : ℝ) ≤
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
    refine le_trans ?_ (L.slim.multiplicity x)
    have hsub : L.slim.centres ∩ {j | x ∈ tsupport (L.slim.cutoff j)} ⊆
        L.slim.centres ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))} := by
      rintro j ⟨hj, hx⟩
      rw [mem_ofPred_eq] at hx
      unfold SlimFamily.cutoff at hx
      rw [dite_eq_left hj] at hx
      have hb := (L.slim.centre j hj).tsupport_cutoff_subset hx
      refine ⟨hj, mem_ball.mpr ?_⟩
      have hb' := mem_closedBall.mp hb
      have hr := hρ j
      nlinarith
    exact_mod_cast Set.ncard_le_ncard hsub (L.slim.finite_centres.subset inter_subset_left)
  have hed : ((L.edge.centres ∩ {j | x ∈ tsupport (L.edge.cutoff j)}).ncard : ℝ) ≤
      modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
          (4 * (1 + 2 * 2000000 + 1 / 3)) /
        modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3) := by
    refine le_trans ?_ (L.edge.multiplicity x)
    have hsub : L.edge.centres ∩ {j | x ∈ tsupport (L.edge.cutoff j)} ⊆
        L.edge.centres ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))} := by
      rintro j ⟨hj, hx⟩
      rw [mem_ofPred_eq] at hx
      have hb := L.edge.tsupport_cutoff_subset j hx
      refine ⟨hj, mem_ball.mpr ?_⟩
      have hb' := mem_closedBall.mp hb
      have hr := hρ j
      nlinarith
    exact_mod_cast Set.ncard_le_ncard hsub (L.edge.finite_centres.subset inter_subset_left)
  linarith

end LocalChartFamily

end Family

section Tail

open DifferentialGeometry.Geometry.Comparison.Toponogov DifferentialGeometry.Geometry.Curvature

end Tail

end DifferentialGeometry.Geometry.Collapse
