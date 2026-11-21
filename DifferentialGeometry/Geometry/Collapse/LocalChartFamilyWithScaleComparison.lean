module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithEdgeDisk
public import DifferentialGeometry.Geometry.Collapse.SmallRadial
public import DifferentialGeometry.Geometry.Metric.Approximation.SmallModelFields
public import DifferentialGeometry.Topology.Manifold.SmallTransport

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure LocalChartAtlasWithResidual (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ)
    extends LocalChartAtlasWithEdgeDisk X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    where
  circle_residual : ∀ j (hj : j ∈ circle.centres),
    let c := circle.chart j hj
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ∀ x ∈ ball j 200, ‖c.coord x‖ ≤ 8 → x ∈ ball j 10
  zero_local_comparison : ∀ c (hc : c ∈ zero.centres), ∀ q,
    dist c q ≤ 10 * (zero.zero c hc).radius → T / 20 ≤ (zero.zero c hc).radius / ρ q

section

local notation "I3" => 𝓡 3

section SmallModelTransport

open DifferentialGeometry DifferentialGeometry.Manifold Set Bundle
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff

universe u

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] [compactM : CompactSpace M]
  (S : SmallManifoldModel (I := I3) M)

local instance smallModelMetricSpace : MetricSpace S.Carrier := S.metricSpace

variable (g : SmoothRiemannianMetric I3 M)
  (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
  (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
  (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ)
  (P : LocalChartAtlasWithResidual S.Carrier (S.metric g) (S.metric_aligned g hmetric)
    (ρ ∘ S.diffeo) (fun p => hρ (S.diffeo p)) Λ β Δ σs K
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)

include P in
theorem smallModel_scale_contMDiff_lipschitz :
    ContMDiff I3 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ := by
  refine ⟨?_, ?_⟩
  · have hscale := P.toLocalChartFamily.contMDiff_scale
    have ht := hscale.comp S.diffeo.symm.contMDiff
    simpa only [Function.comp_def, Diffeomorph.apply_symm_apply] using ht
  · have hscale := P.toLocalChartFamily.lipschitz_scale
    have ht := hscale.comp S.isometryEquiv.symm.isometry.lipschitzWith
    change LipschitzWith (Real.toNNReal Λ * 1) ((ρ ∘ S.diffeo) ∘ S.diffeo.symm) at ht
    simpa only [mul_one, Function.comp_def, Diffeomorph.apply_symm_apply] using ht

theorem smallModel_zero_cutoff_contMDiff_gradient_bound :
    letI := P.instMetricN
    letI := P.instChartedN
    letI := P.instMetricC
    ∀ c (hc : c ∈ P.zero.centres),
    let Z := P.zero.zero c hc
    let radial := smallModelBackFunction S Z.radial
    let gR := scaleMetric (Z.radius⁻¹ ^ 2) (pow_pos (inv_pos.mpr Z.radius_pos) 2) g
    ∃ L : ℝ, 0 ≤ L ∧
      ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (radial x)) ∧
      ∀ q, Real.sqrt (gR.inner q
        (gradFun gR (fun x => annularCutoff cutoffProfile (radial x)) q)
        (gradFun gR (fun x => annularCutoff cutoffProfile (radial x)) q)) ≤ L * (1 + εr) := by
  let modelMetrics := P.instMetricN
  let modelCharts := P.instChartedN
  let coneMetrics := P.instMetricC
  intro c hc
  have ht := smallModel_zeroRadial_back (mM := mM) S g P.N P.C P.o δ εr e (P.zero.zero c hc)
  obtain ⟨L, hL⟩ := ht.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨L, hL.1, hL.2.2.1, hL.2.2.2.2.2.2⟩

end SmallModelTransport

section SmallResidualRows

open DifferentialGeometry DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
open Set Filter

universe u

section OriginalFields

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] [compactM : CompactSpace M]
  (S : SmallManifoldModel (I := I3) M)

local instance smallMetricResidual : MetricSpace S.Carrier := S.metricSpace

variable (g : SmoothRiemannianMetric I3 M)
  (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
  (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
  (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ)
  (P : LocalChartAtlasWithResidual S.Carrier (S.metric g) (S.metric_aligned g hmetric)
    (ρ ∘ S.diffeo) (fun p => hρ (S.diffeo p)) Λ β Δ σs K
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)

theorem smallModel_circle_residual_original (j : S.Carrier) (hj : j ∈ P.circle.centres) :
    let c := P.circle.chart j hj
    letI := (smallMetricResidual (mM := mM) S).rescale ((ρ ∘ S.diffeo) j)⁻¹
      (inv_pos.mpr (hρ (S.diffeo j)))
    letI := mM.rescale (ρ (S.diffeo j))⁻¹ (inv_pos.mpr (hρ (S.diffeo j)))
    ∀ x ∈ Metric.ball (S.diffeo j) 200,
      ‖c.coord (S.diffeo.symm x)‖ ≤ 8 → x ∈ Metric.ball (S.diffeo j) 10 := by
  let c := P.circle.chart j hj
  have hnative := P.circle_residual j hj
  let eR := S.isometryEquiv.rescale (ρ (S.diffeo j))⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  let sourceRescaled := mM.rescale (ρ (S.diffeo j))⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  let smallRescaled := (smallMetricResidual (mM := mM) S).rescale ((ρ ∘ S.diffeo) j)⁻¹
    (inv_pos.mpr (hρ (S.diffeo j)))
  change ∀ x ∈ Metric.ball (S.diffeo j) 200,
    ‖c.coord (S.diffeo.symm x)‖ ≤ 8 → x ∈ Metric.ball (S.diffeo j) 10
  intro x hx hcoord
  have hd : dist (S.diffeo.symm x) j = dist x (S.diffeo j) := by
    have h := eR.symm.dist_eq x (S.diffeo j)
    change dist (S.diffeo.symm x) (S.diffeo.symm (S.diffeo j)) =
      dist x (S.diffeo j) at h
    simpa only [Diffeomorph.symm_apply_apply] using h
  have hsmall := hnative (S.diffeo.symm x)
    (by simpa only [Metric.mem_ball, hd] using hx) hcoord
  simpa only [Metric.mem_ball, hd] using hsmall

theorem smallModel_zero_local_comparison_original :
    letI := P.instMetricN
    letI := P.instChartedN
    letI := P.instMetricC
    ∀ (c : S.Carrier) (hc : c ∈ P.zero.centres) (q : M),
      dist (S.diffeo c) q ≤ 10 * (P.zero.zero c hc).radius →
      T / 20 ≤ (P.zero.zero c hc).radius / ρ q := by
  let modelMetrics := P.instMetricN
  let modelCharts := P.instChartedN
  let coneMetrics := P.instMetricC
  intro c hc q hq
  have hd : dist c (S.diffeo.symm q) = dist (S.diffeo c) q := by
    have h := S.isometryEquiv.dist_eq c (S.diffeo.symm q)
    change dist (S.diffeo c) (S.diffeo (S.diffeo.symm q)) =
      dist c (S.diffeo.symm q) at h
    rw [S.diffeo.apply_symm_apply] at h
    exact h.symm
  have ht := P.zero_local_comparison c hc (S.diffeo.symm q) (by rwa [hd])
  simpa only [Function.comp_apply, Diffeomorph.apply_symm_apply] using ht

end OriginalFields

end SmallResidualRows

end

end DifferentialGeometry.Geometry.Collapse
