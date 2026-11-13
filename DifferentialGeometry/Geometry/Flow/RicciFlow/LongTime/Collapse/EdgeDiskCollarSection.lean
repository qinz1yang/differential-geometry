module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowCoreSectionThreshold
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_edgeDiskCollar_section_threshold {Δ σ ε μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30)
    (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p b⁻¹, SectionalBoundedBelowAt g y (-b ^ 2)) →
        ∀ (γ β : ℝ) (E : Set M) (ρ F : M → ℝ) (c : EdgeChart g hEnorm Δ σ μ b γ β E ρ F)
          (OF : Set M), c.center = p → c.Qn p = 0 →
        (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
          |dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ) →
        (∀ x ∈ ball p (200 * Δ), 0 ≤ (c.Qn x).snd) →
        (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
          ∃ x ∈ ball p (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) →
        IsClosed E →
        (∀ a ∈ E ∩ ball p (190 * Δ), (c.Qn a).snd ≤ τ * Δ) →
        (∀ t : ℝ, |t| ≤ 100 * Δ →
          ∃ a ∈ E ∩ ball p (190 * Δ), dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) →
        (∀ x, |F x - infDist x E| < μ * Δ) →
        IsOpen OF →
        closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ} ⊆ OF →
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F OF →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g E y,
            Real.sqrt (g.inner y (gradFun g F y + u) (gradFun g F y + u)) < ε) →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          Real.sqrt (g.inner y (gradFun g (fun z => F z / ρ z) y - gradFun g F y)
            (gradFun g (fun z => F z / ρ z) y - gradFun g F y)) ≤ 100 * Δ * Λ) →
        (∀ x ∈ ball p (20 * Δ), infDist x E < 41 / 4 * Δ →
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeRowHeight Δ F ρ) x) →
        LipschitzWith Λ ρ → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ (ball p (100 * Δ)) →
        ∃ P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β E ρ F, P.toEdgeChart = c ∧
          ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → M, Continuous sec ∧
            ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), c.coord (sec a) = a ∧
              F (sec a) / ρ (sec a) < Δ / 100 ∧ dist (sec a) c.center < 10 * Δ := by
  obtain ⟨b₁, hb₁, hpk⟩ := exists_edgeDiskCollar_threshold hΔ hσ hσ1 hε hε1 hμ hμ1 hτ hτ1 hΛ K hK
    hr hv A
  obtain ⟨b₂, hb₂, hsc⟩ := edgeSourceSlab_core_section_threshold hΔ hσ hσ1 hε hε1 hμ hμ1 hτ hτ1
    hΛ K hK hr hv A
  refine ⟨min b₁ b₂, lt_min hb₁ hb₂, fun b hb hbb₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv
    hsec γ β E ρ F c OF hcp hQp hQdist hheight hQcover hEc hborder hbordercover hF hOF hCO hFs
    hFgrad hquot hHs hρL hρs => ?_⟩
  obtain ⟨P, hP⟩ := hpk b hb (hbb₀.trans_le (min_le_left _ _)) M g hEnorm o p hvol hcurv hsec γ β
    E ρ F c OF hcp hQp hQdist hheight hQcover hEc hborder hbordercover hF hOF hCO hFs hFgrad hquot
    hHs hρL hρs
  refine ⟨P, hP, ?_⟩
  subst hcp
  let _ := c.instY
  exact hsc b hb (hbb₀.trans_le (min_le_right _ _)) M g hEnorm o c.center hvol hcurv hsec c.Y c.q
    c.split c.Qn E F c.coord ρ OF c.domain c.Qn_fst hQp hQdist hheight hQcover hEc c.center_mem
    hborder hbordercover hF hOF hCO hFs hFgrad hquot hHs hρL c.rho_center hρs c.isOpen_domain
    c.closedBall_subset_domain c.contMDiffOn_coord c.lipschitz c.value c.test

end DifferentialGeometry.Geometry.Collapse
