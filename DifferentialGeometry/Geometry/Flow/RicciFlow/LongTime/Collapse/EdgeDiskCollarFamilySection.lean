module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCoarseKernels
public import DifferentialGeometry.Geometry.Collapse.EdgeFullCollarFamilyExistence
public import DifferentialGeometry.Geometry.Collapse.EdgeCollarGeometry
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowCoreSectionThreshold
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

section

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
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness

universe w

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_edgeDiskCollar_section_of_strong_edge_family {β γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ / 1000)
    (hγ : 0 < γ) (hγ1 : γ < 1 / 100) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (σ ε μ τ κ s b' s' : ℝ), 0 < σ → σ ≤ σ₀ → σ ≤ 1 / 10 ^ 10 → 0 < ε → ε < 1 / 100 →
        ε ≤ 1 / 10 ^ 8 → 0 < μ → μ ≤ 1 / 1000000 → μ ≤ 1 / 10 ^ 8 → 0 < τ → τ ≤ τ₀ →
        τ ≤ 1 / 10 ^ 30 → 140 * Real.sqrt τ < ε ^ 2 / 20 →
        0 ≤ κ → κ ≤ κ₀ →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 →
        s < b' / 100000 → s < s' / 100000 →
      ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ (Λ : ℝ≥0), 100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γ / 1000 →
        (Λ : ℝ) < 1 / (1000000 * Δ) → (Λ : ℝ) < s' / (100000000 * Δ ^ 2) →
        100 * Δ * Λ ≤ 1 / 10 ^ 8 →
      ∀ (K : ℕ), 5 ≤ K → ∀ (r v : ℝ), 0 < r → 0 < v → ∀ (Acurv : ℝ → ℝ),
      ∃ bd₀ : ℝ, 0 < bd₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ → b < b₁ → b < bd₀ → b < 1 / 100 →
        100 * Δ < b⁻¹ → b < s / 100000 →
      ∀ (M : Type) [m : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [hM : CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) g),
        ManifoldOrientation (𝓡 3) M 3 →
      ∀ (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x) (J : Finset M),
      J.Nonempty →
      (∀ p ∈ J, @isEdgePoint.{0, 0} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) p Δ b s) →
      (∀ p ∈ J, ∀ z ∈ ball p (10000 * (Δ * ρ p)),
        SectionalBoundedBelowAt g z (-(κ / ρ p) ^ 2)) →
      (∀ p ∈ J, ∀ z ∈ ball p (b⁻¹ * ρ p), SectionalBoundedBelowAt g z (-(b / ρ p) ^ 2)) →
      LipschitzWith Λ ρ → ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ →
      (∀ p ∈ J,
        have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
        letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        letI := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        letI : IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) M :=
          radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) M :=
          scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M gR (ball p r) ∧
          ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k gR y ≤ Acurv R) →
      let A : Set M := closure
        {x | @isEdgePoint.{0, 0} M (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
      ∃ F : M → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        ∀ p ∈ J, (∀ x, |F x - infDist x A| < μ * (Δ * ρ p)) ∧
          (have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
          letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) M :=
            radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : CompleteSpace M :=
            (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hM
          let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) M :=
            scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g
          have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := M) gR := isMetricNorm_of_riemannianBundle gR
          ∃ c : EdgeChart gR hnR Δ σ μ b γ β A (fun x => ρ x / ρ p) (fun x => F x / ρ p),
            c.center = p ∧
            (c.Qn p = 0 ∧
            (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
              (|dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ)) ∧
            (∀ x ∈ ball p (200 * Δ), 0 ≤ (c.Qn x).snd) ∧
            (∀ z : WithLp 2 (ℝ × ℝ), (|z.fst| ≤ 100 * Δ) → z.snd ∈ Icc 0 (100 * Δ) →
              ∃ x ∈ ball p (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) ∧
            (∀ a ∈ A ∩ ball p (190 * Δ), (c.Qn a).snd ≤ τ * Δ) ∧
            (∀ t : ℝ, (|t| ≤ 100 * Δ) → ∃ a ∈ A ∩ ball p (190 * Δ),
              dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)) ∧
            ∃ P : EdgeDiskCollarModel gR hnR Δ σ μ b γ β A (fun x => ρ x / ρ p) (fun x => F x / ρ p),
              P.toEdgeChart = c ∧
              ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → M, Continuous sec ∧
                ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), c.coord (sec a) = a ∧
                  F (sec a) / ρ p / (ρ (sec a) / ρ p) < Δ / 100 ∧ dist (sec a) p < 10 * Δ) := by
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hQF⟩ := exists_edgeCharts_at_edge_points_with_low_collar_smoothing
    hβ hβγ hγ hγ1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨τ₀, hτ₀, κ₀, hκ₀, b₀, hb₀, hQFΔ⟩ := hQF Δ hΔ hΔ1
  refine ⟨τ₀, hτ₀, κ₀, hκ₀, b₀, hb₀, ?_⟩
  intro σ ε μ τ κ s b' s' hσ hσσ₀ hσ10 hε hε1 hε8 hμ hμ1 hμ8 hτ hττ₀ hτ30 hθ hκ hκκ₀ hb'domain
    hs'domain hb'error hs'error hsb' hss'
  obtain ⟨b₁, hb₁, hQFb⟩ := hQFΔ σ ε μ τ κ s b' s' hσ hσσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ hκ hκκ₀
    hb'domain hs'domain hb'error hs'error hsb' hss'
  refine ⟨b₁, hb₁, fun Λ hlam hbudget hscale hend hΛ8 K hK r v hr hv Acurv => ?_⟩
  obtain ⟨bd₀, hbd₀, hpk⟩ := exists_edgeDiskCollar_section_threshold hΔ1 hσ hσ10 hε.le hε8 hμ hμ8
    hτ hτ30
    hΛ8 K hK hr hv Acurv
  refine ⟨bd₀, hbd₀, ?_⟩
  intro b hb hbb₀ hbb₁ hbbd hb100 hsource hbs M m _ _ _ hT2 hM hconn _ _ _ g hEnorm o ρ hρpos J hJ
    hJE hsec hsecb hρ hρs hanal A
  obtain ⟨F, hF0, hFL, hcent⟩ := hQFb Λ hlam hbudget hscale hend b hb hbb₀ hbb₁ hb100 hsource hbs
    E3 E3 𝓘(ℝ, E3) M g hEnorm ρ hρpos J hJ hJE hsec hsecb hρ hρs
  refine ⟨F, hF0, hFL, fun p hp => ⟨(hcent p hp).1, ?_⟩⟩
  have hr : 0 < ρ p := hρpos p
  have hsecbR := radialScaled_sectional_bound g (r := b⁻¹) hr (hsecb p hp)
  have hρR := lipschitzWith_normalized_scale hρ hr
  have hsig : SigmaCompactSpace M := inferInstance
  obtain ⟨hvol, hcurv⟩ := hanal p hp
  have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
  let _ := m.rescale (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ : IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) M :=
    radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ : CompleteSpace M := (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr hr)).mpr hM
  have _ : SigmaCompactSpace M := hsig
  have _ : T2Space (TangentBundle 𝓘(ℝ, E3) M) := hT2
  have _ : ConnectedSpace M := hconn
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) M :=
    scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := M) gR := isMetricNorm_of_riemannianBundle gR
  obtain ⟨c, hcp, hQ, hL1, hL2, hL3, hL4, hL5⟩ := (hcent p hp).2
  obtain ⟨OF, hOF, hCO, hFs⟩ := hL2
  obtain ⟨hQp, hQdist, hheight, hQcover, hborder, hbordercover⟩ := hQ
  refine ⟨c, hcp, ⟨hQp, hQdist, hheight, hQcover, hborder, hbordercover⟩, ?_⟩
  obtain ⟨P, hP, sec, hsc, hsec'⟩ := hpk b hb hbbd M gR hnR o p hvol hcurv hsecbR γ β A
    (fun x => ρ x / ρ p)
    (fun x => F x / ρ p) c OF hcp hQp hQdist hheight hQcover
    isClosed_closure hborder hbordercover hL1 hOF hCO hFs hL3 hL4 hL5 hρR
    ((hρs.div_const (ρ p)).contMDiffOn)
  refine ⟨P, hP, sec, hsc, fun a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsec' a
  rw [hcp] at h3
  exact ⟨h1, h2, h3⟩

end DifferentialGeometry.Geometry.Collapse
