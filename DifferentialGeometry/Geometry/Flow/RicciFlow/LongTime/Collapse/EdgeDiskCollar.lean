module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowThresholdHpreserving
public import DifferentialGeometry.Geometry.Collapse.EdgeSourceCutoff
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeChart
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar

open DifferentialGeometry.Geometry.Collapse

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_edgeDiskCollar_threshold {Δ σ ε μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ)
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
        (∀ y ∈ ball p b⁻¹, Comparison.SectionalBoundedBelowAt g y (-b ^ 2)) →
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
        ∃ P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β E ρ F, P.toEdgeChart = c := by
  obtain ⟨b₀, hb₀, hmain⟩ := edgeSourceSlab_disk_bundle_threshold_Hpreserving hΔ hσ hσ1 hε hε1 hμ
    hμ1 hτ hτ1 hΛ K hK hr hv A
  refine ⟨b₀, hb₀, fun b hb hbb₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv hsec γ β E ρ F c OF
    hcp hQp hQdist hheight hQcover hEc hborder hbordercover hF hOF hCO hFs hFgrad hquot hHs hρL
    hρs => ?_⟩
  have hΔ0 : 0 < Δ := by linarith
  subst hcp
  let _ := c.instY
  obtain ⟨O, hOsub, hslab, hrow⟩ := hmain b hb hbb₀ M g hEnorm o c.center hvol hcurv hsec c.Y c.q
    c.split c.Qn E F c.coord ρ OF c.domain c.Qn_fst hQp hQdist hheight hQcover hEc c.center_mem
    hborder hbordercover hF hOF hCO hFs hFgrad hquot hHs hρL c.rho_center hρs c.isOpen_domain
    c.closedBall_subset_domain c.contMDiffOn_coord c.lipschitz c.value c.test
  have hr0 := hrow (-(2 * Δ)) (2 * Δ) (by linarith) ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨hΨ, hB, hreg, hregb, hrest⟩ := hr0
  let _ := chartedSpaceTransHomeomorph (M := O) Manifold.euclideanThreeProdHomeomorph
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ O := Manifold.edgeSource_isManifold
  let _ := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hΨ hB hreg hregb
  obtain ⟨hdisk, -, -, -, hbd⟩ := hrest
  have hρb : ∀ x ∈ ball c.center (100 * Δ), 0 < ρ x ∧ ρ x ≤ 1 + 1 / 10 ^ 6 := by
    intro x hx
    have h1 := hρL.dist_le_mul x c.center
    rw [Real.dist_eq, c.rho_center] at h1
    have h2 : (Λ : ℝ) * dist x c.center ≤ Λ * (100 * Δ) :=
      mul_le_mul_of_nonneg_left (mem_ball.mp hx).le Λ.coe_nonneg
    have h3 := abs_le.mp h1
    constructor <;> linarith [h3.1, h3.2]
  have hnine : ∀ x ∈ ball c.center (100 * Δ), |c.coord x| ≤ 9 * Δ → F x / ρ x ≤ 9 * Δ →
      dist x c.center < 129 / 10 * Δ := fun x hx hfx hηx =>
    coarseBorder_source_slab_nine_subset_ball hΔ0 (by linarith) (by linarith)
      (by norm_num : (1 / 10 ^ 6 : ℝ) ≤ 1 / 100) hQp hQdist hheight c.center_mem hborder
      (fun y hy => by rw [c.Qn_fst]; exact (c.value y hy).le) (fun y _ => (hF y).le) hρb hx hfx
      hηx
  have hsupp : support ((Subtype.val : ball c.center (100 * Δ) → M).extend
      (fun x => edgeCoordinateProfile (c.coord x.val / Δ) *
        edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) ⊆ ball c.center (129 / 10 * Δ) := by
    intro y hy
    by_cases hyr : ∃ x : ball c.center (100 * Δ), (x : M) = y
    · obtain ⟨x, rfl⟩ := hyr
      rw [mem_support, Subtype.val_injective.extend_apply] at hy
      have h1 : edgeCoordinateProfile (c.coord x.val / Δ) ≠ 0 := left_ne_zero_of_mul hy
      have h2 : edgeHeightProfile (F x.val / (Δ * ρ x.val)) ≠ 0 := right_ne_zero_of_mul hy
      have hρx := hρb x.val x.2
      have hf9 : |c.coord x.val| ≤ 9 * Δ := by
        have hle : |c.coord x.val / Δ| ≤ 9 := by
          by_contra hcon
          push Not at hcon
          rcases lt_abs.mp hcon with h | h
          · exact h1 (intervalPlateauProfile_zero_right (by norm_num) h.le)
          · exact h1 (intervalPlateauProfile_zero_left (by norm_num) (by linarith))
        rw [abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0] at hle
        exact hle
      have hF9 : F x.val / ρ x.val ≤ 9 * Δ := by
        have hle : F x.val / (Δ * ρ x.val) ≤ 9 := by
          by_contra hcon
          push Not at hcon
          exact h2 (descendingIntervalProfile_zero (by norm_num) hcon.le)
        rw [mul_comm Δ, ← div_div, div_le_iff₀ hΔ0] at hle
        exact hle
      exact mem_ball.mpr (hnine x.val x.2 hf9 hF9)
    · rw [mem_support, extend_apply' _ _ _ (by
        rintro ⟨x, hx⟩
        exact hyr ⟨x, hx⟩)] at hy
      exact absurd rfl hy
  refine ⟨{ c with
    slabOpen := O
    slabOpen_subset := hOsub
    slab_subset := hslab
    contMDiff_coord_slab := hΨ
    contMDiff_height_slab := hB
    regular_fibre := hreg
    regular_boundary := hregb
    diskModel := Classical.choice hdisk
    boundary_level := ⟨fun y => (hbd y).1, fun y => (hbd y).2⟩
    trivial := fun a₀ b₀ ha₀ h0 hb₀ => by
      obtain ⟨hΨ', hB', hreg', hregb', hrest'⟩ := hrow a₀ b₀ ha₀ h0 hb₀
      let _ := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hΨ' hB' hreg' hregb'
      obtain ⟨-, -, -, htriv, -⟩ := hrest'
      exact htriv
    tsupport_cutoff_subset := (closure_mono hsupp).trans closure_ball_subset_closedBall }, rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
