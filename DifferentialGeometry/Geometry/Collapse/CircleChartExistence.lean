module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleAdaptedKernels
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartCutoffProfiles
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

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
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem exists_circleChart_with_tests_at_scale :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ (X : Type u) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (j : X) (r : ℝ) (hr : 0 < r) {σ β : ℝ}, σ ≤ a₂ → β ≤ β₀ →
      (∃ (C : Type) (mC : MetricSpace C) (c : C), letI := mC
        CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
        fourPointComparison 0 (univ : Set C) ∧
        (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
        Nonempty (@KleinerLottApprox X C (mX.rescale r⁻¹ (inv_pos.mpr hr)) mC j c σ)) →
      ∀ (Y : Type) [mY : MetricSpace Y] (a : Y)
        (F : @KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y))
          (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ j
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), a)) β),
      (∀ y ∈ ball j (β⁻¹ * r), SectionalBoundedBelowAt g y (-(β ^ 2 * r⁻¹ ^ 2))) →
      ∃ c : (letI := mX.rescale r⁻¹ (inv_pos.mpr hr); CircleChart 𝓘(ℝ, E3) X), ∃ ζc : X → ℝ,
        (letI := mX.rescale r⁻¹ (inv_pos.mpr hr);
          c.center = j ∧ (∀ x ∈ ball j 200, ‖c.coord x‖ ≤ 8 → ζc x = 1) ∧
          (∀ x, ζc x ≠ 0 → x ∈ ball j 200 ∧ ‖c.coord x‖ < 9) ∧
          tsupport ζc ⊆ (diskPreimageOpens (ball c.center 200) isOpen_ball c.coord
            c.contMDiffOn_coord.continuousOn 100 : Set X) ∧ ζc = c.formulaCutoff) ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ζc ∧ (∀ x, ζc x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ ball j (2 * r), ζc x = 1) ∧ tsupport ζc ⊆ ball j (200 * r) ∧
        (letI := mX.rescale r⁻¹ (inv_pos.mpr hr)
          ∀ x ∈ ball j 200, ‖c.coord x - (F.toFun x).fst‖ < γ) ∧
        (letI := mX.rescale r⁻¹ (inv_pos.mpr hr);
          LipschitzOnWith (Real.toNNReal (1 + γ)) c.coord (ball j 200)) ∧
        (let hMc : CompleteSpace X := complete_of_compact
        letI := mX.rescale r⁻¹ (inv_pos.mpr hr)
        letI := radialScaledBundle g r⁻¹ (inv_pos.mpr hr)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric r⁻¹ (inv_pos.mpr hr)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff r⁻¹ (inv_pos.mpr hr)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
        ∀ x ∈ ball j 200, ∀ z ∈ ball j (201 * 10000), 201 < dist x z →
          ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
          intrinsicGeodesic gR hnR x w (dist x z) = z →
          ‖mvfderiv (I := 𝓘(ℝ, E3)) c.coord x w -
            (dist x z)⁻¹ • ((F.toFun z).fst - (F.toFun x).fst)‖ < γ) := by
  obtain ⟨a₂, ha₂, hK2⟩ := exists_circleChart_with_tests.{0, 0, u, 0, 0}
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hK2⟩ := hK2 γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun X mX _ _ _ g hmetric j r hr σ β hσ hβ hmodel Y mY a F hsec1 => ?_⟩
  obtain ⟨C, mC, c, hCc, -, hCdim, hCcomp, hCseg, ⟨f⟩⟩ := hmodel
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale r⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g r⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric r⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff r⁻¹ (inv_pos.mpr hr)).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X := scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hsecR : ∀ y ∈ ball j β⁻¹, SectionalBoundedBelowAt gR y (-β ^ 2) := by
    intro y hy
    have hy' : r⁻¹ * @dist X mX.toDist y j < β⁻¹ := hy
    have hyr : y ∈ @ball X mX.toPseudoMetricSpace j (β⁻¹ * r) := by
      change @dist X mX.toDist y j < β⁻¹ * r
      rw [inv_mul_lt_iff₀ hr] at hy'
      linarith
    rw [sectionalBoundedBelowAt_scaleMetric_iff]
    simpa only [neg_mul] using hsec1 y hyr
  obtain ⟨ch, hcen, h8, hlipγ, hadapt, htests⟩ := hK2 E3 E3 𝓘(ℝ, E3) X gR hnR Y j a C c
    (Metric.arbitrarily_short_curves_of_metric_segments hCseg) hCdim hCcomp hσ hβ f F hsecR
  obtain ⟨hsm, h01, heq1, hne, hts102, htsdom⟩ := ch.formulaCutoff_spec
  have hcen' : ch.center = j := hcen
  refine ⟨ch, ch.formulaCutoff, ⟨hcen', fun x hx h8x => heq1 x (by rw [hcen']; exact hx) h8x,
    fun x hx => ⟨by have h := (hne x hx).1; rw [hcen'] at h; exact h, (hne x hx).2⟩, htsdom,
    rfl⟩, hsm, h01, ?_, ?_, hadapt, hlipγ, htests⟩
  · intro x hx
    have hx2 : r⁻¹ * @dist X mX.toDist x j < 2 := by
      have hx' : @dist X mX.toDist x j < 2 * r := hx
      rw [inv_mul_lt_iff₀ hr]
      linarith
    have hxc : x ∈ ball ch.center 200 := by
      rw [hcen']
      change r⁻¹ * @dist X mX.toDist x j < 200
      linarith
    exact heq1 x hxc (h8 x hx2)
  · intro x hx
    have h102 := (hts102 hx).1
    rw [hcen'] at h102
    have h102' : r⁻¹ * @dist X mX.toDist x j ≤ 102 := h102
    rw [inv_mul_le_iff₀ hr] at h102'
    change @dist X mX.toDist x j < 200 * r
    linarith

end DifferentialGeometry.Geometry.Collapse
