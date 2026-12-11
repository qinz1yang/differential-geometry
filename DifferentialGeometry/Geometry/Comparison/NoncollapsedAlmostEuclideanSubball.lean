module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Comparison.UnitVolumeNoncollapsing
public import DifferentialGeometry.Geometry.Comparison.AlmostEuclideanSubball
public import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtypeBall
public import DifferentialGeometry.Geometry.Metric.Restriction

public section

section


set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Scaling
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

theorem modelVolume_neg_one_ratio {σ₀ ε : ℝ} (hσ₀ : 0 < σ₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ s t : ℝ, σ₀ ≤ s → s ≤ 1 / 2 → 0 ≤ t → t ≤ δ →
      modelVolume (-((1 : ℝ) ^ 2)) 3 (s + t) ≤ (1 + ε) * modelVolume (-((1 : ℝ) ^ 2)) 3 s := by
  exact DifferentialGeometry.Analysis.exists_mul_le_of_continuousOn_pos
    (f := fun x : ℝ => modelVolume (-((1 : ℝ) ^ 2)) 3 x)
    (modelVolume_continuous (-((1 : ℝ) ^ 2)) 3).continuousOn
    (fun s hs => modelVolume_neg_one_pos (lt_of_lt_of_le hσ₀ hs.1)) ε hε

theorem almost_euclidean_subball_of_core
    (hcore : ∀ w : ℝ, 0 < w → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
        ∃ (y : X) (σ : ℝ), σ₀ * r ≤ σ ∧
          riemannianEDistOf g p y + ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal r ∧
          ENNReal.ofReal ((1 - ε₁) * modelVolume (-(r ^ 2)⁻¹) 3 σ) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g y σ) :
    ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
        ∃ y : X, riemannianBallOf g y (θ * r) ⊆ riemannianBallOf g p r ∧
          ∀ z ∈ riemannianBallOf g y (θ * r), ∀ b : ℝ, 0 < b → b ≤ θ * r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z b := by
  intro w hw ε hε
  obtain ⟨σ₀, hσ₀, hc⟩ := hcore w hw (ε / 2) (by positivity)
  obtain ⟨θ, hθ, hgen⟩ :=
    DifferentialGeometry.Geometry.almost_euclidean_subball_of_almost_model_ball hσ₀ ε hε
  refine ⟨θ, hθ, ?_⟩
  intro X _ _ _ _ _ g p r hr hsec hvol
  obtain ⟨y, σ, hsigma, hsub, hyvol⟩ := hc X g p r hr hsec hvol
  refine ⟨y, ?_⟩
  exact hgen (X := X) (g := g) (p := p) (y := y) (r := r) (σ := σ) (ε₁ := ε / 2)
    hr hsec hsigma hsub le_rfl hyvol

end DifferentialGeometry.Geometry.Comparison
end
end



set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Scaling
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Volume.Model
  (modelVolume euclideanUnitBallVolume euclideanUnitBallVolume_pos)
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry.Geometry.Comparison


universe u

theorem hcore :
    ∀ w : ℝ, 0 < w → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
        ∃ (y : X) (σ : ℝ), σ₀ * r ≤ σ ∧
          riemannianEDistOf g p y + ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal r ∧
          ENNReal.ofReal ((1 - ε₁) * modelVolume (-(r ^ 2)⁻¹) 3 σ) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g y σ := by
  intro w hw ε₁ hε₁
  let ε := min ε₁ (1 / 2)
  have hε : 0 < ε := by positivity
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεle : ε ≤ ε₁ := min_le_left _ _
  obtain ⟨σ₀, hσ₀, hunit⟩ := unit_core.{u} w hw ε hε hε1
  refine ⟨σ₀, hσ₀, ?_⟩
  intro X _ _ _ _ _ g p r hr hsec hvol
  let U := connectedComponentOpen (I := ThreeModel) p
  have : CompactSpace U := connectedComponentOpen_compactSpace (I := ThreeModel) p
  have : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := ThreeModel) p
  let pU : U := connectedComponentPoint (I := ThreeModel) p
  have hpU : pU.val = p := rfl
  let gU := g.restrictOpen U
  have hU : IsClosed (U : Set X) := isClosed_connectedComponent
  have hvolU (x : U) (s : ℝ) : DifferentialGeometry.Geometry.Measure.ballVolume gU x s = DifferentialGeometry.Geometry.Measure.ballVolume g x.val s :=
    Analysis.Integration.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g U hU x s
  let m := inducedMetricSpace gU
  let : MetricSpace U := m
  have hm : ∀ a b : U, riemannianEDistOf gU a b = ENNReal.ofReal (dist a b) :=
    inducedMetricSpace_hmetric gU
  let g' := scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) gU
  let : MetricSpace U := m.rescale r⁻¹ (inv_pos.mpr hr)
  have hm' : ∀ a b : U, riemannianEDistOf g' a b = ENNReal.ofReal (dist a b) :=
    DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := m) gU hm hr
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hsqrt : Real.sqrt (r⁻¹ ^ 2) * r = 1 := by
    rw [Real.sqrt_sq (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  have hb : riemannianBallOf g' pU 1 = riemannianBallOf gU pU r := by
    rw [← hsqrt, riemannianBallOf_scaleMetric]
  have hsec' : ∀ q ∈ riemannianBallOf g' pU 1, SectionalBoundedBelowAt g' q (-1) := by
    intro q hq
    rw [hb] at hq
    have hqX : q.val ∈ riemannianBallOf g p r := by
      change riemannianEDistOf g p q.val < ENNReal.ofReal r
      change riemannianEDistOf gU pU q < ENNReal.ofReal r at hq
      rwa [riemannianEDistOf_restrictOpen_of_isClosed g U hU] at hq
    rw [SectionalBoundedBelowAt.scaleMetric_iff]
    have h : SectionalBoundedBelowAt gU q (-(r ^ 2)⁻¹) := by
      intro v w
      have hRm : metricRm04StandardAt (g.restrictOpen U) q v w w v =
          metricRm04StandardAt g q.val v w w v := by
        simpa only [mfderiv_subtype_val_apply] using
          metricRm04StandardAt_restrictOpen g U q v w w v
      simpa only [gU, SmoothRiemannianMetric.restrictOpen_inner, hRm] using hsec q.val hqX v w
    simpa only [neg_mul, one_mul, inv_pow] using h
  have hvol' : ENNReal.ofReal w ≤ DifferentialGeometry.Geometry.Measure.ballVolume g' pU 1 := by
    have h := (le_ballVolume_scaleMetric_iff hdim (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2)
      (g := gU) (p := pU) (w := w) (t := r)).mpr (by simpa only [hvolU, hpU] using hvol)
    simpa only [hsqrt, one_pow, mul_one] using h
  obtain ⟨y, s, hs, hdist, hyv⟩ := hunit U g' hm' pU hsec' hvol'
  have hspos : 0 < s := hσ₀.trans_le hs
  have hσpos : 0 < r * s := mul_pos hr hspos
  refine ⟨y.val, r * s, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hs hr.le]
  · have hd : r⁻¹ * @dist U m.toDist pU y + 2 * s ≤ 1 := hdist
    have hback : @dist U m.toDist pU y + 2 * (r * s) ≤ r := by
      have hh := mul_le_mul_of_nonneg_left hd hr.le
      have he : r * (r⁻¹ * @dist U m.toDist pU y + 2 * s) =
          @dist U m.toDist pU y + 2 * (r * s) := by field_simp
      rw [he, mul_one] at hh
      exact hh
    have hedist : riemannianEDistOf g p y.val = ENNReal.ofReal (@dist U m.toDist pU y) := by
      exact (riemannianEDistOf_restrictOpen_of_isClosed g U hU pU y).symm.trans (hm pU y)
    have hdnonneg : 0 ≤ @dist U m.toDist pU y := @dist_nonneg U m.toPseudoMetricSpace pU y
    rw [hedist, ← ENNReal.ofReal_add hdnonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal hback
  · have hsqrt' : Real.sqrt (r⁻¹ ^ 2) * (r * s) = s := by
      rw [← mul_assoc, hsqrt, one_mul]
    have hscale := ballVolume_scaleMetric_finrank (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) gU y (r * s)
    rw [hdim, hsqrt', Real.sqrt_sq (inv_pos.mpr hr).le] at hscale
    have hback : ENNReal.ofReal ((1 - ε) * modelVolume (-(r ^ 2)⁻¹) 3 (r * s)) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume gU y (r * s) := by
      apply (ENNReal.mul_le_mul_iff_right
        (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
      rw [← hscale]
      convert hyv using 1
      rw [← ENNReal.ofReal_pow (inv_pos.mpr hr).le,
        ← ENNReal.ofReal_mul (by positivity), modelVolume_neg_inv_sq_scale hr s]
      congr 1
      field_simp
    rw [hvolU] at hback
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) hback
    have hV : 0 ≤ modelVolume (-(r ^ 2)⁻¹) 3 (r * s) := by
      rw [modelVolume_neg_inv_sq_scale hr s]
      exact mul_nonneg (by positivity) (modelVolume_neg_one_pos hspos).le
    exact mul_le_mul_of_nonneg_right (by linarith) hV

theorem almost_euclidean_subball :
    ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
        ∃ y : X, riemannianBallOf g y (θ * r) ⊆ riemannianBallOf g p r ∧
          ∀ z ∈ riemannianBallOf g y (θ * r), ∀ b : ℝ, 0 < b → b ≤ θ * r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z b :=
  almost_euclidean_subball_of_core hcore

end DifferentialGeometry.Geometry.Comparison
