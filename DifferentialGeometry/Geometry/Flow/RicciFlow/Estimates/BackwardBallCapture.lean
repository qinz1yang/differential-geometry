module

public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

theorem exists_uniform_backward_ball_capture (K : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
        {a t : ℝ} (hat : a < t)
        (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := M))
        (_hSol : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a t hat.le)) (p : M) (r : ℝ), 0 < r →
        τ * r ^ 2 ≤ t - a →
        (∀ s ∈ Icc (t - τ * r ^ 2) t,
          ∀ x ∈ riemannianClosedBallOf (S.metric t) p (3 * r),
            normSq0S (S.metric s) x 4 (metricRm04At (S.metric s) x) ≤ K / r ^ 4) →
        ∀ s ∈ Icc (t - τ * r ^ 2) t,
          riemannianClosedBallOf (S.metric s) p (2 * r) ⊆
            riemannianBallOf (S.metric t) p (3 * r) ∧
          IsCompact (riemannianClosedBallOf (S.metric s) p (2 * r)) := by
  have hcont : ContinuousAt (fun d : ℝ => Real.exp (9 * Real.sqrt K * d) * 2) 0 := by
    fun_prop
  have hnear : {d : ℝ | Real.exp (9 * Real.sqrt K * d) * 2 < 5 / 2} ∈ 𝓝 0 :=
    hcont.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hnear
  let τ : ℝ := ε / 2
  have hτ : 0 < τ := half_pos hε
  have hτfit : Real.exp (9 * Real.sqrt K * τ) * 2 < 5 / 2 := by
    apply hεball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]
    dsimp only [τ]
    linarith
  refine ⟨τ, hτ, ?_⟩
  intro M _ _ _ _ _ a t hat S _hSol p r hr hage hRm s hs
  have huse : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a t hat.le) := _hSol
  have hδ : 0 < τ * r ^ 2 := mul_pos hτ (sq_pos_of_pos hr)
  have hab : a < t := hat
  have hsa : s ∈ Icc a t := ⟨by linarith [hs.1, hage], hs.2⟩
  let V : Opens M :=
    ⟨riemannianBallOf (S.metric t) p (3 * r),
      isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ p) continuous_const⟩
  let pV : V := ⟨p, by
    change riemannianEDistOf (S.metric t) p p < ENNReal.ofReal (3 * r)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)⟩
  let R : ℝ := 5 * r / 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR3 : R < 3 * r := by dsimp only [R]; linarith
  have hsource : riemannianClosedBallOf (S.metric t) p R ⊆ V := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hR3)
  have hclosed (u ρ : ℝ) : IsClosed (riemannianClosedBallOf (S.metric u) p ρ) :=
    isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric u) p)
      continuous_const
  have hcpt : IsCompact (riemannianClosedBallOf (S.metric t) p R) :=
    (hclosed t R).isCompact
  have hsqrt : Real.sqrt (K / r ^ 4) = Real.sqrt K / r ^ 2 := by
    rw [Real.sqrt_div' K (pow_nonneg hr.le 4),
      show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  have htime : |t - s| ≤ τ * r ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith [hs.1]
  let L : ℝ := Real.exp (9 * Real.sqrt (K / r ^ 4) * |t - s|)
  have hL : 0 < L := Real.exp_pos _
  have hLle : L ≤ Real.exp (9 * Real.sqrt K * τ) := by
    apply Real.exp_le_exp.mpr
    calc
      9 * Real.sqrt (K / r ^ 4) * |t - s| ≤
          9 * Real.sqrt (K / r ^ 4) * (τ * r ^ 2) :=
        mul_le_mul_of_nonneg_left htime (by positivity)
      _ = 9 * Real.sqrt K * τ := by rw [hsqrt]; field_simp [(sq_pos_of_pos hr).ne']
  have hfit : L * (2 * r) < R := by
    have hLfit : L * 2 < 5 / 2 :=
      (mul_le_mul_of_nonneg_right hLle (by norm_num)).trans_lt hτfit
    have hh := mul_lt_mul_of_pos_right hLfit hr
    dsimp only [R]
    nlinarith
  have hsmall : 2 * r < R / L := (lt_div_iff₀ hL).mpr (by simpa only [mul_comm] using hfit)
  have hlower (x : V) (hx : x.val ∈ riemannianClosedBallOf (S.metric t) p R)
      (w : TangentSpace ThreeModel x) :
      (S.metric t).inner x.val w w ≤ L ^ 2 *
        (S.metric s).inner x.val
          (mfderiv ThreeModel ThreeModel (Subtype.val : V → M) x w)
          (mfderiv ThreeModel ThreeModel (Subtype.val : V → M) x w) := by
    rw [mfderiv_subtype_val_apply]
    have hx3 : x.val ∈ riemannianClosedBallOf (S.metric t) p (3 * r) := by
      have hxV : riemannianEDistOf (S.metric t) p x.val < ENNReal.ofReal (3 * r) :=
        hsource hx
      exact hxV.le
    let a' : ℝ := t - τ * r ^ 2
    have hcarrier' : Icc a' t ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a t hat.le).carrier :=
      fun u hu => ⟨by dsimp only [a'] at hu; linarith [hu.1, hage], hu.2⟩
    have hregular' : Ioo a' t ⊆ (Analysis.TimeInterval.RealTimeInterval.closed a t hat.le).regular :=
      fun u hu => ⟨by dsimp only [a'] at hu; linarith [hu.1, hage], hu.2⟩
    have hRm' (u : ℝ) (hu : u ∈ Icc a' t) :
        normSq0S (S.metric u) x.val 4 (S.rm04 u x.val) ≤ K / r ^ 4 := by
      change normSq0S (S.metric u) x.val 4
        (metricRm04At (S.metric u) x.val) ≤ _
      exact hRm u hu x.val hx3
    have hh := (metric_inner_exp_bounds_of_curvature_bound S huse
      hcarrier' hregular' x.val hRm' ⟨by dsimp only [a']; linarith [hδ.le], le_rfl⟩ hs w).2
    have hexp : Real.exp (2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 *
        Real.sqrt (K / r ^ 4) * |t - s|) = L ^ 2 := by
      dsimp only [L]
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
      ring
    simpa only [hexp] using hh
  have hcapture := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens
    (S.metric s) (S.metric t) V (Subtype.val : V → M)
    (isLocalDiffeomorph_subtype_val V) Subtype.val_injective pV
    hR hL hcpt hsource hlower
  have hstay : riemannianClosedBallOf (S.metric s) p (2 * r) ⊆
      riemannianClosedBallOf (S.metric t) p R := by
    intro x hx
    have hx' : x ∈ riemannianBallOf (S.metric s) p (R / L) :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos hR hL)).mpr hsmall)
    obtain ⟨y, hy, hyx⟩ := hcapture hx'
    exact hyx ▸ hy
  refine ⟨hstay.trans hsource, ?_⟩
  exact hcpt.of_isClosed_subset (hclosed s (2 * r)) hstay

end DifferentialGeometry.RicciFlow
