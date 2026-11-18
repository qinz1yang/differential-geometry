module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood
public import DifferentialGeometry.Geometry.Metric.SectionalFromCurvatureBound

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle
open Filter Set
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def euclideanThreeUnitBallVolume : ℝ := 4 * Real.pi / 3

theorem euclideanThreeUnitBallVolume_pos : 0 < euclideanThreeUnitBallVolume := by
  unfold euclideanThreeUnitBallVolume
  positivity

def volumeCollapsedAtCurvatureScale (g : SmoothRiemannianMetric I M)
    (w : ℝ) (p : M) : Prop :=
  ∀ r : ℝ, 0 < r → curvatureRadius g p = ENNReal.ofReal r →
    ballVolume g p r ≤ ENNReal.ofReal (w * r ^ 3)

def curvatureDerivativesControlled (g : SmoothRiemannianMetric I M)
    (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ) : Prop :=
  ∀ (p : M) (w r : ℝ), w₀ ≤ w → w < euclideanThreeUnitBallVolume →
    0 < r → ENNReal.ofReal r < curvatureRadius g p →
    ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r →
    ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf g p r,
      curvatureDerivativeNorm g k q ≤ A w * (r ^ (k + 2))⁻¹

omit [SigmaCompactSpace M] in
theorem curvatureRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < curvatureRadius g p := by
  have hcont : Continuous (fun y : M =>
      normSq0S (I := I) g y 4 (metricRm04 (I := I) (M := M) g y)) :=
    Tensor0SBundle.normSq0S_cont (I := I) g (metricRm04 (I := I) (M := M) g)
  have hU : {y : M | normSq0S (I := I) g y 4 (metricRm04 (I := I) (M := M) g y) <
      normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1} ∈ 𝓝 p :=
    hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  obtain ⟨r₀, hr₀, hsub⟩ := exists_riemannianBallOf_subset_of_mem_nhds g p hU
  have hK0 : 0 ≤ Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) :=
    Real.sqrt_nonneg _
  have hden : 0 < Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1 := by
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₀
      (1 / (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1)) :=
    ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]
    exact lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := by
    rw [hr]
    exact min_le_left _ _
  have hrK : r ≤ 1 / (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1) := by
    rw [hr]
    exact min_le_right _ _
  have hr1 : r ≤ 1 := by
    refine hrK.trans ?_
    rw [div_le_one hden]
    linarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hmul : r * (Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) + 1) ≤ 1 := by
    rwa [le_div_iff₀ hden] at hrK
  have hKr2 : Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) * r ^ 2 ≤ 1 := by
    nlinarith
  have hKr : Real.sqrt (normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1) ≤ (r ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hrpos 2)]
    exact hKr2
  have hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
    intro q hq
    have hqU := hsub (riemannianBallOf_mono g p hrr₀ hq)
    have hqC : normSq0S (I := I) g q 4 (metricRm04At (I := I) (M := M) g q) ≤
        normSq0S (I := I) g p 4 (metricRm04 (I := I) (M := M) g p) + 1 := by
      simp only [Set.mem_ofPred_eq, metricRm04_apply] at hqU
      exact hqU.le
    have hsec := Curvature.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
      (I := I) g q hqC
    exact hsec.mono (by linarith)
  calc (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hrpos
    _ ≤ curvatureRadius g p := by
      unfold curvatureRadius
      exact le_iSup_of_le r (le_iSup_of_le hrpos (le_iSup_of_le hP le_rfl))

theorem curvatureDerivativesControlled_mono_threshold
    (g : SmoothRiemannianMetric I M) (K : ℕ) (A : ℝ → ℝ)
    {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (h : curvatureDerivativesControlled g K A w₁) :
    curvatureDerivativesControlled g K A w₂ := by
  intro p w r hw₂ hwc hr hrR hv k hk q hq
  exact h p w r (hw.trans hw₂) hwc hr hrR hv k hk q hq

omit [CompleteSpace E] in
theorem volumeCollapsedAtCurvatureScale_of_curvatureRadius_eq_top (g : SmoothRiemannianMetric I M)
    (w : ℝ) (p : M) (h : curvatureRadius g p = ⊤) :
    volumeCollapsedAtCurvatureScale g w p := by
  intro r _ hr
  exact False.elim (ENNReal.ofReal_ne_top (h.symm.trans hr).symm)

theorem curvatureDerivativesControlled_mono_control {g : SmoothRiemannianMetric I M}
    {K : ℕ} {A A' : ℝ → ℝ} {w₀ : ℝ}
    (hAA' : ∀ w, A w ≤ A' w) (h : curvatureDerivativesControlled g K A w₀) :
    curvatureDerivativesControlled g K A' w₀ := by
  intro p w r hw hwupper hr hR hvol k hk q hq
  exact (h p w r hw hwupper hr hR hvol k hk q hq).trans
    (mul_le_mul_of_nonneg_right (hAA' w) (inv_nonneg.mpr (pow_nonneg hr.le _)))

theorem curvatureDerivativesControlled_anti_order {g : SmoothRiemannianMetric I M}
    {K K' : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (hKK' : K' ≤ K) (h : curvatureDerivativesControlled g K A w₀) :
    curvatureDerivativesControlled g K' A w₀ := by
  intro p w r hw hwupper hr hR hvol k hk q hq
  exact h p w r hw hwupper hr hR hvol k (hk.trans hKK') q hq

theorem volumeCollapsedAtCurvatureScale_iff_toReal {g : SmoothRiemannianMetric I M}
    {w : ℝ} {p : M} (hfinite : curvatureRadius g p ≠ ⊤) :
    volumeCollapsedAtCurvatureScale g w p ↔
      ballVolume g p (curvatureRadius g p).toReal ≤
        ENNReal.ofReal (w * (curvatureRadius g p).toReal ^ 3) := by
  constructor
  · intro h
    exact h _ (ENNReal.toReal_pos (ne_of_gt (curvatureRadius_pos g p)) hfinite)
      (ENNReal.ofReal_toReal hfinite).symm
  · intro h r _ hr
    have hreal : (curvatureRadius g p).toReal = r := by
      rw [hr, ENNReal.toReal_ofReal]
      positivity
    rwa [hreal] at h

omit [CompleteSpace E] in
theorem ballVolume_le_of_volumeCollapsedAtCurvatureScale
    (g : SmoothRiemannianMetric I M) {p : M} {η r R : ℝ}
    (hη : 0 ≤ η) (hr : 0 < r)
    (hscale : ENNReal.ofReal r ≤ curvatureRadius g p)
    (hupper : curvatureRadius g p ≤ ENNReal.ofReal R)
    (hcollapse : volumeCollapsedAtCurvatureScale g η p) :
    ballVolume g p r ≤ ENNReal.ofReal (η * R ^ 3) := by
  have hfinite : curvatureRadius g p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hpos : 0 < curvatureRadius g p :=
    (ENNReal.ofReal_pos.mpr hr).trans_le hscale
  have hR : 0 < R :=
    ENNReal.ofReal_pos.mp (hpos.trans_le hupper)
  let ρ := (curvatureRadius g p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_pos hpos.ne' hfinite
  have heq : ENNReal.ofReal ρ = curvatureRadius g p :=
    ENNReal.ofReal_toReal hfinite
  have hrρ : r ≤ ρ := by
    apply (ENNReal.ofReal_le_ofReal_iff hρ.le).mp
    simpa only [heq] using hscale
  have hρR : ρ ≤ R := by
    apply (ENNReal.ofReal_le_ofReal_iff hR.le).mp
    simpa only [heq] using hupper
  calc
    ballVolume g p r ≤ ballVolume g p ρ :=
      MeasureTheory.measure_mono (riemannianBallOf_mono g p hrρ)
    _ ≤ ENNReal.ofReal (η * ρ ^ 3) := hcollapse ρ hρ heq.symm
    _ ≤ ENNReal.ofReal (η * R ^ 3) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR 3) hη)

omit [CompleteSpace E] in
theorem radius_lt_of_volumeCollapsedAtCurvatureScale
    (g : SmoothRiemannianMetric I M) {p : M} {η w b r R : ℝ}
    (hη : 0 ≤ η) (hw : 0 < w) (hr : 0 < r)
    (hscale : ENNReal.ofReal r ≤ curvatureRadius g p)
    (hupper : curvatureRadius g p ≤ ENNReal.ofReal R)
    (hcollapse : volumeCollapsedAtCurvatureScale g η p)
    (hvol : ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r)
    (hsmall : η * R ^ 3 < w * b ^ 3) : r < b := by
  have hR : 0 < R := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr hr).trans_le (hscale.trans hupper))
  have hnonneg : 0 ≤ η * R ^ 3 :=
    mul_nonneg hη (pow_nonneg hR.le 3)
  have hbound : w * r ^ 3 ≤ η * R ^ 3 :=
    (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
      (hvol.trans
        (ballVolume_le_of_volumeCollapsedAtCurvatureScale g hη hr hscale hupper hcollapse))
  have hb : 0 < b := by
    by_contra! hb
    have hb3 : b ^ 3 ≤ 0 := by
      calc
        b ^ 3 = b ^ 2 * b := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb
    have hwb : w * b ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw.le hb3
    linarith
  by_contra! hbr
  have hpow : b ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hb.le hbr 3
  exact (not_lt_of_ge
    ((mul_le_mul_of_nonneg_left hpow hw.le).trans hbound)) hsmall

end DifferentialGeometry.Geometry.Riemannian
