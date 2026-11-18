module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PullbackMetricCurvatureComparison
public import DifferentialGeometry.Geometry.Curvature.RicciBounds

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem sigmaCompact_ballU (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) :
    SigmaCompactSpace (ballU H R) := by
  have : SecondCountableTopology H.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have : SecondCountableTopology (ballU H R) := inferInstance
  have : LocallyCompactSpace (ballU H R) := (ballU H R).isOpen.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable


section Scale

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X]

theorem nablaK_scaled {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t : ℝ} (ht : 0 < t) (hz : t ∈ D.carrier) (k : ℕ) (τ : ℝ) (y : X) :
    nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) k τ y =
      t ^ (2 + k) * nablaKRm04NormSqIntrinsic S' k (t + τ * t) y := by
  rw [parabolicNablaKRmNormSq, inv_inv]
  congr 2
  unfold parabolicTime
  rw [div_inv_eq_mul]

theorem nablaK_zero_eq {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    (r : ℝ) (y : X) :
    nablaKRm04NormSqIntrinsic S' 0 r y = normSq0S (S'.base.metric r) y 4 (metricRm04 (S'.base.metric r) y) := by
  rw [← curvNormSq_eq]
  unfold curvDerivNormSq
  rw [curvCovDeriv_normSq_eq]
  rfl

theorem rm_scaled_le {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1) (hz : t ∈ D.carrier)
    (hdef : ∀ r ∈ Icc t (2 * t), ∀ (y : X) (V : TangentSpace (𝓡 3) y),
      |2 * r * ricciTensor (S'.base.metric r) y V V + (S'.base.metric r).inner y V V| ≤
        η * (S'.base.metric r).inner y V V)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (y : X) :
    nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) 0 τ y ≤
      189 ^ 2 := by
  rw [nablaK_scaled S' ht hz 0 τ y, nablaK_zero_eq]
  have hr : t + τ * t ∈ Icc t (2 * t) :=
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hr0 : 0 < t + τ * t := by nlinarith [hτ.1]
  have h := sqrt_normSq0S_rm_le_of_defect (S'.base.metric (t + τ * t)) y hr0 hη
    (hdef _ hr y)
  have hsq := (Real.sqrt_le_iff.mp h).2
  have hle : t ≤ t + τ * t := hr.1
  have h1 : t ^ 2 * (189 / (t + τ * t)) ^ 2 ≤ 189 ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc', div_le_iff₀ hr0]
    nlinarith
  calc t ^ (2 + 0) * normSq0S (S'.base.metric (t + τ * t)) y 4 (metricRm04 (S'.base.metric (t + τ * t)) y)
      ≤ t ^ (2 + 0) * (189 / (t + τ * t)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 189 ^ 2 := by simpa using h1

theorem ricTower_normSq_le (g : SmoothRiemannianMetric (𝓡 3) X) (s : ℕ) (y : X) :
    normSq0S g y (2 + s) (ricCovTower g g s y) ≤ 3 ^ (s + 4) * curvDerivNormSq s g y := by
  have h := sqrt_normSq0S_ricCovTower_le_curvDerivNorm g s y
  have e : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [e, show 2 + s + 2 = s + 4 by omega] at h
  unfold curvDerivNorm at h
  rw [← Real.sqrt_mul (by positivity)] at h
  have hc : 0 ≤ curvDerivNormSq s g y := normSq0S_nonneg _ _ _ _
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h

private theorem mul_pow_le_of_time_doubling_S122
    {t r a c B K : ℝ} (n : ℕ) (ht : 0 < t)
    (hr : r ∈ Icc t (2 * t)) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (ha : a ≤ K * c) (hB : t ^ n * c ≤ B) :
    a * r ^ n ≤ K * 2 ^ n * B := by
  have hr0 : 0 ≤ r := ht.le.trans hr.1
  have hrp : r ^ n ≤ 2 ^ n * t ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr0 hr.2 n
  calc a * r ^ n ≤ K * c * r ^ n :=
      mul_le_mul_of_nonneg_right ha (pow_nonneg hr0 n)
    _ ≤ K * c * (2 ^ n * t ^ n) :=
      mul_le_mul_of_nonneg_left hrp (mul_nonneg hK hc)
    _ = K * 2 ^ n * (t ^ n * c) := by ring
    _ ≤ K * 2 ^ n * B :=
      mul_le_mul_of_nonneg_left hB
        (mul_nonneg hK (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))

theorem ricTower_le_of_scaled {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t : ℝ} (ht : 0 < t) (hz : t ∈ D.carrier) (s : ℕ) (B : ℝ) (y : X)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) s τ y ≤ B)
    {r : ℝ} (hr : r ∈ Icc t (2 * t)) :
    normSq0S (S'.base.metric r) y (2 + s)
        (ricCovTower (S'.base.metric r) (S'.base.metric r) s y) * r ^ (2 + s) ≤
      3 ^ (s + 4) * 2 ^ (2 + s) * B := by
  have hτ : (r - t) / t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hr.1) ht.le, (div_le_one ht).2 (by linarith [hr.2])⟩
  have hrt : t + (r - t) / t * t = r := by
    rw [div_mul_cancel₀ _ (ne_of_gt ht)]
    ring
  have h1 := hB _ hτ
  rw [nablaK_scaled S' ht hz s _ y, hrt] at h1
  have hric : normSq0S (S'.base.metric r) y (2 + s)
      (ricCovTower (S'.base.metric r) (S'.base.metric r) s y) ≤
      3 ^ (s + 4) * nablaKRm04NormSqIntrinsic S' s r y := by
    rw [(curvNormSq_eq S' s r y).symm]
    exact ricTower_normSq_le _ s y
  exact mul_pow_le_of_time_doubling_S122 (2 + s) ht hr
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s + 4))
    (nablaKRm04NormSqIntrinsic_nonneg S' s r y) hric h1

end Scale

end DifferentialGeometry.RicciFlow.LongTime
