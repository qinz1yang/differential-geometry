module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Ball
public import DifferentialGeometry.Geometry.Comparison.Volume.Entropy
public import DifferentialGeometry.Geometry.Comparison.Volume.LocalDoubling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open _root_.Bundle _root_.Manifold _root_.MeasureTheory _root_.Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

def localDoublingFactor (n : ℕ) (a : ℝ) : ℝ :=
  hyperbolicRadialVolume (Real.sqrt (a / ((n - 1 : ℕ) : ℝ))) (n - 1) 1 /
    hyperbolicRadialVolume (Real.sqrt (a / ((n - 1 : ℕ) : ℝ))) (n - 1) (1 / 2)

theorem one_le_localDoublingFactor (n : ℕ) (a : ℝ) :
    1 ≤ localDoublingFactor n a := by
  let q := Real.sqrt (a / ((n - 1 : ℕ) : ℝ))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hden : 0 < hyperbolicRadialVolume q (n - 1) (1 / 2) :=
    hyperbolicRadialVolume_pos hq (by norm_num)
  apply (one_le_div hden).2
  change (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hyperbolicDensity q (n - 1) t) ≤
    ∫ t in (0 : ℝ)..(1 : ℝ), hyperbolicDensity q (n - 1) t
  apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hyperbolicDensity_pos hq ht.1).le
  · exact (hyperbolicDen_continuous q (n - 1)).intervalIntegrable _ _


theorem doublingConstant_eq_localDoublingFactor (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : 0 ≤ a) :
    doublingConstant n a = localDoublingFactor n a := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hdpos : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hd : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hdpos
  have hfrac : 0 ≤ a / ((n - 1 : ℕ) : ℝ) := div_nonneg ha hd.le
  set q : ℝ := Real.sqrt (a / ((n - 1 : ℕ) : ℝ)) with hqdef
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = a / ((n - 1 : ℕ) : ℝ) := by
    rw [hqdef]
    exact Real.sq_sqrt hfrac
  have hK : -a / (n - 1 : ℕ) = -(q ^ 2) := by rw [hq2, neg_div]
  have hnum : modelVolume (-a / (n - 1 : ℕ)) n 1 =
      (n : ℝ) * euclideanUnitBallVolume n * hyperbolicRadialVolume q (n - 1) 1 := by
    rw [hK, modelVolume_neg_sq q n 1 hq]
  have hden : modelVolume (-a / (n - 1 : ℕ)) n (1 / 2) =
      (n : ℝ) * euclideanUnitBallVolume n * hyperbolicRadialVolume q (n - 1) (1 / 2) := by
    rw [hK, modelVolume_neg_sq q n (1 / 2) hq]
  have hc : (n : ℝ) * euclideanUnitBallVolume n ≠ 0 :=
    mul_ne_zero hn0 (euclideanUnitBallVolume_pos n).ne'
  rw [doublingConstant, localDoublingFactor, ← hqdef, hnum, hden]
  rw [mul_div_mul_left _ _ hc]


theorem one_le_doublingConstant (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : 0 ≤ a) :
    1 ≤ doublingConstant n a := by
  rw [doublingConstant_eq_localDoublingFactor n a hn ha]
  exact one_le_localDoublingFactor n a


section LocalVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem local_volume_doubling_of_localDoubling
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hRic : ∀ y ∈ riemannianBallOf (I := I) g x r, ∀ v : TangentSpace I y,
      -a * r⁻¹ ^ 2 * g.inner y v v ≤ metricRicciAt g y (fun _ => v)) :
    (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal ≤
      localDoublingFactor (Module.finrank ℝ E) a *
        (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x (r / 2))).toReal := by
  have hballR : riemannianBallOf (I := I) (M := M) g x r =
      {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal r} := by
    unfold riemannianBallOf
    congr with y
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) (M := M) g hEnorm x y]
  have hballS : riemannianBallOf (I := I) (M := M) g x (r / 2) =
      {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal (r / 2)} := by
    unfold riemannianBallOf
    congr with y
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) (M := M) g hEnorm x y]
  have hRicOn : ricciBoundedBelowOn (I := I) (M := M) g
      {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal r} (-a / r ^ 2) := by
    intro y hy v
    have hyb : y ∈ riemannianBallOf (I := I) (M := M) g x r := by
      rw [hballR]
      exact hy
    have h := hRic y hyb v
    have hmetric : metricRicciAt (I := I) (M := M) g y (fun _ : Fin 2 => v) =
        ricciTensor (I := I) (M := M) g y v v := by
      have hv : (fun _ : Fin 2 => v) = vec2 v v := by
        funext i
        fin_cases i <;> simp [vec2]
      rw [hv]
      exact metricRicciAt_apply_eq_ricciTensor (I := I) (M := M) g y v v
    have hc : -a * r⁻¹ ^ 2 = -a / r ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    rw [hmetric, hc] at h
    exact h
  rw [hballR, hballS]
  have hmain := localDoubling (I := I) (M := M) g hEnorm x hn ha hr hRicOn
  have hmono : riemannianVolumeMeasure I M g
        {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal (r / 2)} ≤
      riemannianVolumeMeasure I M g
        {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal r} :=
    measure_mono fun y hy => lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith))
  have hdcpos : 0 ≤ doublingConstant (Module.finrank ℝ E) a :=
    (doublingConstant_pos (Module.finrank ℝ E) a hn ha).le
  calc (riemannianVolumeMeasure I M g
        {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal r}).toReal
      ≤ (ENNReal.ofReal (doublingConstant (Module.finrank ℝ E) a) *
          riemannianVolumeMeasure I M g
            {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal (r / 2)}).toReal :=
        ENNReal.toReal_mono' hmain fun hb => by
          rcases ENNReal.mul_eq_top.1 hb with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact top_unique (h2 ▸ hmono)
          · exact absurd h1 ENNReal.ofReal_ne_top
    _ = doublingConstant (Module.finrank ℝ E) a *
        (riemannianVolumeMeasure I M g
          {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal (r / 2)}).toReal :=
        ENNReal.toReal_ofReal_mul _ _ hdcpos
    _ = localDoublingFactor (Module.finrank ℝ E) a *
        (riemannianVolumeMeasure I M g
          {y : M | riemannianEDist (I := I) (M := M) x y < ENNReal.ofReal (r / 2)}).toReal := by
        rw [doublingConstant_eq_localDoublingFactor (Module.finrank ℝ E) a hn ha]


end LocalVolume

section LocalEntropy

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem _root_.DifferentialGeometry.Geometry.Riemannian.local_entropy_volume_of_doubling [I.Boundaryless]
    (hdim : 2 ≤ Module.finrank ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdoubling : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
      (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) g x r, ∀ v : TangentSpace I y,
        -a * r⁻¹ ^ 2 * g.inner y v v ≤ metricRicciAt g y (fun _ => v)) →
      (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal ≤
        localDoublingFactor (Module.finrank ℝ E) a *
          (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x (r / 2))).toReal) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
      (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) g x r, ∀ v : TangentSpace I y,
        -a * r⁻¹ ^ 2 * g.inner y v v ≤ metricRicciAt g y (fun _ => v)) →
      (∀ y ∈ riemannianBallOf (I := I) g x r, metricScalarAt g y ≤ b * r⁻¹ ^ 2) →
      muSobolev g (r ^ 2) ≤
        ((Real.log ((riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal /
          r ^ Module.finrank ℝ E) + C : ℝ) : EReal) := by
  let _ := ha
  refine ⟨cutoffEntropyConstant (Module.finrank ℝ E)
    (localDoublingFactor (Module.finrank ℝ E) a) b, ?_⟩
  intro M _ _ _ _ _ g x r hr hRic hscalar
  exact muSobolev_le_log_volume_add_of_doubling (I := I) (M := M) g hdim x hr
    (one_le_localDoublingFactor (Module.finrank ℝ E) a) hb
    (hdoubling M g x r hr hRic) hscalar

end LocalEntropy

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
