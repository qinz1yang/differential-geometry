module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovLocal
public import DifferentialGeometry.Geometry.Comparison.Volume.SmallRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def bishopGromovRadius (K : ℝ) (R₀ : ℝ≥0∞) : ℝ≥0∞ :=
  if 0 < K then min R₀ (ENNReal.ofReal (Real.pi / Real.sqrt K)) else R₀

@[simp] theorem bishopGromovRadius_of_nonpos {K : ℝ} (hK : K ≤ 0)
    (R₀ : ℝ≥0∞) : bishopGromovRadius K R₀ = R₀ := by
  simp [bishopGromovRadius, not_lt.mpr hK]

@[simp] theorem bishopGromovRadius_of_pos {K : ℝ} (hK : 0 < K)
    (R₀ : ℝ≥0∞) :
    bishopGromovRadius K R₀ =
      min R₀ (ENNReal.ofReal (Real.pi / Real.sqrt K)) := by
  simp [bishopGromovRadius, hK]

theorem bishopGromovRadius_le_source (K : ℝ) (R₀ : ℝ≥0∞) :
    bishopGromovRadius K R₀ ≤ R₀ := by
  by_cases hK : 0 < K
  · simp [bishopGromovRadius, hK]
  · simp [bishopGromovRadius, hK]

theorem ofReal_le_conjugateRadius_of_le_bishopGromovRadius
    {K R : ℝ} {R₀ : ℝ≥0∞} (hK : 0 < K)
    (hR : ENNReal.ofReal R ≤ bishopGromovRadius K R₀) :
    R ≤ Real.pi / Real.sqrt K := by
  have hq : 0 < Real.pi / Real.sqrt K :=
    div_pos Real.pi_pos (Real.sqrt_pos.2 hK)
  have hof : ENNReal.ofReal R ≤
      ENNReal.ofReal (Real.pi / Real.sqrt K) := by
    exact hR.trans (by simp [bishopGromovRadius, hK])
  exact (ENNReal.ofReal_le_ofReal_iff hq.le).mp hof

theorem localBishopGromov_cross [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (K : ℝ) (R₀ : Set.Ioi (0 : ℝ≥0∞))
    (hRic : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hR : ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1) :
    AsymptoticVolumeRatio.ballVolume g p R *
        ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) *
        AsymptoticVolumeRatio.ballVolume g p s := by
  have hRsource : ENNReal.ofReal R ≤ R₀.1 :=
    hR.trans (bishopGromovRadius_le_source K R₀.1)
  have hsubset :
      {y : M | riemannianEDist I p y < ENNReal.ofReal R} ⊆
        {y : M | riemannianEDist I p y < R₀.1} := by
    intro y hy
    exact hy.trans_le hRsource
  have hRicR : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) :=
    BonnetMyers.ricciBoundedBelowOn_mono hsubset hRic
  have hconj : 0 < K → R ≤ Real.pi / Real.sqrt K := fun hK =>
    ofReal_le_conjugateRadius_of_le_bishopGromovRadius hK hR
  simpa only [AsymptoticVolumeRatio.ballVolume] using
    modelVolume_cross_endpoint_of_ricciBoundedBelowOn
      (I := I) g hEnorm p hs hsR hconj hRicR

theorem localBishopGromov_ratio [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (K : ℝ) (R₀ : Set.Ioi (0 : ℝ≥0∞))
    (hRic : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hR : ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1) :
    AsymptoticVolumeRatio.ballVolume g p R /
        ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) ≤
      AsymptoticVolumeRatio.ballVolume g p s /
        ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) s) := by
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hRpos : 0 < R := hs.trans_le hsR
  have hRmodel : Volume.Model.modelVolumeAdmissible K R :=
    ⟨hRpos.le, fun hK =>
      ofReal_le_conjugateRadius_of_le_bishopGromovRadius hK hR⟩
  have hsmodel : Volume.Model.modelVolumeAdmissible K s :=
    ⟨hs.le, fun hK => hsR.trans
      (ofReal_le_conjugateRadius_of_le_bishopGromovRadius hK hR)⟩
  have hmR : 0 < ENNReal.ofReal (Volume.Model.modelVolume K n R) :=
    ENNReal.ofReal_pos.2 (Volume.Model.modelVolume_pos hn hRpos hRmodel)
  have hms : 0 < ENNReal.ofReal (Volume.Model.modelVolume K n s) :=
    ENNReal.ofReal_pos.2 (Volume.Model.modelVolume_pos hn hs hsmodel)
  have hcross := localBishopGromov_cross
    (I := I) g hEnorm p K R₀ hRic hs hsR hR
  apply (ENNReal.div_le_iff hmR.ne' ENNReal.ofReal_ne_top).2
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hms.ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa only [n, mul_comm] using hcross

theorem localBishopGromov_absolute_upper [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (K : ℝ) (R₀ : Set.Ioi (0 : ℝ≥0∞))
    (hRic : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    {R : ℝ} (hRpos : 0 < R)
    (hR : ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1) :
    AsymptoticVolumeRatio.ballVolume g p R ≤
      ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) := by
  let n : ℕ := Module.finrank ℝ E
  let c : ℝ≥0∞ := AsymptoticVolumeRatio.ballVolume g p R /
    ENNReal.ofReal (Volume.Model.modelVolume K n R)
  have hRmodel : Volume.Model.modelVolumeAdmissible K R :=
    ⟨hRpos.le, fun hK =>
      ofReal_le_conjugateRadius_of_le_bishopGromovRadius hK hR⟩
  have hmR : 0 < ENNReal.ofReal (Volume.Model.modelVolume K n R) := by
    exact ENNReal.ofReal_pos.2
      (Volume.Model.modelVolume_pos (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) hRpos hRmodel)
  have hsmall : Tendsto (fun s : ℝ => AsymptoticVolumeRatio.ballVolume g p s /
      ENNReal.ofReal (Volume.Model.modelVolume K n s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [n] using tendsto_ballVolume_div_modelVolume
      (I := I) g hEnorm p K
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c ≤ AsymptoticVolumeRatio.ballVolume g p s /
        ENNReal.ofReal (Volume.Model.modelVolume K n s) := by
    have heventR : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ R :=
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
        (Iic_mem_nhds hRpos)
    filter_upwards [self_mem_nhdsWithin, heventR] with s hs hsR
    simpa only [c, n] using
      localBishopGromov_ratio (I := I) g hEnorm p K R₀ hRic hs hsR hR
  have hc : c ≤ 1 := ge_of_tendsto hsmall hle
  have hraw := (ENNReal.div_le_iff hmR.ne' ENNReal.ofReal_ne_top).1
    (show AsymptoticVolumeRatio.ballVolume g p R / ENNReal.ofReal (Volume.Model.modelVolume K n R) ≤ 1 by
      simpa only [c] using hc)
  simpa only [n, one_mul] using hraw

theorem localBishopGromovVolumeComparison [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (K : ℝ) (R₀ : Set.Ioi (0 : ℝ≥0∞))
    (hRic : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K)) :
    (∀ {s R : ℝ}, 0 < s → s ≤ R →
        ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1 →
        AsymptoticVolumeRatio.ballVolume g p R /
            ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) ≤
          AsymptoticVolumeRatio.ballVolume g p s /
            ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) s)) ∧
      Tendsto (fun r : ℝ => AsymptoticVolumeRatio.ballVolume g p r /
          ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ {R : ℝ}, 0 < R →
        ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1 →
        AsymptoticVolumeRatio.ballVolume g p R ≤
          ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R)) := by
  refine ⟨?_, tendsto_ballVolume_div_modelVolume (I := I) g hEnorm p K, ?_⟩
  · intro s R hs hsR hR
    exact localBishopGromov_ratio (I := I) g hEnorm p K R₀ hRic hs hsR hR
  · intro R hRpos hR
    exact localBishopGromov_absolute_upper
      (I := I) g hEnorm p K R₀ hRic hRpos hR

end DifferentialGeometry.Geometry.Comparison.Volume
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Connected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M]

theorem all_centre_volume_lower_of_seed
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K r₀ w R a : ℝ}
    (hK : K ≤ 0) (hr₀ : 0 < r₀) (hw : 0 < w) (hR : r₀ ≤ R)
    (ha : 0 < a) (haR : a ≤ R)
    (hseed : ENNReal.ofReal (w * r₀ ^ Module.finrank ℝ E) ≤ AsymptoticVolumeRatio.ballVolume g p r₀)
    (hRic : ∀ y ∈ riemannianBallOf g p (3 * R), ∀ v : TangentSpace I y,
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) * g.inner y v v) ≤
        ricciTensor g y v v) :
    ∀ x ∈ riemannianClosedBallOf g p R,
      ENNReal.ofReal (w * r₀ ^ Module.finrank ℝ E *
          Volume.Model.modelVolume K (Module.finrank ℝ E) a /
          Volume.Model.modelVolume K (Module.finrank ℝ E) (2 * R)) ≤
        AsymptoticVolumeRatio.ballVolume g x a := by
  intro x hx
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hRpos : 0 < R := hr₀.trans_le hR
  have h2R : 0 < 2 * R := by linarith
  have hseed_subset :
      {y : M | riemannianEDist I p y < ENNReal.ofReal r₀} ⊆
        {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)} := by
    intro y hy
    have hy' : riemannianEDistOf g p y < ENNReal.ofReal r₀ := by
      simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hy
    have hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm g x p]
      exact hx
    have hxy : riemannianEDistOf g x y < ENNReal.ofReal (2 * R) := by
      calc
        riemannianEDistOf g x y ≤ riemannianEDistOf g x p + riemannianEDistOf g p y :=
          riemannianEDistOf_triangle g x p y
        _ < ENNReal.ofReal R + ENNReal.ofReal r₀ :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxp) hxp hy'
        _ = ENNReal.ofReal (R + r₀) := (ENNReal.ofReal_add hRpos.le hr₀.le).symm
        _ ≤ ENNReal.ofReal (2 * R) := ENNReal.ofReal_le_ofReal (by linarith)
    simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hxy
  have hric_subset :
      {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)} ⊆
        riemannianBallOf g p (3 * R) := by
    intro y hy
    have hy' : riemannianEDistOf g x y < ENNReal.ofReal (2 * R) := by
      simpa only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist g hEnorm] using hy
    have hxp : riemannianEDistOf g p x ≤ ENNReal.ofReal R := hx
    have hpy : riemannianEDistOf g p y < ENNReal.ofReal (3 * R) := by
      calc
        riemannianEDistOf g p y ≤ riemannianEDistOf g p x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g p x y
        _ < ENNReal.ofReal R + ENNReal.ofReal (2 * R) :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxp) hxp hy'
        _ = ENNReal.ofReal (R + 2 * R) := (ENNReal.ofReal_add hRpos.le (by linarith)).symm
        _ = ENNReal.ofReal (3 * R) := by ring_nf
    exact hpy
  have hRicx : BonnetMyers.ricciBoundedBelowOn g
      {y : M | riemannianEDist I x y < ENNReal.ofReal (2 * R)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := by
    intro y hy v
    exact hRic y (hric_subset hy) v
  have hcross := localBishopGromov_cross (I := I) g hEnorm x K
    ⟨ENNReal.ofReal (2 * R), ENNReal.ofReal_pos.mpr h2R⟩ hRicx ha
    (R := 2 * R) (by linarith) (by
      rw [bishopGromovRadius_of_nonpos hK])
  have hseed_le : ENNReal.ofReal (w * r₀ ^ n) ≤ AsymptoticVolumeRatio.ballVolume g x (2 * R) :=
    hseed.trans (measure_mono hseed_subset)
  have hV2 : 0 < Volume.Model.modelVolume K n (2 * R) :=
    Volume.Model.modelVolume_pos hn h2R ⟨h2R.le, fun hKpos => (not_lt_of_ge hK hKpos).elim⟩
  have hVa : 0 < Volume.Model.modelVolume K n a :=
    Volume.Model.modelVolume_pos hn ha ⟨ha.le, fun hKpos => (not_lt_of_ge hK hKpos).elim⟩
  have hstep : ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (Volume.Model.modelVolume K n a) ≤
      ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) * AsymptoticVolumeRatio.ballVolume g x a := by
    calc
      ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (Volume.Model.modelVolume K n a) ≤
          AsymptoticVolumeRatio.ballVolume g x (2 * R) * ENNReal.ofReal (Volume.Model.modelVolume K n a) := by gcongr
      _ ≤ ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) * AsymptoticVolumeRatio.ballVolume g x a := hcross
  have hkey : ENNReal.ofReal ((w * r₀ ^ n) * Volume.Model.modelVolume K n a) ≤
      ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) * AsymptoticVolumeRatio.ballVolume g x a := by
    calc
      ENNReal.ofReal ((w * r₀ ^ n) * Volume.Model.modelVolume K n a) =
          ENNReal.ofReal (w * r₀ ^ n) * ENNReal.ofReal (Volume.Model.modelVolume K n a) :=
        ENNReal.ofReal_mul (p := w * r₀ ^ n) (q := Volume.Model.modelVolume K n a)
          (mul_nonneg hw.le (pow_nonneg hr₀.le _))
      _ ≤ ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) * AsymptoticVolumeRatio.ballVolume g x a := hstep
  have hdiv : ENNReal.ofReal ((w * r₀ ^ n) * Volume.Model.modelVolume K n a) /
      ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) ≤ AsymptoticVolumeRatio.ballVolume g x a :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hV2).ne' ENNReal.ofReal_ne_top).mpr
      (by simpa only [mul_comm] using hkey)
  calc
    ENNReal.ofReal (w * r₀ ^ n * Volume.Model.modelVolume K n a /
        Volume.Model.modelVolume K n (2 * R)) =
        ENNReal.ofReal ((w * r₀ ^ n) * Volume.Model.modelVolume K n a) /
          ENNReal.ofReal (Volume.Model.modelVolume K n (2 * R)) :=
      ENNReal.ofReal_div_of_pos hV2
    _ ≤ AsymptoticVolumeRatio.ballVolume g x a := hdiv

end Connected

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
