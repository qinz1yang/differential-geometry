module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Curvature.SectionalRicciBound
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

open DifferentialGeometry.Geometry.Comparison.Volume.Model

public section

section ModifiedScale

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem modelVolume_neg_inv_sq_mul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    modelVolume (-(c ^ 2)⁻¹) n c = c ^ n * modelVolume (-1) n 1 := by
  have h := modelVolume_neg_sq_scale 1 c 1 n zero_le_one hc hn
  simpa only [one_pow, mul_one, one_div, inv_pow] using h

theorem volume_upper_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ} (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hvol : vol r = w * r ^ n)
    (hcross : vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r) :
    vol (2 * ρ) / (2 * ρ) ^ n ≤
      (modelVolume (-1) n 1 / Volume.Model.euclideanUnitBallVolume n) * w := by
  have h2ρ : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hω : 0 < Volume.Model.euclideanUnitBallVolume n := Volume.Model.euclideanUnitBallVolume_pos n
  have hV2 := modelVolume_neg_inv_sq_mul (n := n) hn h2ρ
  have hlow : Volume.Model.euclideanUnitBallVolume n * r ^ n ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n r :=
    euclideanUnitBallVolume_mul_pow_le_modelVolume_of_nonpos hn
      (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))) hr.le
  have hstep : vol (2 * ρ) * (Volume.Model.euclideanUnitBallVolume n * r ^ n) ≤
      ((2 * ρ) ^ n * modelVolume (-1) n 1) * (w * r ^ n) := by
    calc
      vol (2 * ρ) * (Volume.Model.euclideanUnitBallVolume n * r ^ n) ≤
          vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r :=
        mul_le_mul_of_nonneg_left hlow (hvol_nonneg _)
      _ ≤ modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r := hcross
      _ = ((2 * ρ) ^ n * modelVolume (-1) n 1) * (w * r ^ n) := by
        rw [hV2, hvol]
  have hcancel : vol (2 * ρ) * Volume.Model.euclideanUnitBallVolume n ≤
      (2 * ρ) ^ n * modelVolume (-1) n 1 * w := by
    apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
    convert hstep using 1 <;> ring
  apply (div_le_iff₀ (pow_pos h2ρ n)).mpr
  calc
    vol (2 * ρ) ≤ ((2 * ρ) ^ n * modelVolume (-1) n 1 * w) /
        Volume.Model.euclideanUnitBallVolume n := (le_div_iff₀ hω).mpr hcancel
    _ = (modelVolume (-1) n 1 / Volume.Model.euclideanUnitBallVolume n) * w *
        (2 * ρ) ^ n := by
      field_simp [hω.ne']

theorem volume_lower_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ}
    (hmono : ∀ {r r' : ℝ}, 0 < r → r ≤ r' → vol r ≤ vol r')
    (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w u ρ' : ℝ} (hu : 0 < u) (hρ' : 0 < ρ')
    (hvol : vol u = w * u ^ n)
    (hcross : vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) ≤
      modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2)) :
    Volume.Model.euclideanUnitBallVolume n / (2 ^ n * modelVolume (-1) n 1) * w ≤
      vol ρ' / ρ' ^ n := by
  have hρ'half : 0 < ρ' / 2 := half_pos hρ'
  have hV1 : 0 < modelVolume (-1) n 1 :=
    modelVolume_pos hn zero_lt_one ⟨zero_le_one, by norm_num⟩
  have hVu := modelVolume_neg_inv_sq_mul (n := n) hn hu
  have hlow : Volume.Model.euclideanUnitBallVolume n * (ρ' / 2) ^ n ≤
      modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) :=
    euclideanUnitBallVolume_mul_pow_le_modelVolume_of_nonpos hn
      (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))) hρ'half.le
  have hstep : vol u * (Volume.Model.euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
      (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by
    calc
      vol u * (Volume.Model.euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
          vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) :=
        mul_le_mul_of_nonneg_left hlow (hvol_nonneg _)
      _ ≤ modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2) := hcross
      _ = (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by rw [hVu]
  have hstep' : (w * u ^ n) * (Volume.Model.euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
      (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by
    simpa only [hvol] using hstep
  have hcancel : w * Volume.Model.euclideanUnitBallVolume n * (ρ' / 2) ^ n ≤
      modelVolume (-1) n 1 * vol (ρ' / 2) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hu n)).mp
    convert hstep' using 1 <;> ring
  have hpow2 : (ρ' / 2) ^ n = ρ' ^ n / 2 ^ n := by
    rw [div_pow]
  have hcancel' : w * Volume.Model.euclideanUnitBallVolume n / 2 ^ n * ρ' ^ n ≤
      modelVolume (-1) n 1 * vol (ρ' / 2) := by
    convert hcancel using 1
    rw [hpow2]
    ring
  have hdiv : (w * Volume.Model.euclideanUnitBallVolume n / 2 ^ n) /
      modelVolume (-1) n 1 * ρ' ^ n ≤ vol (ρ' / 2) := by
    have h := (div_le_iff₀ hV1).mpr (by simpa only [mul_comm] using hcancel')
    convert h using 1
    ring_nf
  have hmono' : vol (ρ' / 2) ≤ vol ρ' := hmono hρ'half (by linarith)
  have hfinal : (w * Volume.Model.euclideanUnitBallVolume n / 2 ^ n) /
      modelVolume (-1) n 1 * ρ' ^ n ≤ vol ρ' := hdiv.trans hmono'
  apply (le_div_iff₀ (pow_pos hρ' n)).mpr
  convert hfinal using 1
  field_simp [hV1.ne']

theorem volume_bounds_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ}
    (hmono : ∀ {r r' : ℝ}, 0 < r → r ≤ r' → vol r ≤ vol r')
    (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w r ρ w' u ρ' : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ)
    (hvol : vol r = w * r ^ n)
    (hcross_upper : vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r)
    (hu : 0 < u) (hρ' : 0 < ρ')
    (hvol' : vol u = w' * u ^ n)
    (hcross_lower : vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) ≤
      modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2)) :
    (vol (2 * ρ) / (2 * ρ) ^ n ≤
        (modelVolume (-1) n 1 / Volume.Model.euclideanUnitBallVolume n) * w) ∧
      (Volume.Model.euclideanUnitBallVolume n / (2 ^ n * modelVolume (-1) n 1) * w' ≤
        vol ρ' / ρ' ^ n) :=
  ⟨volume_upper_at_modified_scale hn hvol_nonneg hr hρ hvol hcross_upper,
    volume_lower_at_modified_scale hn hmono hvol_nonneg hu hρ' hvol' hcross_lower⟩

end DifferentialGeometry.Geometry.Comparison.Volume

end

end ModifiedScale

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem ricciBoundedBelowOn_of_sectional_three
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    {S : Set M} {K : ℝ}
    (hsec : ∀ q ∈ S, SectionalBoundedBelowAt g q K) :
    BonnetMyers.ricciBoundedBelowOn g S (2 * K) := by
  have h := ricciBoundedBelowOn_of_sectionalBoundedBelowAt g hsec
  rw [hdim] at h
  norm_num at h
  exact h

end Curvature

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem collapseBallVolume_eq_comparison
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p r = AsymptoticVolumeRatio.ballVolume g p r := by
  unfold DifferentialGeometry.Geometry.Measure.ballVolume AsymptoticVolumeRatio.ballVolume riemannianBallOf
  simp only [riemannianEDistOf_eq_riemannianEDist g hEnorm]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem sectionalThree_ballVolume_mono
    (g : SmoothRiemannianMetric I M) (p : M) : Monotone (AsymptoticVolumeRatio.ballVolume g p) := by
  intro r R hrR
  apply measure_mono
  intro q hq
  exact hq.trans_le (ENNReal.ofReal_le_ofReal hrR)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
theorem sectionalThree_ballVolume_pos
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    0 < AsymptoticVolumeRatio.ballVolume g p r := by
  let : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  exact Measure.measure_pos_of_mem_nhds
    (riemannianVolumeMeasure (I := I) (M := M) g)
    (eventually_riemannianEDist_lt I p (ENNReal.ofReal_pos.mpr hr))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] in
omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem sectionalThree_ricci_on_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {K R : ℝ}
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q K) :
    BonnetMyers.ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < ENNReal.ofReal R} (2 * K) := by
  have h := ricciBoundedBelowOn_of_sectionalBoundedBelowAt g
    (S := {q : M | riemannianEDist I p q < ENNReal.ofReal R}) (K := K) ?_
  · rw [hdim] at h
    norm_num at h
    exact h
  intro q hq
  apply hsec q
  simpa only [riemannianBallOf, mem_ofPred_eq,
    riemannianEDistOf_eq_riemannianEDist g hEnorm] using hq

variable [ConnectedSpace M] [CompleteSpace M]

theorem sectionalThree_ballVolume_finite_of_complete
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {r : ℝ} (hr : 0 < r) : AsymptoticVolumeRatio.ballVolume g p r < ⊤ := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let : ProperSpace (TangentSpace I p) := FiniteDimensional.proper_real _
  let f := Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
  have hcompact : IsCompact (f '' Metric.closedBall (0 : TangentSpace I p) r) :=
    (isCompact_closedBall (0 : TangentSpace I p) r).image
      (Exponential.Intrinsic.Geodesic.expMapIntrinsic_continuous g hEnorm p)
  have hsubset : {q : M | riemannianEDist I p q < ENNReal.ofReal r} ⊆
      f '' Metric.closedBall (0 : TangentSpace I p) r := by
    intro q hq
    obtain ⟨v, hv, hlen⟩ :=
      Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing g hEnorm p q
    refine ⟨v, ?_, hv⟩
    have hnorm : ‖v‖ = Real.sqrt (g.inner p v v) := by
      have henorm := hEnorm p v
      rw [← ofReal_norm] at henorm
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v)
        (Real.sqrt_nonneg _)).mp henorm
    rw [Metric.mem_closedBall, dist_zero_right, hnorm, hlen]
    have hfin : riemannianEDist I p q ≠ ⊤ :=
      ne_top_of_lt (hq.trans ENNReal.ofReal_lt_top)
    have hreal := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hq
    exact (by simpa only [ENNReal.toReal_ofReal hr.le] using hreal.le)
  have hfinite : riemannianVolumeMeasure (I := I) (M := M) g
      (f '' Metric.closedBall (0 : TangentSpace I p) r) < ⊤ := hcompact.measure_lt_top
  exact (measure_mono hsubset).trans_lt hfinite

theorem localBishopGromov_cross_sectional_three
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ s R R₀ : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R) (hRR₀ : R < R₀)
    (hsec : ∀ q ∈ riemannianBallOf g p R₀, SectionalBoundedBelowAt g q (-κ)) :
    AsymptoticVolumeRatio.ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * AsymptoticVolumeRatio.ballVolume g p s := by
  have hRic := sectionalThree_ricci_on_ball g hEnorm hdim p hsec
  have hconj : 0 < -κ → R < Real.pi / Real.sqrt (-κ) := by
    intro hpos
    exact (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim
  have hRic' : BonnetMyers.ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < ENNReal.ofReal R₀}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)) := by
    simpa only [hdim, Nat.reduceSub, Nat.cast_ofNat] using hRic
  simpa only [AsymptoticVolumeRatio.ballVolume, hdim] using
    modelVolume_cross_of_ricciBoundedBelowOn g hEnorm p hs hsR hconj hRR₀ hRic'

theorem localBishopGromov_cross_endpoint_sectional_three
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    AsymptoticVolumeRatio.ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * AsymptoticVolumeRatio.ballVolume g p s := by
  have hRic := sectionalThree_ricci_on_ball g hEnorm hdim p hsec
  have hconj : 0 < -κ → R ≤ Real.pi / Real.sqrt (-κ) := by
    intro hpos
    exact (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim
  have hRic' : BonnetMyers.ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)) := by
    simpa only [hdim, Nat.reduceSub, Nat.cast_ofNat] using hRic
  simpa only [AsymptoticVolumeRatio.ballVolume, hdim] using
    modelVolume_cross_endpoint_of_ricciBoundedBelowOn g hEnorm p hs hsR hconj hRic'

theorem localBishopGromov_upper_sectional_three
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ R : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 < R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    AsymptoticVolumeRatio.ballVolume g p R ≤ ENNReal.ofReal (modelVolume (-κ) 3 R) := by
  have hRic := sectionalThree_ricci_on_ball g hEnorm hdim p hsec
  let R₀ : Set.Ioi (0 : ℝ≥0∞) := ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.mpr hR⟩
  have hRic' : BonnetMyers.ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)) := by
    simpa only [R₀, hdim, Nat.reduceSub, Nat.cast_ofNat] using hRic
  have hbound : ENNReal.ofReal R ≤ bishopGromovRadius (-κ) R₀.1 := by
    rw [bishopGromovRadius_of_nonpos (neg_nonpos.mpr hκ)]
  simpa only [hdim] using
    localBishopGromov_absolute_upper g hEnorm p (-κ) R₀ hRic' hR hbound

theorem sectionalThree_ballVolume_pos_finite
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    0 < AsymptoticVolumeRatio.ballVolume g p s ∧ AsymptoticVolumeRatio.ballVolume g p s < ⊤ := by
  refine ⟨sectionalThree_ballVolume_pos g p hs, ?_⟩
  exact ((sectionalThree_ballVolume_mono g p hsR).trans
    (localBishopGromov_upper_sectional_three g hEnorm hdim p hκ
      (hs.trans_le hsR) hsec)).trans_lt ENNReal.ofReal_lt_top

theorem localBishopGromov_real_cross_sectional_three
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    (AsymptoticVolumeRatio.ballVolume g p R).toReal * modelVolume (-κ) 3 s ≤
      modelVolume (-κ) 3 R * (AsymptoticVolumeRatio.ballVolume g p s).toReal := by
  have hfinite := sectionalThree_ballVolume_pos_finite g hEnorm hdim p hκ hs hsR hsec
  have hm (r : ℝ) (hr : 0 < r) : 0 < modelVolume (-κ) 3 r :=
    modelVolume_pos (by norm_num) hr
      ⟨hr.le, fun hpos => (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim⟩
  have hcross := localBishopGromov_cross_endpoint_sectional_three
    g hEnorm hdim p hκ hs hsR hsec
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.2.ne) hcross
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm s hs).le,
    ENNReal.toReal_ofReal (hm R (hs.trans_le hsR)).le] using hreal

theorem localBishopGromov_relative_ratios_sectional_three
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    0 < (AsymptoticVolumeRatio.ballVolume g p s).toReal ∧ 0 < (AsymptoticVolumeRatio.ballVolume g p R).toReal ∧
      AsymptoticVolumeRatio.ballVolume g p s < ⊤ ∧ AsymptoticVolumeRatio.ballVolume g p R < ⊤ ∧
      (AsymptoticVolumeRatio.ballVolume g p R).toReal / (AsymptoticVolumeRatio.ballVolume g p s).toReal ≤
        modelVolume (-κ) 3 R / modelVolume (-κ) 3 s ∧
      modelVolume (-κ) 3 s / modelVolume (-κ) 3 R ≤
        (AsymptoticVolumeRatio.ballVolume g p s).toReal / (AsymptoticVolumeRatio.ballVolume g p R).toReal := by
  have hsvol := sectionalThree_ballVolume_pos_finite g hEnorm hdim p hκ hs hsR hsec
  have hRvol := sectionalThree_ballVolume_pos_finite g hEnorm hdim p hκ
    (hs.trans_le hsR) le_rfl hsec
  have hsreal := ENNReal.toReal_pos hsvol.1.ne' hsvol.2.ne
  have hRreal := ENNReal.toReal_pos hRvol.1.ne' hRvol.2.ne
  have hm (r : ℝ) (hr : 0 < r) : 0 < modelVolume (-κ) 3 r :=
    modelVolume_pos (by norm_num) hr
      ⟨hr.le, fun hpos => (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim⟩
  have hcross := localBishopGromov_real_cross_sectional_three
    g hEnorm hdim p hκ hs hsR hsec
  refine ⟨hsreal, hRreal, hsvol.2, hRvol.2, ?_, ?_⟩
  · exact (div_le_div_iff₀ hsreal (hm s hs)).mpr hcross
  · apply (div_le_div_iff₀ (hm R (hs.trans_le hsR)) hRreal).mpr
    simpa only [mul_comm] using hcross

theorem sectionalThree_euclidean_le_model {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    Volume.Model.euclideanUnitBallVolume 3 * r ^ 3 ≤ modelVolume (-κ) 3 r :=
  euclideanUnitBallVolume_mul_pow_le_modelVolume_of_nonpos (n := 3) (by norm_num)
    (neg_nonpos.mpr hκ) hr

theorem sectionalThree_model_at_inverse_radius {R : ℝ} (hR : 0 < R) :
    modelVolume (-(R ^ 2)⁻¹) 3 R = R ^ 3 * modelVolume (-1) 3 1 := by
  have h := modelVolume_neg_sq_scale 1 R 1 3 zero_le_one hR (by norm_num)
  simpa only [one_div, one_pow, mul_one, inv_pow] using h

theorem sectionalThree_model_hyperbolic_integral (r : ℝ) :
    modelVolume (-1) 3 r =
      3 * Volume.Model.euclideanUnitBallVolume 3 * (∫ t in (0 : ℝ)..r, Real.sinh t ^ 2) := by
  have h := modelVolume_neg_sq 1 3 r zero_le_one
  simpa only [one_pow, Nat.cast_ofNat, Nat.reduceSub, Bishop.hyperbolicRadialVolume,
    HyperbolicModel.hyperbolicDensity, HyperbolicModel.hyperbolicSn, one_ne_zero, ite_false, one_mul, div_one] using h

theorem sectionalThree_hyperbolic_integral_pos :
    0 < ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
  have hm : 0 < modelVolume (-1) 3 1 :=
    modelVolume_pos (by norm_num) zero_lt_one ⟨zero_le_one, by norm_num⟩
  rw [sectionalThree_model_hyperbolic_integral] at hm
  exact (mul_pos_iff_of_pos_left
    (mul_pos (by norm_num) (Volume.Model.euclideanUnitBallVolume_pos 3))).mp hm

theorem sectionalThree_volume_upper_at_modified_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {w r ρ : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : DifferentialGeometry.Geometry.Measure.ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (DifferentialGeometry.Geometry.Measure.ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w := by
  rw [collapseBallVolume_eq_comparison g hEnorm] at hvol ⊢
  have hcross := localBishopGromov_real_cross_sectional_three
    g hEnorm hdim p (inv_nonneg.mpr (sq_nonneg _)) hr hrρ hsec
  have hvol' : (AsymptoticVolumeRatio.ballVolume g p r).toReal = w * r ^ 3 := by
    rw [hvol, ENNReal.toReal_ofReal (mul_pos hw (pow_pos hr 3)).le]
  have hbound := volume_upper_at_modified_scale (n := 3) (by norm_num)
    (vol := fun r => (AsymptoticVolumeRatio.ballVolume g p r).toReal) (fun _ => ENNReal.toReal_nonneg)
    hr hρ hvol' hcross
  rw [sectionalThree_model_hyperbolic_integral] at hbound
  convert hbound using 1
  field_simp [(Volume.Model.euclideanUnitBallVolume_pos 3).ne']

theorem sectionalThree_volume_lower_at_modified_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {w u ρ : ℝ}
    (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hvol : DifferentialGeometry.Geometry.Measure.ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p u,
      SectionalBoundedBelowAt g q (-(u ^ 2)⁻¹)) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
        (DifferentialGeometry.Geometry.Measure.ballVolume g p ρ).toReal / ρ ^ 3 := by
  rw [collapseBallVolume_eq_comparison g hEnorm] at hvol ⊢
  have hcross := localBishopGromov_real_cross_sectional_three
    g hEnorm hdim p (inv_nonneg.mpr (sq_nonneg _)) (half_pos hρ) (by linarith) hsec
  have hmono : ∀ {r r' : ℝ}, 0 < r → r ≤ r' →
      (AsymptoticVolumeRatio.ballVolume g p r).toReal ≤ (AsymptoticVolumeRatio.ballVolume g p r').toReal := by
    intro r r' hr hrr'
    exact ENNReal.toReal_mono
      (sectionalThree_ballVolume_finite_of_complete g hEnorm p (hr.trans_le hrr')).ne
      (sectionalThree_ballVolume_mono g p hrr')
  have hvol' : (AsymptoticVolumeRatio.ballVolume g p u).toReal = w * u ^ 3 := by
    rw [hvol, ENNReal.toReal_ofReal (mul_pos hw (pow_pos hu 3)).le]
  have hbound := volume_lower_at_modified_scale (n := 3) (by norm_num)
    (vol := fun r => (AsymptoticVolumeRatio.ballVolume g p r).toReal) hmono
    (fun _ => ENNReal.toReal_nonneg) hu hρ hvol' hcross
  have hI := sectionalThree_hyperbolic_integral_pos
  have hV := sectionalThree_model_hyperbolic_integral 1
  rw [hV] at hbound
  refine ⟨div_pos hw (mul_pos (by norm_num) hI), ?_⟩
  convert hbound using 1
  field_simp [hI.ne', (Volume.Model.euclideanUnitBallVolume_pos 3).ne']
  norm_num

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M] in
theorem sectionalThree_rescaled_ballVolume
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    (DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g)
      p 2).toReal = (DifferentialGeometry.Geometry.Measure.ballVolume g p (2 * ρ)).toReal / ρ ^ 3 := by
  have hsqrt : Real.sqrt ((ρ ^ 2)⁻¹) = ρ⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hρ]
  have harg : Real.sqrt ((ρ ^ 2)⁻¹) * (2 * ρ) = 2 := by
    rw [hsqrt]
    field_simp
  have hball := riemannianBallOf_scaleMetric
    (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g p (2 * ρ)
  rw [harg] at hball
  unfold DifferentialGeometry.Geometry.Measure.ballVolume
  rw [hball, volume_scale_apply, hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hsqrt]
  simp only [div_eq_mul_inv, inv_pow, mul_comm]

theorem sectionalThree_scaled_volume_upper_at_modified_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {w r ρ : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : DifferentialGeometry.Geometry.Measure.ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g)
      p 2).toReal ≤ 8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w := by
  have hbound := sectionalThree_volume_upper_at_modified_scale
    g hEnorm hdim p hw hr hρ hrρ hvol hsec
  rw [sectionalThree_rescaled_ballVolume g hdim p hρ]
  apply (div_le_iff₀ (pow_pos hρ 3)).mpr
  have hR : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hmul := (div_le_iff₀ (pow_pos hR 3)).mp hbound
  nlinarith only [hmul]

end Comparison

end DifferentialGeometry.Geometry.Comparison.Volume
