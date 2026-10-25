import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.KcoreVolumeChainRev
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

theorem ballVolume_lower_of_centre_volume (g : SmoothRiemannianMetric I M) (x : M) {q h : ℝ}
    (hq : 0 ≤ q) (hh : 0 < h) (N : ℕ)
    (hcpt : IsCompact (riemannianClosedBallOf g x ((N + 4) * h)))
    (hRic : ∀ z ∈ riemannianBallOf g x ((N + 4) * h), ∀ v : TangentSpace I z,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner z v v ≤
        ricciTensor (I := I) g z v v)
    {w p : M} (hw : riemannianEDistOf g x w < ENNReal.ofReal ((N + 1) * h))
    (hp : riemannianEDistOf g x p < ENNReal.ofReal ((N + 1) * h))
    {κ₀ : ℝ} (hκ₀ : ENNReal.ofReal κ₀ ≤ riemannianVolumeMeasure I M g (riemannianBallOf g w h))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
        (ℓ / (2 * h)) ^ Module.finrank ℝ E *
        (chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1)) * κ₀)) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p ℓ) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hin : ∀ z, riemannianEDistOf g p z ≤ ENNReal.ofReal h →
      riemannianEDistOf g x z < ENNReal.ofReal ((N + 4) * h) := by
    intro z hz
    calc riemannianEDistOf g x z ≤ riemannianEDistOf g x p + riemannianEDistOf g p z :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal ((N + 1) * h) + ENNReal.ofReal h :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz) hp hz
      _ = ENNReal.ofReal ((N + 2) * h) := by
          rw [← ENNReal.ofReal_add (by positivity) hh.le]; ring_nf
      _ ≤ ENNReal.ofReal ((N + 4) * h) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hr := ballVolume_ratio_of_isCompact g p hq hℓ hℓh
    (hcpt.of_isClosed_subset (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g p h)
      (fun z hz => (hin z hz).le))
    (fun z hz v => hRic z (hin z hz.le) v)
  have ht := ballVolume_through_centre g x hq hh N hcpt hRic hw hp
  have ha : 0 ≤ Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
      (ℓ / (2 * h)) ^ Module.finrank ℝ E := by positivity
  have hc : 0 ≤ chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1)) :=
    pow_nonneg (chainConst_pos _ q h).le _
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc]
  calc _ ≤ ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
          (ℓ / (2 * h)) ^ Module.finrank ℝ E) *
        (ENNReal.ofReal (chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1))) *
          riemannianVolumeMeasure I M g (riemannianBallOf g w h)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hκ₀)
    _ ≤ ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
          (ℓ / (2 * h)) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p h) := mul_le_mul' le_rfl ht
    _ ≤ _ := hr

theorem exists_ballVolume_lower_bound_of_centre_volume_of_pow
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    (G : ∀ n, SmoothRiemannianMetric I (M n)) (x : ∀ n, M n) {rho κ a₀ : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀) (k : ℕ)
    (hvx : ∀ᶠ n in atTop, ∀ b : ℝ, 0 < b → b ≤ a₀ →
      ENNReal.ofReal (κ * b ^ k) ≤
        riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) (x n) b))
    (hgeo : ∀ R : ℝ, R < rho → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
      ∀ z ∈ riemannianBallOf (G n) (x n) R, ∀ v : TangentSpace I z,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * (G n).inner z v v ≤
          ricciTensor (I := I) (G n) z v v) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (G n) (x n) r,
        ENNReal.ofReal (κ' * a ^ k) ≤
          riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) y a) := by
  intro r R hr hrR hRrho J hJ
  set a : ℝ := min (R - r) (min 1 (1 / (J + 1))) with hadef
  have ha : 0 < a := lt_min (sub_pos.mpr hrR) (lt_min one_pos (by positivity))
  have haR : a ≤ R - r := min_le_left _ _
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haJ' : a ≤ 1 / (J + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have haJ : a * (J + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp haJ'
  have haJ2 : a * J ≤ 1 := by nlinarith
  have ha4 : a ^ 4 * J ^ 2 ≤ 1 := by
    have h0 : 0 ≤ a * J := mul_nonneg ha.le hJ
    have h1 : (a * J) ^ 2 ≤ 1 := by nlinarith
    have h2 : a ^ 2 ≤ 1 := by nlinarith
    calc a ^ 4 * J ^ 2 = a ^ 2 * (a * J) ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h1 (by positivity) zero_le_one
      _ = 1 := by ring
  set h : ℝ := min a (min a₀ ((R - r) / 5)) with hhdef
  have hh : 0 < h := lt_min ha (lt_min ha₀ (by linarith))
  have hha : h ≤ a := min_le_left _ _
  have hha₀ : h ≤ a₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hh5 : h ≤ (R - r) / 5 := (min_le_right _ _).trans (min_le_right _ _)
  set N : ℕ := ⌈r / h⌉₊ with hNdef
  have hN1 : r ≤ N * h := by
    have := Nat.le_ceil (r / h)
    rwa [div_le_iff₀ hh] at this
  have hN2 : (N : ℝ) * h < r + h := by
    have := Nat.ceil_lt_add_one (div_nonneg hr.le hh.le)
    rw [← hNdef] at this
    have := mul_lt_mul_of_pos_right this hh
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
  have hNR : ((N : ℝ) + 4) * h ≤ R := by nlinarith
  obtain ⟨q, hq, hgeoR⟩ := hgeo R hRrho
  set C : ℝ := Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
    (h / (2 * h)) ^ Module.finrank ℝ E *
    chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1)) with hCdef
  have hCpos : 0 < C := by
    rw [hCdef]
    exact mul_pos (mul_pos (Real.exp_pos _)
      (pow_pos (div_pos hh (by positivity)) _))
      (pow_pos (chainConst_pos _ _ _) _)
  refine ⟨a, C * κ * (h / a) ^ k, ha, ?_, by linarith, ha4, ?_⟩
  · exact mul_pos (mul_pos hCpos hκ) (pow_pos (div_pos hh ha) k)
  filter_upwards [hvx, hgeoR] with m hvxm hgeom
  obtain ⟨hcpt, hRic⟩ := hgeom
  have hcpt' : IsCompact (riemannianClosedBallOf (G m) (x m) ((N + 4) * h)) :=
    hcpt.of_isClosed_subset (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf (G m) (x m) _)
      (riemannianClosedBallOf_mono (G m) (x m) hNR)
  have hRic' : ∀ z ∈ riemannianBallOf (G m) (x m) ((N + 4) * h), ∀ v : TangentSpace I z,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * (G m).inner z v v ≤
        ricciTensor (I := I) (G m) z v v :=
    fun z hz v => hRic z (DifferentialGeometry.riemannianBallOf_mono (G m) (x m) hNR hz) v
  intro y hy
  have hyN : riemannianEDistOf (G m) (x m) y < ENNReal.ofReal ((N + 1) * h) :=
    lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith))
  have hxN : riemannianEDistOf (G m) (x m) (x m) < ENNReal.ofReal ((N + 1) * h) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hloc := ballVolume_lower_of_centre_volume (g := G m) (x := x m) hq hh N hcpt' hRic'
    (w := x m) (p := y) (κ₀ := κ * h ^ k) hxN hyN (hvxm h hh hha₀) hh le_rfl
  have hpow : (h / a) ^ k * a ^ k = h ^ k := by
    rw [div_pow, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ha.ne'), mul_one]
  calc ENNReal.ofReal (C * κ * (h / a) ^ k * a ^ k)
      = ENNReal.ofReal (C * (κ * h ^ k)) := by
        congr 1
        rw [show C * κ * (h / a) ^ k * a ^ k =
          (C * κ) * ((h / a) ^ k * a ^ k) by ring, hpow]
        ring
    _ = ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * h)) *
          (h / (2 * h)) ^ Module.finrank ℝ E *
          (chainConst (Module.finrank ℝ E) q h ^ (2 * (N + 1)) * (κ * h ^ k))) := by
        rw [hCdef]
        congr 1
        ring
    _ ≤ riemannianVolumeMeasure I (M m) (G m) (riemannianBallOf (G m) y h) := hloc
    _ ≤ riemannianVolumeMeasure I (M m) (G m) (riemannianBallOf (G m) y a) :=
        measure_mono (DifferentialGeometry.riemannianBallOf_mono (G m) y hha)

theorem exists_ballVolume_lower_bound_of_centre_volume
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    (G : ∀ n, SmoothRiemannianMetric I (M n)) (x : ∀ n, M n) {rho κ a₀ : ℝ}
    (hκ : 0 < κ) (ha₀ : 0 < a₀)
    (hvx : ∀ᶠ n in atTop, ∀ b : ℝ, 0 < b → b ≤ a₀ →
      ENNReal.ofReal (κ * b ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) (x n) b))
    (hgeo : ∀ R : ℝ, R < rho → ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
      ∀ z ∈ riemannianBallOf (G n) (x n) R, ∀ v : TangentSpace I z,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * (G n).inner z v v ≤
          ricciTensor (I := I) (G n) z v v) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (G n) (x n) r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I (M n) (G n) (riemannianBallOf (G n) y a) :=
  exists_ballVolume_lower_bound_of_centre_volume_of_pow (k := Module.finrank ℝ E)
    G x hκ ha₀ hvx hgeo

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
