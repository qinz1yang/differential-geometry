module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAngleWindow
import all DifferentialGeometry.Geometry.Flow.CurveShortening.RampAngleWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
public import DifferentialGeometry.Analysis.Integration.LipschitzIntegralBound

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [CompleteSpace E] in
theorem angle_le_of_curvature_le {g : SmoothRiemannianMetric I Q} {c : CurveShortening.ProductCurve Q}
    {lam t ell K : ℝ} (hlam : 0 < lam) (hell : 0 < ell) (hK : 0 < K)
    (hdeg : c.degree = 1) (hsm : c.SmoothOn (I := I) {t})
    (hramp : c.IsRampOn (fun _ => g) lam {t})
    (hlen : ell ≤ c.length (fun _ => g) lam t)
    (hcurv : ∀ x, c.curvature (fun _ => g) lam x t ≤ K) :
    ∀ x, c.angle (fun _ => g) lam x t ≤ 2 * lam / ell + 2 * Real.sqrt (K * lam) := by
  intro x
  have ht : t ∈ ({t} : Set ℝ) := mem_singleton t
  have hucont : ContinuousOn (fun z => c.angle (fun _ => g) lam z t) (Icc x (x + 1)) :=
    ((c.angle_contDiff_of_immersedOn (fun _ => g) lam hlam hsm hramp.1 t
      ht).continuous).continuousOn
  have hvcont : ContinuousOn (fun z => c.speed (fun _ => g) lam z t) (Icc x (x + 1)) :=
    ((c.speed_contDiff_of_immersedOn (fun _ => g) lam hlam hsm hramp.1 t
      ht).continuous).continuousOn
  have hvnn : ∀ z ∈ Icc x (x + 1), 0 ≤ c.speed (fun _ => g) lam z t :=
    fun z _ => Real.sqrt_nonneg _
  have hunonneg : ∀ z ∈ Icc x (x + 1), 0 ≤ c.angle (fun _ => g) lam z t :=
    fun z _ => (hramp.2 z t ht).le
  have hslope : ∀ y ∈ Icc x (x + 1),
      c.angle (fun _ => g) lam x t -
          K * ∫ z in x..y, c.speed (fun _ => g) lam z t ≤
        c.angle (fun _ => g) lam y t := by
    intro y hy
    have h := c.abs_angle_sub_le_mul_arcLength (fun _ => g) lam hlam hsm hramp.1 ht
      hcurv hy.1
    have hle : |c.angle (fun _ => g) lam y t - c.angle (fun _ => g) lam x t| ≤
        K * ∫ z in x..y, c.speed (fun _ => g) lam z t := by
      simpa [CurveShortening.ProductCurve.arcLength] using h
    have hneg := neg_le_abs
      (c.angle (fun _ => g) lam y t - c.angle (fun _ => g) lam x t)
    linarith
  have hmass : (∫ z in x..(x + 1),
      c.angle (fun _ => g) lam z t * c.speed (fun _ => g) lam z t) = lam := by
    have hshift := (c.angle_mul_speed_periodic (fun _ => g) lam hsm t ht).intervalIntegral_add_eq x 0
    rw [zero_add] at hshift
    have hbase := CurveShortening.productCurve_integral_angle_of_smoothOn c (fun _ => g) lam hlam hsm ht
    rw [CurveShortening.ProductCurve.integral, hdeg, Int.cast_one, one_mul] at hbase
    calc (∫ z in x..(x + 1),
          c.angle (fun _ => g) lam z t * c.speed (fun _ => g) lam z t)
        = ∫ z in (0 : ℝ)..1,
          c.angle (fun _ => g) lam z t * c.speed (fun _ => g) lam z t := hshift
      _ = lam := hbase
  have hlen' : ell ≤ ∫ z in x..(x + 1), c.speed (fun _ => g) lam z t := by
    have hlen_eq : (∫ z in x..(x + 1), c.speed (fun _ => g) lam z t) =
        c.length (fun _ => g) lam t :=
      c.arcLength_period_eq_length (fun _ => g) lam hsm t ht x
    rw [hlen_eq]
    exact hlen
  exact DifferentialGeometry.Analysis.le_of_sub_le_integral_mul
    (u := fun z => c.angle (fun _ => g) lam z t)
    (v := fun z => c.speed (fun _ => g) lam z t)
    (a := x) (b := x + 1) (K := K) (ell := ell) (lam := lam)
    (by linarith) hK hell hucont hvcont hvnn hunonneg hslope hmass hlen'

end DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace CurveMap

end CurveMap

namespace ProductCurve

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q) (g : ℝ → SmoothRiemannianMetric I Q) (lambda : ℝ)

end ProductCurve

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

theorem exists_lambda_small_angle {ell K eta : ℝ} (hell : 0 < ell) (hK : 0 < K)
    (heta : 0 < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda ≤ lambda₀ →
        2 * lambda / ell + 2 * Real.sqrt (K * lambda) ≤ eta := by
  have hpos₁ : 0 < eta * ell / 4 := by positivity
  have hpos₂ : 0 < eta ^ 2 / (16 * K) := by positivity
  refine ⟨min 1 (min (eta * ell / 4) (eta ^ 2 / (16 * K))),
    lt_min one_pos (lt_min hpos₁ hpos₂), min_le_left _ _, ?_⟩
  intro lambda hlambda hle
  have h₁ : lambda ≤ eta * ell / 4 :=
    hle.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have h₂ : lambda ≤ eta ^ 2 / (16 * K) :=
    hle.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hterm₁ : 2 * lambda / ell ≤ eta / 2 := by
    rw [div_le_iff₀ hell]
    nlinarith [h₁]
  have hterm₂ : 2 * Real.sqrt (K * lambda) ≤ eta / 2 := by
    have hKlam : K * lambda ≤ (eta / 4) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * K)] at h₂
      have heq : (eta / 4) ^ 2 = eta ^ 2 / 16 := by ring
      rw [heq, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      nlinarith [h₂]
    have hsqrt : Real.sqrt (K * lambda) ≤ eta / 4 :=
      (Real.sqrt_le_sqrt hKlam).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
theorem exists_lambda_ramp_angle_window
    (B : RicciBackground (I := I) (M := Q) D a b)
    (K ell eta : ℝ) (hK : 0 < K) (hell : 0 < ell) (heta : 0 < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda ≤ lambda₀ → ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
        c.IsSolutionOn B.family.metric lambda (Icc a b) →
        c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
        (∀ t ∈ Icc a b, ell ≤ c.length B.family.metric lambda t) →
        (∀ t ∈ Icc a b, ∀ x, c.curvature B.family.metric lambda x t ≤ K) →
        ∀ t ∈ Icc a b, ∀ x, c.angle B.family.metric lambda x t ≤ eta := by
  obtain ⟨lambda₀, hpos, hle₁, hsmall⟩ := exists_lambda_small_angle hell hK heta
  refine ⟨lambda₀, hpos, hle₁, ?_⟩
  intro lambda hlambda hle c hsol hramp hdeg hlen hcurv t ht x
  have hsub : (univ : Set ℝ) ×ˢ ({t} : Set ℝ) ⊆ univ ×ˢ Icc a b :=
    Set.prod_mono subset_rfl (singleton_subset_iff.mpr ht)
  have hsmooth : c.SmoothOn (I := I) {t} :=
    ⟨hsol.smooth.1.mono hsub, hsol.smooth.2.mono hsub⟩
  have hramp' : c.IsRampOn (fun _ => B.family.metric t) lambda {t} := by
    constructor
    · intro z s hs
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact hramp.1 z t ht
    · intro z s hs
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact hramp.2 z t ht
  have hlen' : ell ≤ c.length (fun _ => B.family.metric t) lambda t := hlen t ht
  have hcurv' : ∀ z, c.curvature (fun _ => B.family.metric t) lambda z t ≤ K :=
    fun z => hcurv t ht z
  have hb : c.angle B.family.metric lambda x t ≤
      2 * lambda / ell + 2 * Real.sqrt (K * lambda) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.angle_le_of_curvature_le
      (g := B.family.metric t) (c := c) (lam := lambda) (t := t) (ell := ell) (K := K)
      hlambda hell hK hdeg hsmooth hramp' hlen' hcurv' x
  linarith [hb, hsmall lambda hlambda hle]

end DifferentialGeometry.RicciFlow.Extinction.Families
