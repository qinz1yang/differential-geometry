module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
public import DifferentialGeometry.Analysis.Integration.LipschitzIntegralBound

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.CurveShortening

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [CompleteSpace E] in
theorem angle_le_of_curvature_le {g : SmoothRiemannianMetric I Q} {c : ProductCurve Q}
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
      simpa [ProductCurve.arcLength] using h
    have hneg := neg_le_abs
      (c.angle (fun _ => g) lam y t - c.angle (fun _ => g) lam x t)
    linarith
  have hmass : (∫ z in x..(x + 1),
      c.angle (fun _ => g) lam z t * c.speed (fun _ => g) lam z t) = lam := by
    have hshift := (c.angle_mul_speed_periodic (fun _ => g) lam hsm t ht).intervalIntegral_add_eq x 0
    rw [zero_add] at hshift
    have hbase := productCurve_integral_angle_of_smoothOn c (fun _ => g) lam hlam hsm ht
    rw [ProductCurve.integral, hdeg, Int.cast_one, one_mul] at hbase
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

end DifferentialGeometry.Geometry.CurveShortening

end
