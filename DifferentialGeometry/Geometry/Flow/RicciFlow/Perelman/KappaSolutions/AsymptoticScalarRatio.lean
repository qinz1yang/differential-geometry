module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Topology.LocalHomeomorphism
public import DifferentialGeometry.Geometry.Curvature.AsymptoticScalarCurvature
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem ascr_distance_scale
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p x : M) :
    (riemannianEDistOf (scaleMetric c hc g) p x).toReal =
      Real.sqrt c * (riemannianEDistOf g p x).toReal := by
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

theorem scalarCurvature_mul_sq_distance_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p x : M) :
    metricScalarAt (I := I) (scaleMetric c hc g) x *
        ((riemannianEDistOf (scaleMetric c hc g) p x).toReal) ^ 2 =
      metricScalarAt (I := I) g x * ((riemannianEDistOf g p x).toReal) ^ 2 := by
  rw [metricScalarAt_scaleMetric (I := I) c hc g x, ascr_distance_scale, mul_pow,
    Real.sq_sqrt hc.le]
  calc
    c⁻¹ * metricScalarAt (I := I) g x *
        (c * ((riemannianEDistOf g p x).toReal) ^ 2) =
      (c⁻¹ * c) * (metricScalarAt (I := I) g x *
        ((riemannianEDistOf g p x).toReal) ^ 2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

theorem scalarCurvatureDistanceTail_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) (rho : ℝ) :
    scalarCurvatureDistanceTail (scaleMetric c hc g) p (Real.sqrt c * rho) =
      scalarCurvatureDistanceTail g p rho := by
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  unfold scalarCurvatureDistanceTail
  simp_rw [scalarCurvature_mul_sq_distance_scaleMetric,
    ascr_distance_scale, mul_le_mul_iff_right₀ hsqrt]

theorem asymptoticScalarCurvatureRatio_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) :
    asymptoticScalarCurvatureRatio (scaleMetric c hc g) p =
      asymptoticScalarCurvatureRatio g p := by
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  apply le_antisymm
  · refine le_iInf fun rho => le_iInf fun hrho => ?_
    calc
      asymptoticScalarCurvatureRatio (scaleMetric c hc g) p ≤
          scalarCurvatureDistanceTail (scaleMetric c hc g) p (Real.sqrt c * rho) :=
        asymptoticScalarCurvatureRatio_le_tail _ _ (mul_pos hsqrt hrho)
      _ = scalarCurvatureDistanceTail g p rho :=
        scalarCurvatureDistanceTail_scaleMetric g c hc p rho
  · refine le_iInf fun rho => le_iInf fun hrho => ?_
    calc
      asymptoticScalarCurvatureRatio g p ≤
          scalarCurvatureDistanceTail g p (rho / Real.sqrt c) :=
        asymptoticScalarCurvatureRatio_le_tail _ _ (div_pos hrho hsqrt)
      _ = scalarCurvatureDistanceTail (scaleMetric c hc g) p
          (Real.sqrt c * (rho / Real.sqrt c)) :=
        (scalarCurvatureDistanceTail_scaleMetric g c hc p _).symm
      _ = scalarCurvatureDistanceTail (scaleMetric c hc g) p rho := by
        rw [mul_div_cancel₀ rho hsqrt.ne']

theorem asymptoticScalarCurvatureRatio_eq_top_iff
    (g : SmoothRiemannianMetric I M) (p : M) :
    asymptoticScalarCurvatureRatio g p = ⊤ ↔
      ∀ A D : ℝ, 0 < A → 0 < D → ∃ x : M,
        D ≤ (riemannianEDistOf g p x).toReal ∧
          A < metricScalarAt (I := I) g x *
            ((riemannianEDistOf g p x).toReal) ^ 2 := by
  constructor
  · intro htop A D hA hD
    have htail : scalarCurvatureDistanceTail g p D = ⊤ := by
      apply top_unique
      rw [← htop]
      exact asymptoticScalarCurvatureRatio_le_tail g p hD
    have hlt : ENNReal.ofReal A < scalarCurvatureDistanceTail g p D := by
      rw [htail]
      exact ENNReal.ofReal_lt_top
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hxD, hxA⟩ := lt_iSup_iff.mp hx
    exact ⟨x, hxD, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hA.le).mp hxA⟩
  · intro hfar
    simp only [asymptoticScalarCurvatureRatio, iInf_eq_top]
    intro D hD
    apply iSup_eq_top.mpr
    intro b hb
    obtain ⟨x, hxD, hxA⟩ := hfar (b.toReal + 1) D (by positivity) hD
    have hbA : b < ENNReal.ofReal (b.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
        (by linarith)
    have hAx : ENNReal.ofReal (b.toReal + 1) <
        ENNReal.ofReal (metricScalarAt (I := I) g x *
          ((riemannianEDistOf g p x).toReal) ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hxA
    refine ⟨x, ?_⟩
    exact lt_iSup_iff.mpr ⟨hxD, hbA.trans hAx⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
