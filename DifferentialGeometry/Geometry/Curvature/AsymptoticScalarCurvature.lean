module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle _root_.Manifold Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def scalarCurvatureDistanceTail (g : SmoothRiemannianMetric I M) (p : M)
    (rho : ℝ) : ℝ≥0∞ :=
  ⨆ (x : M) (_ : rho ≤ (riemannianEDistOf g p x).toReal),
    ENNReal.ofReal (metricScalarAt (I := I) g x *
      ((riemannianEDistOf g p x).toReal) ^ 2)

def asymptoticScalarCurvatureRatio (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  ⨅ (rho : ℝ) (_ : 0 < rho), scalarCurvatureDistanceTail g p rho

theorem asymptoticScalarCurvatureRatio_le_tail
    (g : SmoothRiemannianMetric I M) (p : M) {rho : ℝ} (hrho : 0 < rho) :
    asymptoticScalarCurvatureRatio g p ≤ scalarCurvatureDistanceTail g p rho :=
  iInf_le_of_le rho (iInf_le _ hrho)

section Basepoint

variable [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem ascr_real_distance_triangle
    (g : SmoothRiemannianMetric I M) (p q x : M) :
    (riemannianEDistOf g p x).toReal ≤
      (riemannianEDistOf g p q).toReal + (riemannianEDistOf g q x).toReal :=
  riemannianEDistOf_toReal_triangle g p q x
    (riemannianEDistOf_ne_top (I := I) g p q)
    (riemannianEDistOf_ne_top (I := I) g q x)

theorem asymptoticScalarCurvatureRatio_basepoint_le_mul
    (g : SmoothRiemannianMetric I M)
    (hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) g x)
    (p q : M) (delta : ℝ) (hdelta : 0 < delta) :
    asymptoticScalarCurvatureRatio g q ≤
      ENNReal.ofReal ((1 + delta) ^ 2) * asymptoticScalarCurvatureRatio g p := by
  let k : ℝ≥0∞ := ENNReal.ofReal ((1 + delta) ^ 2)
  have hk0 : k ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hktop : k ≠ ⊤ := ENNReal.ofReal_ne_top
  let d : ℝ := (riemannianEDistOf g q p).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hddelta : 0 ≤ d / delta := div_nonneg hd hdelta.le
  calc
    asymptoticScalarCurvatureRatio g q ≤
        ⨅ (rho : ℝ) (_ : 0 < rho), k * scalarCurvatureDistanceTail g p rho := by
      refine le_iInf fun rho => le_iInf fun hrho => ?_
      calc
        asymptoticScalarCurvatureRatio g q ≤
            scalarCurvatureDistanceTail g q (rho + d + d / delta + 1) :=
          asymptoticScalarCurvatureRatio_le_tail _ _ (by linarith)
        _ ≤ k * scalarCurvatureDistanceTail g p rho := by
          refine iSup_le fun x => iSup_le fun hx => ?_
          have htriangle := ascr_real_distance_triangle g q p x
          change (riemannianEDistOf g q x).toReal ≤
            d + (riemannianEDistOf g p x).toReal at htriangle
          have hxp : rho ≤ (riemannianEDistOf g p x).toReal := by linarith
          have hdsmall : d / delta ≤ (riemannianEDistOf g p x).toReal := by linarith
          have hdmul : d ≤ delta * (riemannianEDistOf g p x).toReal := by
            simpa only [mul_comm] using (div_le_iff₀ hdelta).mp hdsmall
          have hdist : (riemannianEDistOf g q x).toReal ≤
              (1 + delta) * (riemannianEDistOf g p x).toReal := by nlinarith
          have hsquare : ((riemannianEDistOf g q x).toReal) ^ 2 ≤
              ((1 + delta) * (riemannianEDistOf g p x).toReal) ^ 2 :=
            (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hdist
          have hproduct : metricScalarAt (I := I) g x *
              ((riemannianEDistOf g q x).toReal) ^ 2 ≤
              (1 + delta) ^ 2 * (metricScalarAt (I := I) g x *
                ((riemannianEDistOf g p x).toReal) ^ 2) := by
            calc
              _ ≤ metricScalarAt (I := I) g x *
                  ((1 + delta) * (riemannianEDistOf g p x).toReal) ^ 2 :=
                mul_le_mul_of_nonneg_left hsquare (hscalar x)
              _ = _ := by ring
          calc
            _ ≤ ENNReal.ofReal ((1 + delta) ^ 2 *
                (metricScalarAt (I := I) g x *
                  ((riemannianEDistOf g p x).toReal) ^ 2)) :=
              ENNReal.ofReal_le_ofReal hproduct
            _ = k * ENNReal.ofReal (metricScalarAt (I := I) g x *
                ((riemannianEDistOf g p x).toReal) ^ 2) :=
              ENNReal.ofReal_mul (sq_nonneg _)
            _ ≤ k * scalarCurvatureDistanceTail g p rho := by
              have htail : ENNReal.ofReal (metricScalarAt (I := I) g x *
                  ((riemannianEDistOf g p x).toReal) ^ 2) ≤
                  scalarCurvatureDistanceTail g p rho := by
                unfold scalarCurvatureDistanceTail
                exact le_iSup₂ (f := fun (y : M)
                  (_ : rho ≤ (riemannianEDistOf g p y).toReal) =>
                    ENNReal.ofReal (metricScalarAt (I := I) g y *
                      ((riemannianEDistOf g p y).toReal) ^ 2)) x hxp
              exact mul_le_mul_right htail k
    _ = k * asymptoticScalarCurvatureRatio g p := by
      simp only [asymptoticScalarCurvatureRatio, ENNReal.mul_iInf_of_ne hk0 hktop]

private theorem ascr_basepoint_le
    (g : SmoothRiemannianMetric I M)
    (hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) g x) (p q : M) :
    asymptoticScalarCurvatureRatio g q ≤ asymptoticScalarCurvatureRatio g p := by
  by_cases hp : asymptoticScalarCurvatureRatio g p = ⊤
  · rw [hp]
    exact le_top
  · let b : ℝ := (asymptoticScalarCurvatureRatio g p).toReal
    have hcontinuous : Continuous (fun delta : ℝ =>
        ENNReal.ofReal ((1 + delta) ^ 2 * b)) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_const.add continuous_id).pow 2).mul continuous_const)
    have hlim : Tendsto (fun delta : ℝ => ENNReal.ofReal ((1 + delta) ^ 2 * b))
        (𝓝[>] (0 : ℝ)) (𝓝 (asymptoticScalarCurvatureRatio g p)) := by
      have hwithin : Tendsto (fun delta : ℝ => ENNReal.ofReal ((1 + delta) ^ 2 * b))
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal ((1 + (0 : ℝ)) ^ 2 * b))) :=
        (hcontinuous.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [add_zero, one_pow, one_mul, b, ENNReal.ofReal_toReal hp] using
        hwithin
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with delta (hdelta : 0 < delta)
    have h := asymptoticScalarCurvatureRatio_basepoint_le_mul g hscalar p q delta hdelta
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hp]
    exact h

theorem asymptoticScalarCurvatureRatio_basepoint_eq
    (g : SmoothRiemannianMetric I M)
    (hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) g x) (p q : M) :
    asymptoticScalarCurvatureRatio g p = asymptoticScalarCurvatureRatio g q :=
  le_antisymm (ascr_basepoint_le g hscalar q p) (ascr_basepoint_le g hscalar p q)

end Basepoint

theorem exists_scalar_distance_tail_bound_of_ascr_ne_top
    (g : SmoothRiemannianMetric I M) (p : M)
    (hfinite : asymptoticScalarCurvatureRatio g p ≠ ⊤) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ x : M,
      rho ≤ (riemannianEDistOf g p x).toReal →
        metricScalarAt (I := I) g x * ((riemannianEDistOf g p x).toReal) ^ 2 ≤
          (asymptoticScalarCurvatureRatio g p).toReal + 1 := by
  let A : ℝ := (asymptoticScalarCurvatureRatio g p).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hlt : asymptoticScalarCurvatureRatio g p < ENNReal.ofReal (A + 1) := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hA).mpr (by linarith)
  obtain ⟨rho, hrho⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hrhopos, htail⟩ := iInf_lt_iff.mp hrho
  refine ⟨rho, hrhopos, ?_⟩
  intro x hx
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A + 1)).mp
  have hpoint : ENNReal.ofReal (metricScalarAt (I := I) g x *
      ((riemannianEDistOf g p x).toReal) ^ 2) ≤ scalarCurvatureDistanceTail g p rho := by
    unfold scalarCurvatureDistanceTail
    exact le_iSup₂ (f := fun (y : M)
      (_ : rho ≤ (riemannianEDistOf g p y).toReal) =>
        ENNReal.ofReal (metricScalarAt (I := I) g y *
          ((riemannianEDistOf g p y).toReal) ^ 2)) x hx
  exact hpoint.trans htail.le

theorem scalar_le_of_scalar_distance_tail_bound
    (g : SmoothRiemannianMetric I M) (p : M)
    {rho B eps : ℝ} (hrho : 0 < rho) (hB : 0 ≤ B) (heps : 0 < eps)
    (hbound : ∀ x : M, rho ≤ (riemannianEDistOf g p x).toReal →
      metricScalarAt (I := I) g x * ((riemannianEDistOf g p x).toReal) ^ 2 ≤ B)
    (x : M)
    (hx : rho + Real.sqrt (B / eps) + 1 ≤ (riemannianEDistOf g p x).toReal) :
    metricScalarAt (I := I) g x ≤ eps := by
  let d : ℝ := (riemannianEDistOf g p x).toReal
  have hsqrt : 0 ≤ Real.sqrt (B / eps) := Real.sqrt_nonneg _
  have hd : 0 < d := by dsimp only [d]; linarith
  have hrhod : rho ≤ d := by dsimp only [d]; linarith
  have hsqrtd : Real.sqrt (B / eps) ≤ d := by dsimp only [d]; linarith
  have hsquare : B / eps ≤ d ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hB heps.le)]
    exact (sq_le_sq₀ hsqrt hd.le).mpr hsqrtd
  have hBupper : B ≤ eps * d ^ 2 := by
    have h := (div_le_iff₀ heps).mp hsquare
    simpa only [mul_comm] using h
  have hscalar := hbound x hrhod
  change metricScalarAt (I := I) g x * d ^ 2 ≤ B at hscalar
  have hsqpos : 0 < d ^ 2 := sq_pos_of_pos hd
  exact (mul_le_mul_iff_left₀ hsqpos).mp (hscalar.trans hBupper)

theorem scalar_decay_of_ascr_ne_top
    (g : SmoothRiemannianMetric I M) (p : M)
    (hfinite : asymptoticScalarCurvatureRatio g p ≠ ⊤) :
    ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf g p x).toReal →
        metricScalarAt (I := I) g x ≤ eps := by
  obtain ⟨rho, hrho, hbound⟩ := exists_scalar_distance_tail_bound_of_ascr_ne_top g p hfinite
  intro eps heps
  let B : ℝ := (asymptoticScalarCurvatureRatio g p).toReal + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨rho + Real.sqrt (B / eps) + 1, by positivity, ?_⟩
  intro x hx
  exact scalar_le_of_scalar_distance_tail_bound g p hrho hB heps hbound x hx

end DifferentialGeometry.Geometry.Curvature

end
