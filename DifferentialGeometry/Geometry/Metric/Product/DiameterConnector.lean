import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Curve.Reparametrization
import DifferentialGeometry.Geometry.Curve.VelocityScaling
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.PathLength
import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Completeness

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private theorem mfderiv_line_one (a b t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + s * b) t 1 = b := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (fun s : ℝ => a + s * b) t) 1 = b
  have hfun : (fun s : ℝ => a + s * b) = fun s : ℝ => (fun y : ℝ => y * b) s + a := by
    funext s
    ring
  rw [hfun, fderiv_add_const, fderiv_mul_const differentiableAt_id]
  simp

private theorem flatModelMetric_inner_real (s a c : ℝ) :
    (flatModelMetric ℝ).inner s a c = a * c := by
  change inner ℝ a c = a * c
  rw [RCLike.inner_apply]
  simp
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem exists_path_length_le_sqrt_diameter_sq_add_sq
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x y : M) {D : ℝ} (hD : (riemannianEDistOf g x y).toReal ≤ D) (z w : ℝ) :
    ∃ γ : ℝ → M × ℝ, ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ ∧
      γ 0 = (x, z) ∧ γ 1 = (y, w) ∧
      (∀ t : ℝ, (γ t).2 = z + t * (w - z)) ∧
      metricPathELength (g.prod (flatModelMetric ℝ)) γ 0 1 ≤
        ENNReal.ofReal (Real.sqrt (D ^ 2 + (w - z) ^ 2)) := by
  classical
  let δ := w - z
  let line : ℝ → ℝ := fun t => z + t * δ
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ line :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hline_deriv (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) line t 1 = δ := by
    simpa only [line, δ] using mfderiv_line_one z δ t
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) :=
    fun x => Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  let : MetricSpace M := Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I)
  let : IsRiemannianManifold I M := ⟨fun a b => by
    rw [edist_dist, Geometry.Riemannian.HopfRinow.riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal (Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I) a b)⟩
  have hEnorm : Geometry.Riemannian.IsMetricNorm (I := I) g :=
    Geometry.Riemannian.isMetricNorm_of_riemannianBundle g
  by_cases hxy : x = y
  · subst hxy
    let γ : ℝ → M × ℝ := fun t => (x, line t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ :=
      contMDiff_const.prodMk hline
    have hγ0 : γ 0 = (x, z) := by simp [γ, line]
    have hγ1 : γ 1 = (x, w) := by
      apply Prod.ext
      · rfl
      · simp only [γ, line, δ]
        ring
    have haxial (t : ℝ) : (γ t).2 = z + t * (w - z) := rfl
    have hspeed (t : ℝ) :
        (g.prod (flatModelMetric ℝ)).inner (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1) = δ ^ 2 := by
      have hconst : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) t :=
        mdifferentiableAt_const
      have hdprod := mfderiv_prodMk hconst
        (hline.mdifferentiableAt (x := t) (by decide))
      have hdvalue := congrArg
        (fun D : ℝ →L[ℝ] (E × ℝ) => D 1) hdprod
      change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1 =
        (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) t 1,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) line t 1) at hdvalue
      rw [SmoothRiemannianMetric.prod_inner, hdvalue]
      rw [show (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) t 1 : E) = 0 by simp]
      simp only [map_zero, zero_add]
      rw [hline_deriv, flatModelMetric_inner_real]
      ring
    have hlen : metricPathELength (g.prod (flatModelMetric ℝ)) γ 0 1 =
        ENNReal.ofReal (Real.sqrt (δ ^ 2)) := by
      rw [metricPathELength_eq]
      simp only [hspeed]
      rw [setLIntegral_const, Real.volume_Ioo]
      norm_num
    refine ⟨γ, hγ, hγ0, hγ1, haxial, ?_⟩
    rw [hlen]
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    have hDnonneg : 0 ≤ D := by
      simpa only [riemannianEDistOf_self, ENNReal.toReal_zero] using hD
    nlinarith [sq_nonneg D]
  · obtain ⟨γ₀, L, hLpos, hγ₀0, hγ₀L, hγ₀smooth, -, hunit, -, hdist⟩ :=
      Geometry.Riemannian.Exponential.exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne
        (I := I) g hEnorm x y hxy
    have hdistOf : riemannianEDistOf g x y = ENNReal.ofReal L := by
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
      exact hdist
    have hLdist : L = (riemannianEDistOf g x y).toReal := by
      rw [hdistOf, ENNReal.toReal_ofReal hLpos.le]
    have hLleD : L ≤ D := by
      rw [hLdist]
      exact hD
    let c : ℝ → M := fun t => γ₀ (L * t)
    let γ : ℝ → M × ℝ := fun t => (c t, line t)
    have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c := by
      exact hγ₀smooth.comp ((contDiff_const.mul contDiff_id).contMDiff)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ := hc.prodMk hline
    have hγ0 : γ 0 = (x, z) := by
      simp only [γ, c, mul_zero, hγ₀0, line, zero_mul, add_zero]
    have hγ1 : γ 1 = (y, w) := by
      apply Prod.ext
      · simpa only [γ, c, mul_one] using hγ₀L
      · simp only [γ, line, δ]
        ring
    have haxial (t : ℝ) : (γ t).2 = z + t * (w - z) := rfl
    have hc_deriv (t : ℝ) :
        (mfderiv 𝓘(ℝ, ℝ) I c t 1 : E) =
          L • (mfderiv 𝓘(ℝ, ℝ) I γ₀ (L * t) 1 : E) := by
      exact DifferentialGeometry.Geometry.mfderiv_comp_mul_apply_one γ₀ L hLpos.ne' t
    have hc_speed (t : ℝ) :
        g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) = L ^ 2 := by
      rw [hc_deriv, SmoothRiemannianMetric.metric_inner_smul_self]
      change L ^ 2 * g.inner (γ₀ (L * t))
        (mfderiv 𝓘(ℝ, ℝ) I γ₀ (L * t) 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ₀ (L * t) 1) = L ^ 2
      have hunit_c (s : ℝ) :
          g.inner (γ₀ (L * s)) (mfderiv 𝓘(ℝ, ℝ) I γ₀ (L * s) 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ₀ (L * s) 1) = 1 := hunit (L * s)
      rw [hunit_c t]
      ring
    have hspeed (t : ℝ) :
        (g.prod (flatModelMetric ℝ)).inner (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1) = L ^ 2 + δ ^ 2 := by
      have hdprod := mfderiv_prodMk
        (hc.mdifferentiableAt (x := t) (by decide))
        (hline.mdifferentiableAt (x := t) (by decide))
      have hdvalue := congrArg
        (fun D : ℝ →L[ℝ] (E × ℝ) => D 1) hdprod
      change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1 =
        (mfderiv 𝓘(ℝ, ℝ) I c t 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) line t 1) at hdvalue
      rw [SmoothRiemannianMetric.prod_inner, hdvalue]
      rw [hc_speed, hline_deriv, flatModelMetric_inner_real]
      ring
    have hlen_le : metricPathELength (g.prod (flatModelMetric ℝ)) γ 0 1 ≤
        ENNReal.ofReal (Real.sqrt (D ^ 2 + δ ^ 2)) := by
      rw [metricPathELength_eq]
      calc
        (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
            ((g.prod (flatModelMetric ℝ)).inner (γ t)
              (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1)
              (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t 1))))
            ≤ ∫⁻ _t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (D ^ 2 + δ ^ 2)) := by
              apply setLIntegral_mono' measurableSet_Ioo
              intro t _
              rw [hspeed]
              apply ENNReal.ofReal_le_ofReal
              apply Real.sqrt_le_sqrt
              nlinarith [hLleD, hLpos.le]
        _ = ENNReal.ofReal (Real.sqrt (D ^ 2 + δ ^ 2)) := by
              rw [setLIntegral_const, Real.volume_Ioo]
              norm_num
    refine ⟨γ, hγ, hγ0, hγ1, haxial, ?_⟩
    simpa only [δ] using hlen_le

end DifferentialGeometry.Geometry.Metric
