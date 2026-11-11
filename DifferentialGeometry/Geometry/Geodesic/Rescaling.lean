module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel
public import DifferentialGeometry.Geometry.Curve.VelocityScaling
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeScaling
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hM : CompleteSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

noncomputable def intrinsicGeodesicWithMetric (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (@dist M m.toDist a b))
    (x : M) (w : TangentSpace I x) (t : ℝ) : M :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  letI : IsRiemannianManifold I M :=
    ⟨fun a b => by
      change edist a b = riemannianEDistOf g a b
      rw [edist_dist, hmetric]⟩
  intrinsicGeodesic g (isMetricNorm_of_smoothRiemannianMetric g) x w t

theorem exists_unit_speed_geodesic (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (@dist M m.toDist a b))
    (x y : M) (hxy : x ≠ y) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      intrinsicGeodesicWithMetric g hmetric x w (@dist M m.toDist x y) = y := by
  classical
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : IsRiemannianManifold I M :=
    ⟨fun a b => by
      change edist a b = riemannianEDistOf g a b
      rw [edist_dist, hmetric]⟩
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hfin : riemannianEDist I x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨v, hv, hlen⟩ :=
    minExp_of_ne_top g hEnorm x y hfin
  have hdlen : (riemannianEDist I x y).toReal = @dist M m.toDist x y := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  rw [hdlen] at hlen
  have hdpos : 0 < @dist M m.toDist x y := dist_pos.mpr hxy
  have hvv : g.inner x v v = (@dist M m.toDist x y) ^ 2 := by
    rw [← hlen, Real.sq_sqrt (gInner_self_nonneg g x v)]
  let w : TangentSpace I x := (@dist M m.toDist x y)⁻¹ • v
  have hw : g.inner x w w = 1 := by
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    field_simp
  have hgeo : intrinsicGeodesic g hEnorm x w (@dist M m.toDist x y) = y := by
    rw [← intrinsicGeodesic_smul g hEnorm x w (@dist M m.toDist x y), smul_smul,
      mul_inv_cancel₀ hdpos.ne', one_smul]
    exact hv
  exact ⟨w, hw, hgeo⟩

omit [I.Boundaryless] hM [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)] in
private theorem chartChristoffel_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    Operator.chartChristoffel (I := I) (scaleMetric c hc g) x₀ i j k y =
      Operator.chartChristoffel (I := I) g x₀ i j k y := by
  classical
  have hc₀ : c ≠ 0 := ne_of_gt hc
  rw [Operator.chartChristoffel_def, Operator.chartChristoffel_def]
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartInvGramMatrix_scaleMetric
    (I := I) c hc g]
  rw [DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartGramOnE_scaleMetric
      (I := I) c hc g x₀ l j,
    DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartGramOnE_scaleMetric
      (I := I) c hc g x₀ l i,
    DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.chartGramOnE_scaleMetric
      (I := I) c hc g x₀ i j]
  rw [DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.partialDeriv_const_mul c hc₀,
    DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.partialDeriv_const_mul c hc₀,
    DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.partialDeriv_const_mul c hc₀]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hc₀]

omit [I.Boundaryless] hM [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)] in
private theorem chartChristoffelContraction_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x₀ : M) (v w y : E) :
    chartChristoffelContraction (I := I) (scaleMetric c hc g) x₀ v w y =
      chartChristoffelContraction (I := I) g x₀ v w y := by
  classical
  unfold chartChristoffelContraction
  simp_rw [chartChristoffel_scaleMetric (I := I) c hc g]

omit [I.Boundaryless] hM [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)] in
private theorem isGeodesic_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} :
    IsGeodesic (I := I) (scaleMetric c hc g) γ ↔ IsGeodesic (I := I) g γ := by
  unfold IsGeodesic HasGeodesicEquationAt
  simp only [chartChristoffelContraction_scaleMetric (I := I) c hc g]

theorem exists_forall_radial_scale_geodesic
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (@dist M m.toDist a b))
    (x y : M) (hxy : x ≠ y) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      ∀ (R : ℝ) (hR : 0 < R),
        letI : MetricSpace M := m.rescale R⁻¹ (inv_pos.mpr hR)
        let gR : SmoothRiemannianMetric I M :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
          Bundle.instIsContinuousRiemannianBundle gR.toContinuousRiemannianMetric
        letI : CompleteSpace M :=
          (MetricSpace.rescale_completeSpace_iff m R⁻¹ (inv_pos.mpr hR)).mpr hM
        letI : IsRiemannianManifold I M := ⟨fun a b => by
          have hn : IsMetricNorm gR := isMetricNorm_of_riemannianBundle gR
          rw [← riemannianEDistOf_eq_riemannianEDist gR hn, edistOf_scale, hmetric,
            Real.sqrt_sq (by positivity)]
          rw [edist_dist]
          change ENNReal.ofReal (R⁻¹ * @dist M m.toDist a b) = _
          exact ENNReal.ofReal_mul (by positivity)⟩
        have hnR : IsMetricNorm (I := I) (M := M) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x (R • w) (dist x y) = y := by
  classical
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hEnorm : IsMetricNorm (I := I) (M := M) g := isMetricNorm_of_riemannianBundle g
  obtain ⟨w, hw, hgeo⟩ := exists_unit_speed_geodesic g hmetric x y hxy
  change intrinsicGeodesic g hEnorm x w (dist x y) = y at hgeo
  let γ : ℝ → M := intrinsicGeodesic g hEnorm x w
  have hγcont : Continuous γ := intrinsicGeodesic_continuous g hEnorm x w
  have hγgeo : IsGeodesic (I := I) g γ := intrinsicGeodesic_isGeodesic g hEnorm x w
  have hγ0 : γ 0 = x := intrinsicGeodesic_zero g hEnorm x w
  have hγv : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (w : E) :=
    intrinsicGeodesic_mfderiv_zero g hEnorm x w
  have hγsmul (R : ℝ) : (fun t => γ (R * t)) = intrinsicGeodesic g hEnorm x (R • w) := by
    funext t
    exact (intrinsicGeo_smul_apply g hEnorm x w R t).symm
  have hγaff (R : ℝ) : IsGeodesic (I := I) g (fun t => γ (R * t)) := by
    rw [hγsmul R]
    exact intrinsicGeodesic_isGeodesic g hEnorm x (R • w)
  refine ⟨w, hw, fun R hR => ?_⟩
  let : MetricSpace M := m.rescale R⁻¹ (inv_pos.mpr hR)
  let gR : SmoothRiemannianMetric I M := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle gR.toContinuousRiemannianMetric
  let : CompleteSpace M := (MetricSpace.rescale_completeSpace_iff m R⁻¹ (inv_pos.mpr hR)).mpr hM
  let : IsRiemannianManifold I M := ⟨fun a b => by
    have hn : IsMetricNorm gR := isMetricNorm_of_riemannianBundle gR
    rw [← riemannianEDistOf_eq_riemannianEDist gR hn, edistOf_scale, hmetric,
      Real.sqrt_sq (by positivity)]
    rw [edist_dist]
    change ENNReal.ofReal (R⁻¹ * @dist M m.toDist a b) = _
    exact ENNReal.ofReal_mul (by positivity)⟩
  have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
  have hγR : IsGeodesic (I := I) gR (fun t => γ (R * t)) := by
    exact (isGeodesic_scaleMetric_iff (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2)).mpr (hγaff R)
  have hderivE : (mfderiv 𝓘(ℝ, ℝ) I (fun t => γ (R * t)) 0 (1 : ℝ) : E) = (R • w : E) := by
    rw [mfderiv_comp_mul_apply_one γ R hR.ne' 0, mul_zero, hγv]
    rfl
  have hEq : intrinsicGeodesic gR hnR x (R • w) = fun t => γ (R * t) := by
    apply isGeodesic_eq_of_initial (I := I) (g := gR)
    · exact intrinsicGeodesic_isGeodesic gR hnR x (R • w)
    · exact hγR
    · exact intrinsicGeodesic_continuous gR hnR x (R • w)
    · exact hγcont.comp (continuous_const.mul continuous_id)
    · rw [intrinsicGeodesic_zero, mul_zero, hγ0]
    · rw [intrinsicGeodesic_mfderiv_zero]
      exact hderivE.symm
  have hEqAt := congrFun hEq (dist x y)
  dsimp only
  rw [hEqAt]
  rw [MetricSpace.rescale_dist]
  have hRdist : R * (R⁻¹ * @dist M m.toDist x y) = @dist M m.toDist x y := by
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [hRdist]
  exact hgeo

end DifferentialGeometry.Geometry
