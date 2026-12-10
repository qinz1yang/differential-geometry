module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.SmoothTimeTest
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeakFormIntegration
public import DifferentialGeometry.Analysis.Integration.Lp.Pairing
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakEvolution
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Steklov
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Energy
import all DifferentialGeometry.Analysis.Parabolic.Dirichlet.FormMeasurability
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

section WeakFormIntegrationBody

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev WeakEquationTimeTest.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

omit [T2Space M] [CompactSpace M] in
private theorem traceTimeDerivMetric_continuous
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) :
    Continuous (fun x : M => Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x) := by
  have hj : ContinuousOn
      (fun p : ℝ × M => Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric p.1 p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
    apply Integration.Measure.Family.continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (g := G.metric) D.regular_isOpen
    intro α i j
    exact hG.chartGramMatrix_contDiffOn (Set.Subset.rfl) α i j
  simpa only [Function.comp_def] using hj.comp_continuous
    (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, Set.mem_univ x⟩)

private theorem dirichletMassVariationTest_memLp
    {q : SmoothRiemannianMetric (WeakEquationTimeTest.halfSpaceModel n) M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (v : SmoothScalarDirichlet q) :
    MemLp (fun x => (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x * v.toFun x)
      2 (riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q) := by
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q
  exact (((traceTimeDerivMetric_continuous hG ht).const_mul (1 / 2 : ℝ)).mul
    v.smooth.continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dirichletMassVariationCompl_apply_eq_integral
    {q : SmoothRiemannianMetric (WeakEquationTimeTest.halfSpaceModel n) M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (B : ℝ)
    (htrace : ∀ x : M, |Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x| ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (WeakEquationTimeTest.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ (G.metric t).inner x w w ∧
        (G.metric t).inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t) ≤
      Cv • riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
        u (smoothToH1ComplDirichlet q v) =
      ∫ x, (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x *
        (H1ComplDirichletToLp q u x * v.toFun x)
        ∂(riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t)) := by
  let F := (dirichletMassVariationTest_memLp hG ht v).toLp
    (fun x => (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x * v.toFun x)
  have hac : riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t) ≪
      riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q :=
    Measure.absolutelyContinuous_of_le_smul hvol
  have hF : (F : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t)]
      fun x => (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x * v.toFun x :=
    hac.ae_eq (MemLp.coeFn_toLp (dirichletMassVariationTest_memLp hG ht v))
  have heq : ∀ w : H1ComplDirichlet q,
      dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
          w (smoothToH1ComplDirichlet q v) =
        dirichletMassLp (G.metric t) Cv hCvtop hvol (H1ComplDirichletToLp q w) F := by
    intro w
    refine UniformSpace.Completion.induction_on (α := SmoothScalarDirichlet q) w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w
    change dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
        (smoothToH1ComplDirichlet q w) (smoothToH1ComplDirichlet q v) =
      dirichletMassLp (G.metric t) Cv hCvtop hvol
        (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q w)) F
    rw [dirichletMassVariationCompl_apply_smooth, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      dirichletMassLp_apply_eq_integral]
    have hw : (smoothToLpDirichlet q w : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q] w.toFun :=
      MemLp.coeFn_toLp w.memLp_two
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hw, hF] with x hwx hFx
    rw [hwx, hFx]
    ring
  rw [heq u, dirichletMassLp_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  rw [hx]
  ring

theorem IsWeakEvolutionSolution.exists_timeH1_integral
    {q : SmoothRiemannianMetric (WeakEquationTimeTest.halfSpaceModel n) M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮WeakEquationTimeTest.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (WeakEquationTimeTest.halfSpaceModel n) : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (v : SmoothScalarDirichlet q) :
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ x, f₀ x * v.toFun x
        ∂(riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric 0)) ∧
      (fun t => ∫ x, H1ComplDirichletToLp q (u t) x * v.toFun x
        ∂(riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t))) =ᵐ[
          timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ x, (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := WeakEquationTimeTest.halfSpaceModel n) G.metric t x *
          (H1ComplDirichletToLp q (u t) x * v.toFun x)
          ∂(riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t))) +
        ∫ x, H1ComplDirichletToLp q (u t) x *
          (ΔGWithBoundary (I := WeakEquationTimeTest.halfSpaceModel n) (G.metric t) v.smooth v.interior_support x -
            tangentSectionAction (I := WeakEquationTimeTest.halfSpaceModel n) (X t) v.toFun x -
            divergence (I := WeakEquationTimeTest.halfSpaceModel n)
              (leviCivitaConnection (I := WeakEquationTimeTest.halfSpaceModel n) (G.metric t)) (X t) x *
                v.toFun x - a t * v.toFun x)
          ∂(riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t)) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, hsol⟩ := hu
  obtain ⟨w, hwinit, hwmass, hwderiv⟩ := hsol (smoothToH1ComplDirichlet q v)
  have hv : (smoothToLpDirichlet q v : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Ico (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hwinit, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      dirichletMassLp_apply_eq_integral]
    have hac : riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric 0) ≪
        riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q :=
      Measure.absolutelyContinuous_of_le_smul (hvol 0 ⟨le_rfl, hT⟩)
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hv] with x hx
    rw [hx]
  · filter_upwards [hwmass, hmem] with t ht htc
    rw [dirichletMassComplOnIcc, dite_eq_left ⟨htc.1, htc.2.le⟩,
      dirichletMassCompl_apply_eq_integral,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet] at ht
    refine Eq.trans ?_ ht
    have hac : riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) (G.metric t) ≪
        riemannianVolumeMeasure (I := WeakEquationTimeTest.halfSpaceModel n) (M := M) q :=
      Measure.absolutelyContinuous_of_le_smul (hvol t ⟨htc.1, htc.2.le⟩)
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hv] with x hx
    rw [hx]
  · filter_upwards [hwderiv, hmem] with t ht htc
    rw [ht, dirichletMassVariationComplOnIco, dite_eq_left htc,
      dirichletMassVariationCompl_apply_eq_integral,
      dirichletWeakFormComplOnIco, dite_eq_left htc,
      dirichletWeakFormCompl_apply_eq_integral_adjoint]

theorem dirichletMassVariationCompl_apply_eq_integral_volumeDensity
    {q : SmoothRiemannianMetric (WeakEquationTimeTest.halfSpaceModel n) M}
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (B : ℝ)
    (htrace : ∀ x : M, |Integration.Measure.Family.traceTimeDerivMetric (I := (WeakEquationTimeTest.halfSpaceModel n)) G.metric t x| ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (WeakEquationTimeTest.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ (G.metric t).inner x w w ∧
        (G.metric t).inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) (G.metric t) ≤
      Cv • riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) q)
    (u v : H1ComplDirichlet q) :
    dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol u v =
      ∫ x, H1ComplDirichletToLp q u x *
        (Integration.Measure.riemannianVolumeDensity q (G.metric t) x * ((1 / 2) *
          Integration.Measure.Family.traceTimeDerivMetric (I := (WeakEquationTimeTest.halfSpaceModel n)) G.metric t x)) * H1ComplDirichletToLp q v x
        ∂(riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) q) := by
  have htracej := Integration.Measure.Family.continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen (fun α i j => hG.chartGramMatrix_contDiffOn Subset.rfl α i j)
  have htracec : Continuous (fun x : M => Integration.Measure.Family.traceTimeDerivMetric (I := (WeakEquationTimeTest.halfSpaceModel n)) G.metric t x) := by
    simpa only [Function.comp_def] using htracej.comp_continuous
      (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  let c : M → ℝ := fun x => Integration.Measure.riemannianVolumeDensity q (G.metric t) x *
    ((1 / 2) * Integration.Measure.Family.traceTimeDerivMetric (I := (WeakEquationTimeTest.halfSpaceModel n)) G.metric t x)
  have hc : MemLp c ∞ (riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) q) :=
    ((Integration.Measure.riemannianVolumeDensitySmoothMap q (G.metric t)).contMDiff.continuous.mul
      ((continuous_const (y := (1 / 2 : ℝ))).mul htracec)).memLp_top_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) q)
  refine (denseRange_smoothToH1ComplDirichlet q).induction_on v
    (isClosed_eq (dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol u).continuous
      ((continuous_integral_weight_mul_lp c hc (H1ComplDirichletToLp q u)).comp
        (H1ComplDirichletToLp q).continuous)) ?_
  intro v₀
  rw [dirichletMassVariationCompl_apply_eq_integral,
    Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (G.metric t),
    H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  apply integral_congr_ae
  have hv₀ : (smoothToLpDirichlet q v₀ : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := (WeakEquationTimeTest.halfSpaceModel n)) (M := M) q] v₀.toFun := MemLp.coeFn_toLp v₀.memLp_two
  filter_upwards [hv₀] with x hx
  rw [hx, smul_eq_mul]
  ring

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end

end WeakFormIntegrationBody

section TimeH1IntegrationByPartsBody

open MeasureTheory Set
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {T : ℝ}

theorem integration_by_parts (u v : timeH1 X T) (hT : 0 ≤ T) :
    inner ℝ (u.toFun T) (v.toFun T) - inner ℝ (u.toFun 0) (v.toFun 0) =
      inner ℝ u.toFunL2 v.deriv + inner ℝ v.toFunL2 u.deriv := by
  have hu := u.norm_sq_sub_norm_sq_eq_two_inner hT
  have hv := v.norm_sq_sub_norm_sq_eq_two_inner hT
  have huv := (u + v).norm_sq_sub_norm_sq_eq_two_inner hT
  have hadd : (u + v).toFunL2 = u.toFunL2 + v.toFunL2 :=
    (toTimeL2 X T).map_add u v
  rw [toFun_add u v ⟨hT, le_rfl⟩, toFun_add u v ⟨le_rfl, hT⟩,
    hadd, timeH1.deriv_add] at huv
  simp only [norm_add_sq_real, inner_add_left, inner_add_right] at huv
  linarith

theorem integration_by_parts_integral (u v : timeH1 X T) (hT : 0 ≤ T) :
    inner ℝ (u.toFun T) (v.toFun T) - inner ℝ (u.toFun 0) (v.toFun 0) =
      (∫ t, inner ℝ (u.toFun t) (v.deriv t) ∂timeMeasure T) +
        ∫ t, inner ℝ (v.toFun t) (u.deriv t) ∂timeMeasure T := by
  rw [u.integration_by_parts v hT, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hu : (u.toFunL2 : ℝ → X) =ᵐ[timeMeasure T] u.toFun :=
    TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
  have hv : (v.toFunL2 : ℝ → X) =ᵐ[timeMeasure T] v.toFun :=
    TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht]

theorem integral_mul_deriv_add_deriv_mul
    (u : timeH1 ℝ T) (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc (0 : ℝ) T)) :
    u.toFun T * η T - u.toFun 0 * η 0 =
      (∫ t, u.toFun t * _root_.deriv η t ∂timeMeasure T) +
        ∫ t, η t * u.deriv t ∂timeMeasure T := by
  let v := ofContDiffOn hT η hη
  have hv : EqOn v.toFun η (Icc (0 : ℝ) T) := toFun_ofContDiffOn hT η hη
  have h := u.integration_by_parts_integral v hT
  rw [hv ⟨hT, le_rfl⟩, hv ⟨le_rfl, hT⟩] at h
  simp only [Real.inner_apply] at h
  rw [h]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [deriv_ofContDiffOn hT η hη] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hv ht]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

end TimeH1IntegrationByPartsBody

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

theorem IsWeakEvolutionSolution.integral_timeH1_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u) :
    ∃ Cg : ℝ, ∃ Cv : ℝ≥0∞,
      ∃ hCg : 1 ≤ Cg,
      ∃ hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
        ∀ v : TangentSpace I_hs x,
          Cg⁻¹ * q.inner x v v ≤ (G.metric t).inner x v v ∧
            (G.metric t).inner x v v ≤ Cg * q.inner x v v,
      ∃ hCv0 : Cv ≠ 0, ∃ hCvtop : Cv ≠ ⊤,
      ∃ hvol : ∀ t ∈ Icc (0 : ℝ) T,
        riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≤
          Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q,
      ∀ v : timeH1 (H1ComplDirichlet q) T, v.toFun T = 0 →
        (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
          t (u t) (v.deriv t) ∂timeMeasure T) +
        (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
            hCg hequiv Cv hCv0 hCvtop hvol t (u t) (v.toFun t) +
          dirichletWeakFormComplOnIco G.metric X a Bx hX
            hCg hequiv Cv hCv0 hCvtop hvol t (u t) (v.toFun t) ∂timeMeasure T) =
        -dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
          f₀ (H1ComplDirichletToLp q v.initial) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, w, hwi, hwm, hwd⟩ :=
    hu.exists_mass_timeH1 hXcont hacont
  refine ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, ?_⟩
  intro v hv
  have h := w.integration_by_parts_integral v hT
  rw [hv, inner_zero_right, zero_sub, w.toFun_zero, v.toFun_zero, hwi,
    InnerProductSpace.toDual_symm_apply] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hwm] with t ht
    rw [← ht]
    exact InnerProductSpace.toDual_symm_apply.symm
  · apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl

theorem IsWeakEvolutionSolution.integral_timeH1_test_eq_integral
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (w : timeH1 (H1ComplDirichlet q) T) (v : ℝ → SmoothScalarDirichlet q)
    (v' : ℝ → M → ℝ)
    (hwv : ∀ᵐ t ∂timeMeasure T,
      H1ComplDirichletToLp q (w.toFun t) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q] (v t).toFun)
    (hwd : ∀ᵐ t ∂timeMeasure T,
      H1ComplDirichletToLp q (w.deriv t) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q] v' t)
    (hwi : H1ComplDirichletToLp q w.initial =ᵐ[
      riemannianVolumeMeasure (I := I_hs) (M := M) q] (v 0).toFun)
    (hwT : w.toFun T = 0) :
    (∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * v' t x
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) +
    (∫ t, (∫ x, (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x *
        (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
      ∫ x, H1ComplDirichletToLp q (u t) x *
        (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
          tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
          divergence (I := I_hs) (leviCivitaConnection (I := I_hs) (G.metric t))
            (X t) x * (v t).toFun x - a t * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) =
      -(∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0))) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, htest⟩ :=
    hu.integral_timeH1_test hXcont hacont
  have hac (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≪
        riemannianVolumeMeasure (I := I_hs) (M := M) q :=
    Measure.absolutelyContinuous_of_le_smul (hvol t ht)
  have hv : ∀ᵐ t ∂timeMeasure T,
      w.toFun t = smoothToH1ComplDirichlet q (v t) := by
    filter_upwards [hwv] with t ht
    apply H1ComplDirichletToLp_injective q
    apply Lp.ext
    exact ht.trans (by
      rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
      exact (MemLp.coeFn_toLp (v t).memLp_two).symm)
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ico (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hfirst :
      (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
        t (u t) (w.deriv t) ∂timeMeasure T) =
      ∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * v' t x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwd, hmem] with t ht htm
    have htc : t ∈ Icc (0 : ℝ) T := ⟨htm.1, htm.2.le⟩
    rw [dirichletMassComplOnIcc, dite_eq_left htc, dirichletMassCompl_apply_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hac t htc).ae_eq ht] with x hx
    rw [hx]
  have hsecond :
      (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (w.toFun t) +
        dirichletWeakFormComplOnIco G.metric X a Bx hX
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (w.toFun t) ∂timeMeasure T) =
      (∫ t, (∫ x, (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x *
          (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
          ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
        ∫ x, H1ComplDirichletToLp q (u t) x *
          (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
            tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
            divergence (I := I_hs) (leviCivitaConnection (I := I_hs) (G.metric t))
              (X t) x * (v t).toFun x - a t * (v t).toFun x)
          ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) := by
    apply integral_congr_ae
    filter_upwards [hv, hmem] with t ht htm
    rw [ht, dirichletMassVariationComplOnIco, dite_eq_left htm,
      dirichletWeakFormComplOnIco, dite_eq_left htm,
      dirichletMassVariationCompl_apply_eq_integral,
      dirichletWeakFormCompl_apply_eq_integral_adjoint]
  have hin : dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
      f₀ (H1ComplDirichletToLp q w.initial) =
      ∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0)) := by
    rw [dirichletMassLp_apply_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hac 0 ⟨le_rfl, hT⟩).ae_eq hwi] with x hx
    rw [hx]
  simpa only [hfirst, hsecond, hin] using htest w hwT

theorem IsWeakEvolutionSolution.integral_smooth_time_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K)
    (hTJ : Icc (0 : ℝ) T ⊆ J) (hvT : v T = 0) :
    (∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * (v' t).toFun x
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) +
    (∫ t, (∫ x, (1 / 2 : ℝ) * Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x *
        (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
      ∫ x, H1ComplDirichletToLp q (u t) x *
        (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
          tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
          divergence (I := I_hs) (leviCivitaConnection (I := I_hs) (G.metric t))
            (X t) x * (v t).toFun x - a t * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) =
      -(∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0))) := by
  obtain ⟨w, hwv, hwd, hwi, hwT⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_timeH1_smoothToH1ComplDirichlet q v v' hJ hv hv' hd hK hKi hv'K hT hTJ hvT
  apply hu.integral_timeH1_test_eq_integral hXcont hacont w v (fun t => (v' t).toFun)
    (hwT := hwT)
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    rw [hwv ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v t).memLp_two
  · filter_upwards [hwd] with t ht
    rw [ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v' t).memLp_two
  · rw [hwi, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v 0).memLp_two

theorem IsWeakEvolutionSolution.integral_steklovAverage_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (v : timeL2 (H1ComplDirichlet q) T) {h : ℝ} (hh : 0 ≤ h) :
    let V := (Icc (0 : ℝ) T).indicator (fun t => v t)
    ∃ Cg : ℝ, ∃ Cv : ℝ≥0∞,
      ∃ hCg : 1 ≤ Cg,
      ∃ hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
        ∀ v : TangentSpace I_hs x,
          Cg⁻¹ * q.inner x v v ≤ (G.metric t).inner x v v ∧
            (G.metric t).inner x v v ≤ Cg * q.inner x v v,
      ∃ hCv0 : Cv ≠ 0, ∃ hCvtop : Cv ≠ ⊤,
      ∃ hvol : ∀ t ∈ Icc (0 : ℝ) T,
        riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≤
          Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q,
      (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
        t (u t) (h⁻¹ • (V (t + h) - V t)) ∂timeMeasure T) +
      (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (Integration.Lp.steklovAverage h V t) +
        dirichletWeakFormComplOnIco G.metric X a Bx hX
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (Integration.Lp.steklovAverage h V t) ∂timeMeasure T) =
      -dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
        f₀ (H1ComplDirichletToLp q (Integration.Lp.steklovAverage h V 0)) := by
  obtain ⟨w, hw, hwd, hwT⟩ := exists_timeH1_steklovAverage_timeL2_terminal_zero hT v hh
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, htest⟩ :=
    hu.integral_timeH1_test hXcont hacont
  refine ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, ?_⟩
  have hid := htest w hwT
  have hinit : w.initial = Integration.Lp.steklovAverage h ((Icc (0 : ℝ) T).indicator v) 0 :=
    w.toFun_zero.symm.trans (hw 0 ⟨le_rfl, hT⟩)
  rw [hinit] at hid
  rw [← hid]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hw t ht]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
