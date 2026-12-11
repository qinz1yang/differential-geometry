module

public import DifferentialGeometry.Analysis.Calculus.Derivative.Right
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Flow
import all DifferentialGeometry.Geometry.Exponential.NormalBall.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase


open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Exponential.NormalBall

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section RawPhaseRealization

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseVF_eq
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) (a : E) (z : E × E) :
    Geodesic.Flow.chartPhaseVF (I := 𝓘(Real, E))
        (NormalCoordinates.Metric.normalTotal (I := I) Y x) a z =
      PhaseFlow.phaseField (normalAccel (I := I) Y x) z := by
  unfold Geodesic.Flow.chartPhaseVF PhaseFlow.phaseField normalAccel
  have h := DifferentialGeometry.Geometry.Connection.const_cov_eq_contr
    (g := NormalCoordinates.Metric.normalTotal (I := I) Y x) (a := a)
    (z := z.1) (v := z.2) (w := z.2)
  have hc :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z.1
          ((DifferentialGeometry.Geometry.Connection.leviCivitaConnection
            (I := 𝓘(Real, E)) (NormalCoordinates.Metric.normalTotal (I := I) Y x)
            (constantModelVectorField z.2) z.1)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z.1).symm z.2)) =
        Geodesic.Equation.chartChristoffelContraction
          (NormalCoordinates.Metric.normalTotal (I := I) Y x) a z.2 z.2 z.1 := by
    rw [show constantModelVectorField z.2 =
      (fun p : E => (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) p).symm z.2) from rfl]
    exact h
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhase_contDiff
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    ContDiff Real ∞
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) : E × E → E × E) := by
  have h := Geodesic.Flow.chartPhaseVF_contDiffOn (I := 𝓘(Real, E))
    (NormalCoordinates.Metric.normalTotal (I := I) Y x) (0 : E)
  have heq := h.congr
    (fun z _ ↦ (normalPhaseVF_eq (I := I) Y x (0 : E) z).symm)
  have heq' : ContDiffOn Real ∞
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) : E × E → E × E)
      Set.univ := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      interior_univ, Set.univ_prod_univ] using heq
  exact contDiffOn_univ.mp heq'

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeoOn_of_phase
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {s : Set Real} (hs : IsOpen s)
    (hZ : ∀ t ∈ s, HasDerivAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t)) t) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (NormalCoordinates.Metric.normalTotal (I := I) Y x) (fun t ↦ (Z t).1) s := by
  intro t ht
  let gamma : Real → E := fun r ↦ (Z r).1
  let velocity : Real → E := fun r ↦ (Z r).2
  have hgamma : ∀ r ∈ s, HasDerivAt gamma (velocity r) r := by
    intro r hr
    have hfst := ((hZ r hr).hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, velocity, PhaseFlow.phaseField,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfst
  have hvel : ∀ r ∈ s, HasDerivAt velocity
      (normalAccel (I := I) Y x (Z r)) r := by
    intro r hr
    have hsnd := ((hZ r hr).hasFDerivAt.snd).hasDerivAt
    simpa only [velocity, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hsnd
  have hchart : Geodesic.Equation.chartLocalCurve (I := 𝓘(Real, E)) gamma t = gamma := by
    funext r
    simp only [Geodesic.Equation.chartLocalCurve_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
  have hderiv : (fun r ↦ deriv gamma r) =ᶠ[nhds t] velocity := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hgamma r hr).deriv
  have hacc : HasDerivAt (fun r ↦ deriv gamma r)
      (normalAccel (I := I) Y x (Z t)) t :=
    (hvel t ht).congr_of_eventuallyEq hderiv
  refine ⟨(hgamma t ht).continuousAt, velocity t, normalAccel (I := I) Y x (Z t), ?_, ?_, ?_, ?_⟩
  · change HasDerivAt gamma (velocity t) t
    exact hgamma t ht
  · filter_upwards [hs.mem_nhds ht] with r hr
    rw [hchart]
    exact (hgamma r hr).differentiableAt.hasDerivAt
  · change HasDerivAt (fun r ↦ deriv gamma r)
      (normalAccel (I := I) Y x (Z t)) t
    exact hacc
  · have hfield := congrArg Prod.snd
      (normalPhaseVF_eq (I := I) Y x (gamma t) (Z t))
    have hneg : -Geodesic.Equation.chartChristoffelContraction (I := 𝓘(Real, E))
        (NormalCoordinates.Metric.normalTotal (I := I) Y x) (gamma t) (velocity t) (velocity t) (gamma t) =
          normalAccel (I := I) Y x (Z t) := by
      simpa only [Geodesic.Flow.chartPhaseVF, PhaseFlow.phaseField, gamma, velocity] using hfield
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [← hneg]
    abel

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeoOn_of_right
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Ici t) t) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (NormalCoordinates.Metric.normalTotal (I := I) Y x) (fun t ↦ (Z t).1) (Set.Ioo a b) := by
  apply normalGeoOn_of_phase (I := I) Y x isOpen_Ioo
  intro t ht
  exact hasDerivAt_of_right hab hZcont hfield hZright ht

omit [NeZero (Module.finrank ℝ E)] in
theorem normalFlow_contDiff
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Ici t) t) :
    ContDiffOn Real ∞ Z (Set.Ioo a b) :=
  contDiffOn_of_right hab (normalPhase_contDiff (I := I) Y x) hZcont hZright

omit [NeZero (Module.finrank ℝ E)] in
theorem normalFlow_geoOn
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (R : NNReal) {Z : Real → E × E}
    (hZcont : ContinuousOn Z (Set.Icc 0 1))
    (hZright : ∀ t ∈ Set.Ico 0 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Z t))
      (Set.Ici t) t)
    (hZmem : ∀ t ∈ Set.Icc 0 1, Z t ∈ normalPhaseBox r R) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (NormalCoordinates.Metric.normalTotal (I := I) (X.obj k) x) (fun t ↦ (Z t).1)
      (Set.Ioo 0 1) := by
  have hacc : ContinuousOn
      (fun t ↦ normalAccel (I := I) (X.obj k) x (Z t)) (Set.Icc 0 1) :=
    (normalAccel_lip (I := I) h k x hrMetric hrQuarter R).continuousOn.comp
      hZcont hZmem
  have hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField
        (normalAccel (I := I) (X.obj k) x) (Z t)) (Set.Icc 0 1) := by
    simpa only [PhaseFlow.phaseField] using hZcont.snd.prodMk hacc
  exact normalGeoOn_of_right (I := I) (X.obj k) x zero_lt_one
    hZcont hfield hZright

end RawPhaseRealization

section ControlledPhaseRealization

variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section ChartPhase

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartPhaseVF_eq (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (a : E) (z : E × E) :
    Geodesic.Flow.chartPhaseVF (I := 𝓘(Real, E))
        (c.totalMetric g) a z =
      PhaseFlow.phaseField (c.accel g) z := by
  unfold Geodesic.Flow.chartPhaseVF PhaseFlow.phaseField NormalBallChart.accel
  have h := DifferentialGeometry.Geometry.Connection.const_cov_eq_contr
    (g := c.totalMetric g) (a := a)
    (z := z.1) (v := z.2) (w := z.2)
  have hc :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z.1
          ((DifferentialGeometry.Geometry.Connection.leviCivitaConnection
            (I := 𝓘(Real, E)) (c.totalMetric g)
            (constantModelVectorField z.2) z.1)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z.1).symm z.2)) =
        Geodesic.Equation.chartChristoffelContraction
          (c.totalMetric g) a z.2 z.2 z.1 := by
    rw [show constantModelVectorField z.2 =
      (fun p : E => (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) p).symm z.2) from rfl]
    exact h
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartPhase_contDiff (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) :
    ContDiff Real ∞
      (PhaseFlow.phaseField (c.accel g) : E × E → E × E) := by
  have h := Geodesic.Flow.chartPhaseVF_contDiffOn (I := 𝓘(Real, E))
    (c.totalMetric g) (0 : E)
  have heq := h.congr
    (fun z _ ↦ (chartPhaseVF_eq (I := I) g c (0 : E) z).symm)
  have heq' : ContDiffOn Real ∞
      (PhaseFlow.phaseField (c.accel g) : E × E → E × E)
      Set.univ := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      interior_univ, Set.univ_prod_univ] using heq
  exact contDiffOn_univ.mp heq'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartGeoOn_of_phase (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {s : Set Real} (hs : IsOpen s)
    (hZ : ∀ t ∈ s, HasDerivAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) t) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1) s := by
  intro t ht
  let gamma : Real → E := fun r ↦ (Z r).1
  let velocity : Real → E := fun r ↦ (Z r).2
  have hgamma : ∀ r ∈ s, HasDerivAt gamma (velocity r) r := by
    intro r hr
    have hfst := ((hZ r hr).hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, velocity, PhaseFlow.phaseField,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfst
  have hvel : ∀ r ∈ s, HasDerivAt velocity
      (c.accel g (Z r)) r := by
    intro r hr
    have hsnd := ((hZ r hr).hasFDerivAt.snd).hasDerivAt
    simpa only [velocity, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hsnd
  have hchart : Geodesic.Equation.chartLocalCurve (I := 𝓘(Real, E)) gamma t = gamma := by
    funext r
    simp only [Geodesic.Equation.chartLocalCurve_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
  have hderiv : (fun r ↦ deriv gamma r) =ᶠ[nhds t] velocity := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hgamma r hr).deriv
  have hacc : HasDerivAt (fun r ↦ deriv gamma r)
      (c.accel g (Z t)) t :=
    (hvel t ht).congr_of_eventuallyEq hderiv
  refine ⟨(hgamma t ht).continuousAt, velocity t, c.accel g (Z t), ?_, ?_, ?_, ?_⟩
  · change HasDerivAt gamma (velocity t) t
    exact hgamma t ht
  · filter_upwards [hs.mem_nhds ht] with r hr
    rw [hchart]
    exact (hgamma r hr).differentiableAt.hasDerivAt
  · change HasDerivAt (fun r ↦ deriv gamma r) (c.accel g (Z t)) t
    exact hacc
  · have hfield := congrArg Prod.snd
      (chartPhaseVF_eq (I := I) g c (gamma t) (Z t))
    have hneg : -Geodesic.Equation.chartChristoffelContraction (I := 𝓘(Real, E))
        (c.totalMetric g) (gamma t) (velocity t) (velocity t) (gamma t) =
          c.accel g (Z t) := by
      simpa only [Geodesic.Flow.chartPhaseVF, PhaseFlow.phaseField, gamma, velocity] using hfield
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [← hneg]
    abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartGeoOn_of_right (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1) (Set.Ioo a b) := by
  apply chartGeoOn_of_phase (I := I) g c isOpen_Ioo
  intro t ht
  exact hasDerivAt_of_right hab hZcont hfield hZright ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartFlow_contDiff (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t) :
    ContDiffOn Real ∞ Z (Set.Ioo a b) :=
  contDiffOn_of_right hab (chartPhase_contDiff (I := I) g c) hZcont hZright

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartFlow_geoOn (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (R : NNReal) {Z : Real → E × E}
    (hZcont : ContinuousOn Z (Set.Icc 0 1))
    (hZright : ∀ t ∈ Set.Ico 0 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t)
    (hZmem : ∀ t ∈ Set.Icc 0 1, Z t ∈ normalPhaseBox r R) :
    Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1)
      (Set.Ioo 0 1) := by
  have hacc : ContinuousOn
      (fun t ↦ c.accel g (Z t)) (Set.Icc 0 1) :=
    (chartAccel_lip (I := I) g c b hrMetric hrQuarter R).continuousOn.comp
      hZcont hZmem
  have hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (c.accel g) (Z t)) (Set.Icc 0 1) := by
    simpa only [PhaseFlow.phaseField] using hZcont.snd.prodMk hacc
  exact chartGeoOn_of_right (I := I) g c zero_lt_one
    hZcont hfield hZright

end ChartPhase

end ControlledPhaseRealization


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase
