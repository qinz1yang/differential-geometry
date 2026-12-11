module

public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  {D : TimeInterval.RealTimeInterval}

theorem continuousOn_curveSpeedSq
    {g : ℝ → SmoothRiemannianMetric I M} {gamma : ℝ → M} {T a b : ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    (hback : Set.MapsTo (fun s : ℝ => T - s) (Set.uIcc a b) D.carrier) :
    ContinuousOn (fun s : ℝ => (g (T - s)).inner (gamma s)
      ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ))
      ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)))
      (Set.uIcc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {s : ℝ // s ∈ Set.uIcc a b}
  let timeLift : P → {t : ℝ // t ∈ D.carrier} :=
    fun s => ⟨T - s.1, hback s.2⟩
  let velocityLift : P → TangentBundle I M :=
    fun s => tangentMap 𝓘(ℝ, ℝ) I gamma
      (⟨s.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
  let input : P → {t : ℝ // t ∈ D.carrier} × TangentBundle I M :=
    fun s => (timeLift s, velocityLift s)
  have htime : Continuous timeLift := by
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hvel : Continuous velocityLift := by
    exact
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.continuous_tangentMap_unitLift
        (I := I) (M := M) (n := (1 : WithTop ℕ∞)) (by simp) hgamma).comp
        continuous_subtype_val
  have hinput : Continuous input := htime.prodMk hvel
  apply Continuous.congr
    ((DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn (I := I) (M := M)
      g hg (K := D.carrier) (fun _ ht => ht)).comp hinput)
  intro s
  rfl

theorem continuousOn_scalar_add_curveSpeedSq
    {g : ℝ → SmoothRiemannianMetric I M} {R : ℝ → M → ℝ} {gamma : ℝ → M}
    {T a b : ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hR : ContinuousOn (fun q : ℝ × M => R q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    (hback : Set.MapsTo (fun s : ℝ => T - s) (Set.uIcc a b) D.carrier) :
    ContinuousOn (fun s : ℝ => R (T - s) (gamma s) +
      (g (T - s)).inner (gamma s)
        ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ))
        ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)))
      (Set.uIcc a b) := by
  have hpair : ContinuousOn (fun s : ℝ => (T - s, gamma s)) (Set.uIcc a b) :=
    ((continuous_const.sub continuous_id).prodMk hgamma.continuous).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ => (T - s, gamma s)) (Set.uIcc a b)
      (D.carrier ×ˢ (Set.univ : Set M)) := by
    intro s hs
    exact ⟨hback hs, Set.mem_univ _⟩
  have hscalar : ContinuousOn (fun s : ℝ => R (T - s) (gamma s)) (Set.uIcc a b) := by
    simpa only [Function.comp_def] using hR.comp hpair hmaps
  exact hscalar.add (continuousOn_curveSpeedSq hg hgamma hback)

theorem continuousOn_sqrt_mul_scalar_add_curveSpeedSq
    {g : ℝ → SmoothRiemannianMetric I M} {R : ℝ → M → ℝ} {gamma : ℝ → M}
    {T a b : ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hR : ContinuousOn (fun q : ℝ × M => R q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    (hback : Set.MapsTo (fun s : ℝ => T - s) (Set.uIcc a b) D.carrier) :
    ContinuousOn (fun s : ℝ => Real.sqrt s *
      (R (T - s) (gamma s) +
        (g (T - s)).inner (gamma s)
          ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ))
          ((mfderiv 𝓘(ℝ, ℝ) I gamma s : ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ))))
      (Set.uIcc a b) :=
  Real.continuous_sqrt.continuousOn.mul
    (continuousOn_scalar_add_curveSpeedSq hg hR hgamma hback)

end DifferentialGeometry.Analysis.Integration
