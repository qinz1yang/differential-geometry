import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.TimeDerivative
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle Set

open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricGaugeVelocityWithin_eq_of_inner_derivative
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {t : ℝ}
    (hJ : UniqueDiffWithinAt ℝ J t) (x : M)
    (hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) (t, x))
    (A : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hAself : ∀ v w : TangentSpace I x,
      (g t).inner x (A v) w = (g t).inner x v (A w))
    (hderiv : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * (g t).inner x (A v) w) J t) :
    metricGaugeVelocityWithin g J t x = A := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hgtime := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (f := fun s y => (g s).inner y) (u := univ) (s := J) hg (mem_univ x)
  have hgderiv := (hgtime.differentiableWithinAt (by simp)).hasDerivWithinAt
  have hderiv' : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * (g t).inner x v (A w)) J t := by
    intro v w
    simpa only [hAself v w] using hderiv v w
  ext v
  apply (DifferentialGeometry.Geometry.Operator.metricFlatMap (I := I) (g t) x).injective
  ext w
  change (g t).inner x (metricGaugeVelocityWithin g J t x v) w =
    (g t).inner x (A v) w
  rw [inner_metricGaugeVelocityWithin]
  have heval := (hgderiv.clm_apply (hasDerivWithinAt_const t J v)).clm_apply
    (hasDerivWithinAt_const t J w)
  simp only [map_zero, add_zero] at heval
  have heq := (heval.derivWithin hJ).symm.trans ((hderiv' v w).derivWithin hJ)
  rw [heq]
  rw [← hAself v w]
  ring

end DifferentialGeometry
