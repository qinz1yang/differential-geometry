module

public import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle Set
open DifferentialGeometry.Geometry.Curvature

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

theorem metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt
    [T2Space M] [BoundarylessManifold I M] (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} {t : ℝ} (hJ : UniqueDiffWithinAt ℝ J t) (x : M)
    (hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) (t, x))
    (hflow : ∀ v w : TangentSpace I x, HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I) (g t) x v w) J t) :
    metricGaugeVelocityWithin g J t x = ricciSharp (I := I) (g t) x := by
  exact metricGaugeVelocityWithin_eq_of_inner_derivative g hJ x hg
    (ricciSharp (I := I) (g t) x)
    (fun v w => by
      rw [inner_ricciSharp, inner_ricciSharp_right, ricciTensor_symm])
    (fun v w => by
      simpa only [inner_ricciSharp] using hflow v w)

theorem exists_metric_freezing_isometry_of_hasDerivWithinAt_ricci
    [T2Space M] [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (hflow : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) J t)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (g t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (J ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (g t) x (ι t x v)) J t) ∧
      ∀ t ∈ J, ∀ x v w, (g t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  obtain ⟨ι, hinit, hsmooth, hinvsmooth, hderiv, hmetric⟩ :=
    exists_metric_freezing_isometry_on_interval hJ ht₀ g hg h ι₀ hι₀ h₀
  refine ⟨ι, hinit, hsmooth, hinvsmooth, ?_, hmetric⟩
  intro x v t ht
  rcases J.subsingleton_or_nontrivial with hs | hn
  · exact HasFDerivWithinAt.of_subsingleton hs
  have hdiff := uniqueDiffOn_convex hJ.convex
    (hJ.convex.nontrivial_iff_nonempty_interior.mp hn)
  have hvelocity := metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt g (hdiff t ht) x
    ((hg (t, x) ⟨ht, mem_univ x⟩).of_le (by simp)) (hflow t ht x)
  simpa only [hvelocity] using hderiv x v t ht

end DifferentialGeometry
