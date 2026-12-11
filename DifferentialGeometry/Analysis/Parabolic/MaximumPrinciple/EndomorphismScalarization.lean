module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
public import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleInner

public section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace Real (V x)]
  [FiberBundle F V] [VectorBundle Real F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem parabolicOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : Real} (hT : 0 < T) {t : Real} (ht : t ∈ Icc 0 T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (v : Cₛ^∞⟮I; F, V⟯) (x : M)
    (hx : I.IsInteriorPoint x)
    (X : Real → (y : M) → TangentSpace I y)
    {eigenvalue : Real}
    (hGconn : G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hAt : DifferentiableWithinAt Real (fun q ↦ A q x) (Icc 0 T) t)
    (hA : ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (heigen : A t x (v x) = eigenvalue • v x)
    (hv : cov v x = 0)
    (hunit : ∀ᶠ y in 𝓝 x, inner Real (v y) (v y) = 1) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun q y ↦ inner Real (A q y (v y)) (v y)) t x =
      inner Real
        ((derivWithin (fun q ↦ A q x) (Icc 0 T) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
              (fun y ↦ A t y) x -
            HomBundle.General.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y ↦ A t y) x (X t x)) (v x))
        (v x) := by
  let q : C^∞⟮I, M; Real⟯ :=
    ⟨fun y ↦ inner Real (A t y (v y)) (v y),
      (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff v.contMDiff).inner_bundle
        v.contMDiff⟩
  have htime :
      derivWithin (fun r ↦ inner Real (A r x (v x)) (v x)) (Icc 0 T) t =
        inner Real (derivWithin (fun r ↦ A r x) (Icc 0 T) t (v x)) (v x) := by
    have hc := (hasDerivWithinAt_const (x := t) (s := Icc 0 T) (c := v x))
    have hder := (hAt.hasDerivWithinAt.clm_apply hc).inner Real hc
    simpa only [add_zero, zero_add, map_zero, inner_zero_right] using
      hder.derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)
  have hlap :
      Family.laplacianAt (I := I) G t (fun y ↦ inner Real (A t y (v y)) (v y)) x =
        inner Real
          (rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
            (fun y ↦ A t y) x (v x))
          (v x) := by
    change Family.laplacianAt (I := I) G t q x = _
    unfold Family.laplacianAt
    rw [hGconn]
    exact laplacian_inner_endomorphism_apply_of_normal_eigenvector
      (I := I) (G.metric t) cov hcov (A t) v x hx hA heigen hv hunit
  have hdrift :
      Family.driftTerm (I := I) G t (X t)
          (fun y ↦ inner Real (A t y (v y)) (v y)) x =
        inner Real
          ((HomBundle.General.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y ↦ A t y) x (X t x)) (v x))
          (v x) := by
    unfold Family.driftTerm Family.gradientAt
    rw [(G.metric t).symm]
    rw [inner_gradientFun]
    exact mvfderiv_inner_endomorphism_apply_of_cov_eq_zero
      (I := I) cov hcov (A t) v x (X t x) hv
  unfold parabolicOperatorWithDrift
  rw [htime]
  unfold Family.heatOperatorWithDrift
  rw [hlap, hdrift]
  simp only [sub_apply, inner_sub_left]
  ring

theorem derivWithin_sub_heatOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : Real} (hT : 0 < T) {t : Real} (ht : t ∈ Icc 0 T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (v : Cₛ^∞⟮I; F, V⟯) (x : M)
    (hx : I.IsInteriorPoint x)
    (X : Real → (y : M) → TangentSpace I y)
    {eigenvalue : Real}
    (hGconn : G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hAt : DifferentiableAt Real (fun q ↦ A q x) t)
    (hA : ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (heigen : A t x (v x) = eigenvalue • v x)
    (hv : cov v x = 0)
    (hunit : ∀ᶠ y in 𝓝 x, inner Real (v y) (v y) = 1) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun q y ↦ inner Real (A q y (v y)) (v y)) t x =
      inner Real
        ((deriv (fun q ↦ A q x) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
              (fun y ↦ A t y) x -
            HomBundle.General.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y ↦ A t y) x (X t x)) (v x))
        (v x) := by
  have h := parabolicOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
    (I := I) G cov hcov hT ht A v x hx X hGconn hAt.differentiableWithinAt
    hA heigen hv hunit
  rw [hAt.derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)] at h
  exact h

theorem parabolicOperatorWithDrift_sum_inner_endomorphism_apply_of_normal_eigenframe
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : Real} (hT : 0 < T) {t : Real} (ht : t ∈ Icc 0 T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    {k : Nat} (v : Fin k → Cₛ^∞⟮I; F, V⟯) (x : M)
    (hx : I.IsInteriorPoint x)
    (X : Real → (y : M) → TangentSpace I y)
    (eigenvalue : Fin k → Real)
    (hGconn : G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (hAt : DifferentiableAt Real (fun q ↦ A q x) t)
    (hA : ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (heigen : ∀ i, A t x (v i x) = eigenvalue i • v i x)
    (hv : ∀ i, cov (v i) x = 0)
    (hunit : ∀ i, ∀ᶠ y in 𝓝 x,
      inner Real (v i y) (v i y) = 1) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun q y ↦ ∑ i, inner Real (A q y (v i y)) (v i y)) t x =
      ∑ i, inner Real
        ((deriv (fun q ↦ A q x) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
              (fun y ↦ A t y) x -
            HomBundle.General.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y ↦ A t y) x (X t x)) (v i x))
        (v i x) := by
  let u : Fin k → Real → M → Real :=
    fun i q y ↦ inner Real (A q y (v i y)) (v i y)
  have htime (i : Fin k) : DifferentiableWithinAt Real
      (fun q ↦ u i q x) (Icc 0 T) t := by
    apply DifferentiableAt.differentiableWithinAt
    exact (hAt.clm_apply (differentiableAt_const (c := v i x))).inner Real
      (differentiableAt_const (c := v i x))
  have hsmooth (i : Fin k) : ContMDiff I 𝓘(Real, Real) ∞ (u i t) :=
    (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff
      (v i).contMDiff).inner_bundle (v i).contMDiff
  have hsum := parabolic_sum (I := I) (Finset.univ : Finset (Fin k))
    G T X u t x
    (fun i _ ↦ htime i)
    (fun i _ y ↦ (hsmooth i).mdifferentiableAt (by simp))
    (fun i _ y ↦
      (gradientFun_smooth (I := I) (G.metric t) (hsmooth i)).mdifferentiableAt
        (by simp))
  change parabolicOperatorWithDrift (I := I) G T X
      (fun q y ↦ ∑ i, u i q y) t x = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  exact derivWithin_sub_heatOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
    (I := I) G cov hcov hT ht A (v i) x hx X hGconn hAt hA
      (heigen i) (hv i) (hunit i)

end DifferentialGeometry.Analysis.Parabolic
