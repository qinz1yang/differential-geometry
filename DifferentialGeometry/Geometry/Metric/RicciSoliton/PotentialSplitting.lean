import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
import DifferentialGeometry.Geometry.Metric.ProductHessianSplitting

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
variable [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
theorem gradientRicciSoliton_prod_mixed_hessian
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {u : C^∞⟮I.prod J, M × N; Real⟯} {σ : Real}
    (hs : gradientRicciSoliton (I := I.prod J) (g.prod h) u σ)
    (x : M × N) (v : TangentSpace I x.1) (w : TangentSpace J x.2) :
    hessFun (I := I.prod J) (g.prod h) u x (v, 0) (0, w) = 0 := by
  have hs' := hs x (v, 0) (0, w)
  rw [Curvature.ricciTensor_productMetric, SmoothRiemannianMetric.prod_inner] at hs'
  change (Curvature.ricciTensor (I := I) g x.1 v 0 +
      Curvature.ricciTensor (I := J) h x.2 0 w) +
      hessFun (I := I.prod J) (g.prod h) u x (v, 0) (0, w) =
    (σ / 2) * (g.inner x.1 v 0 + h.inner x.2 0 w) at hs'
  simpa using hs'

set_option backward.isDefEq.respectTransparency false in
theorem gradientRicciSoliton_prod_fst_component
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {u : C^∞⟮I.prod J, M × N; Real⟯} {σ : Real}
    (hs : gradientRicciSoliton (I := I.prod J) (g.prod h) u σ)
    (x : M × N) (v w : TangentSpace I x.1) :
    Curvature.ricciTensor (I := I) g x.1 v w +
        hessFun (I := I.prod J) (g.prod h) u x (v, 0) (w, 0) =
      (σ / 2) * g.inner x.1 v w := by
  have hs' := hs x (v, 0) (w, 0)
  rw [Curvature.ricciTensor_productMetric, SmoothRiemannianMetric.prod_inner] at hs'
  change (Curvature.ricciTensor (I := I) g x.1 v w +
      Curvature.ricciTensor (I := J) h x.2 0 0) +
      hessFun (I := I.prod J) (g.prod h) u x (v, 0) (w, 0) =
    (σ / 2) * (g.inner x.1 v w + h.inner x.2 0 0) at hs'
  simpa only [map_zero, add_zero] using hs'

set_option backward.isDefEq.respectTransparency false in
theorem gradientRicciSoliton_prod_snd_component
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {u : C^∞⟮I.prod J, M × N; Real⟯} {σ : Real}
    (hs : gradientRicciSoliton (I := I.prod J) (g.prod h) u σ)
    (x : M × N) (v w : TangentSpace J x.2) :
    Curvature.ricciTensor (I := J) h x.2 v w +
        hessFun (I := I.prod J) (g.prod h) u x (0, v) (0, w) =
      (σ / 2) * h.inner x.2 v w := by
  have hs' := hs x (0, v) (0, w)
  rw [Curvature.ricciTensor_productMetric, SmoothRiemannianMetric.prod_inner] at hs'
  change (Curvature.ricciTensor (I := I) g x.1 0 0 +
      Curvature.ricciTensor (I := J) h x.2 v w) +
      hessFun (I := I.prod J) (g.prod h) u x (0, v) (0, w) =
    (σ / 2) * (g.inner x.1 0 0 + h.inner x.2 v w) at hs'
  simpa only [map_zero, zero_add] using hs'

set_option backward.isDefEq.respectTransparency false in
theorem gradientRicciSoliton_prod_real_line_hessian
    {g : SmoothRiemannianMetric I M}
    {u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯} {σ : Real}
    (hs : gradientRicciSoliton
      (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u σ)
    (x : M × Real) (a b : Real) :
    hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u x (0, a) (0, b) =
      (σ / 2) * (a * b) := by
  have h := gradientRicciSoliton_prod_snd_component
    (I := I) (J := modelWithCornersSelf Real Real) hs x a b
  rw [euclideanMetric_ricciTensor] at h
  have h' : hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u x (0, a) (0, b) =
      (σ / 2) * (b * a) := by
    simpa [DifferentialGeometry.euclideanMetric_inner] using h
  calc
    _ = (σ / 2) * (b * a) := h'
    _ = _ := by ring

private def verticalUnit (p : M × Real) :
    TangentSpace (I.prod (modelWithCornersSelf Real Real)) p :=
  ((0 : TangentSpace I p.1),
    (1 : TangentSpace (modelWithCornersSelf Real Real) p.2))

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [T2Space M]
    [I.Boundaryless] in
private theorem potential_eq_slice_add_quadratic
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (sigma a : Real)
    (ha : ∀ p : M × Real,
      deriv (fun t : Real => u (p.1, t)) p.2 = (sigma / 2) * p.2 + a) :
    ∀ p : M × Real,
      u p = u (p.1, 0) + (sigma / 4) * p.2 ^ 2 + a * p.2 := by
  exact eq_add_quadratic_of_deriv_eq_affine (I := I) u sigma a ha

set_option backward.isDefEq.respectTransparency false in
theorem gradientRicciSoliton_prod_real_line_potential_splitting
    [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M}
    {u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯}
    {sigma : Real}
    (hs : gradientRicciSoliton
      (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u sigma)
    (hsigma : 0 < sigma) :
    ∃ s0 : Real, ∃ psi : C^∞⟮I, M; Real⟯,
      (∀ p : M × Real,
        u p = psi p.1 + (sigma / 4) * (p.2 - s0) ^ 2) ∧
      gradientRicciSoliton (I := I) g psi sigma := by
  have hmix : ∀ (p : M × Real) (v : TangentSpace I p.1)
      (w : TangentSpace (modelWithCornersSelf Real Real) p.2),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (v, 0) (0, w) = 0 := by
    intro p v w
    exact gradientRicciSoliton_prod_mixed_hessian
      (I := I) (J := modelWithCornersSelf Real Real) hs p v w
  have hline : ∀ (p : M × Real) (a b : Real),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (0, a) (0, b) =
          (sigma / 2) * (a * b) := by
    intro p a b
    exact gradientRicciSoliton_prod_real_line_hessian (I := I) hs p a b
  obtain ⟨s0, psi, hsplit⟩ :=
    exists_eq_slice_add_quadratic_of_hessian_splitting
      (I := I) (M := M) g hsigma hmix hline
  refine ⟨s0, psi, hsplit, ?_⟩
  intro y v w
  have hcomponent := gradientRicciSoliton_prod_fst_component
    (I := I) (J := modelWithCornersSelf Real Real) hs (y, 0) v w
  let phi : C^∞⟮modelWithCornersSelf Real Real, Real; Real⟯ :=
    ⟨fun s : Real => (sigma / 4) * (s - s0) ^ 2,
      by rw [contMDiff_iff_contDiff]; fun_prop⟩
  have hsplit_u : (u : M × Real → Real) =
      fun p : M × Real => psi p.1 + phi p.2 := by
    funext p
    exact hsplit p
  have hhess :
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
          (g.prod (euclideanMetric (E := Real))) u (y, 0) (v, 0) (w, 0) =
        hessFun (I := I) g psi y v w := by
    rw [hsplit_u]
    rw [Operator.hessFun_prod]
    simp only [map_zero, add_zero]
  rw [hhess] at hcomponent
  exact hcomponent

set_option backward.isDefEq.respectTransparency false in
theorem normalizedGradientRicciSoliton_prod_real_line_potential_splitting
    [ConnectedSpace M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M}
    {u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯}
    (h : normalizedGradientRicciSoliton
      (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u) :
    ∃ s0 : Real, ∃ psi : C^∞⟮I, M; Real⟯,
      (∀ p : M × Real,
        u p = psi p.1 + (1 / 4 : Real) * (p.2 - s0) ^ 2) ∧
      normalizedGradientRicciSoliton (I := I) g psi := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨s0, psi, hsplit, hpsiSol⟩ :=
    gradientRicciSoliton_prod_real_line_potential_splitting
      (I := I) (g := g) (u := u) (sigma := 1) h.2.1 zero_lt_one
  let phi : C^∞⟮modelWithCornersSelf Real Real, Real; Real⟯ :=
    ⟨fun s : Real => (1 / 4 : Real) * (s - s0) ^ 2, by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)⟩
  have hufun : (u : M × Real → Real) =
      fun p : M × Real => psi p.1 + phi p.2 := by
    funext p
    exact hsplit p
  have hphi_min : IsLocalMin (fun s : Real => phi s) s0 := by
    exact Filter.Eventually.of_forall (fun s => by
      dsimp [phi]
      rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg (s - s0)))
  have hgrad_phi :
      Operator.gradFun (I := modelWithCornersSelf Real Real)
        (euclideanMetric (E := Real)) (phi : Real → Real) s0 = 0 :=
    by
      have hgrad_phi' :=
        Operator.gradientFun_eq_zero_of_isLocalMin
          (I := modelWithCornersSelf Real Real)
          (euclideanMetric (E := Real)) hphi_min
          ((phi.contMDiff s0).mdifferentiableAt (by simp))
      simpa only [Connection.gradient_eq_gradFun] using hgrad_phi'
  have hnorm_phi :
      Operator.normGradSqFun (I := modelWithCornersSelf Real Real)
        (euclideanMetric (E := Real)) (phi : Real → Real) s0 = 0 := by
    rw [Operator.normGradSqFun_def, hgrad_phi]
    simp only [map_zero]
  have hphi_zero : phi s0 = 0 := by
    dsimp [phi]
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hnorm_psi : ∀ y : M,
      metricScalarAt (I := I) g y +
          normGradSqFun (I := I) g psi y = psi y := by
    intro y
    have hscalar :
        metricScalarAt (I := I.prod (modelWithCornersSelf Real Real))
          (g.prod (euclideanMetric (E := Real))) (y, s0) =
        metricScalarAt (I := I) g y := by
      rw [Curvature.metricScalarAt_productMetric, euclideanMetric_scalarCurvature,
        add_zero]
    have hnorm :
        normGradSqFun (I := I.prod (modelWithCornersSelf Real Real))
          (g.prod (euclideanMetric (E := Real))) u (y, s0) =
        normGradSqFun (I := I) g psi y := by
      rw [hufun, Operator.normGradSqFun_prod, hnorm_phi, add_zero]
    calc
      metricScalarAt (I := I) g y + normGradSqFun (I := I) g psi y =
          metricScalarAt (I := I.prod (modelWithCornersSelf Real Real))
              (g.prod (euclideanMetric (E := Real))) (y, s0) +
            normGradSqFun (I := I.prod (modelWithCornersSelf Real Real))
              (g.prod (euclideanMetric (E := Real))) u (y, s0) :=
        congrArg₂ (fun a b : Real => a + b) hscalar.symm hnorm.symm
      _ = u (y, s0) := h.2.2 (y, s0)
      _ = psi y := by
        rw [hsplit (y, s0)]
        change psi y + phi s0 = psi y
        rw [hphi_zero, add_zero]
  have hcomplete : RiemannianMetricComplete (I := I) g :=
    RiemannianMetricComplete.fst_of_prod h.1 0
  refine ⟨s0, psi, hsplit, hcomplete, hpsiSol, hnorm_psi⟩

set_option backward.isDefEq.respectTransparency false in
theorem roundThreeCylinderShrinkerPotential_hessian
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    hessFun (I := (𝓡 2).prod 𝓘(Real, Real)) roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential x u v =
      (1 / 2 : Real) * inner Real u.2 v.2 := by
  let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  have hprod := Operator.hessFun_prod
    (I := 𝓡 2) (J := 𝓘(Real, Real))
    roundTwoSphereShrinkerMetric (euclideanMetric (E := Real))
    roundTwoSphereShrinkerPotential (gaussianPotential (E := Real)) x u v
  have hsphere (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
      (a b : TangentSpace (𝓡 2) y) :
      hessFun (I := 𝓡 2) roundTwoSphereShrinkerMetric
        roundTwoSphereShrinkerPotential y a b = 0 := by
    let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩
    simpa [roundTwoSphereShrinkerMetric, roundTwoSphereShrinkerPotential,
      roundSphereShrinkerPotential] using
      (roundSphereShrinkerPotential_hessian
        (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide) y a b)
  calc
    hessFun (I := (𝓡 2).prod 𝓘(Real, Real)) roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential x u v =
      hessFun (I := (𝓡 2).prod 𝓘(Real, Real))
        (roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := Real)))
        (fun q : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real =>
          roundTwoSphereShrinkerPotential q.1 + gaussianPotential q.2) x u v := by
            rfl
    _ = hessFun (I := 𝓡 2) roundTwoSphereShrinkerMetric
          roundTwoSphereShrinkerPotential x.1 u.1 v.1 +
        hessFun (I := 𝓘(Real, Real)) (euclideanMetric (E := Real))
          (gaussianPotential (E := Real)) x.2 u.2 v.2 := hprod
    _ = (1 / 2 : Real) * inner Real u.2 v.2 := by
      rw [hsphere, gaussianPotential_hessian]
      simp

set_option backward.isDefEq.respectTransparency false in
theorem roundThreeCylinderShrinkerPotential_tangential_hessian
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x)
    (hu : u.2 = 0) (hv : v.2 = 0) :
    hessFun (I := (𝓡 2).prod 𝓘(Real, Real)) roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential x u v = 0 := by
  rw [roundThreeCylinderShrinkerPotential_hessian, hu, hv]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem roundThreeCylinderShrinkerPotential_mixed_hessian
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x)
    (hu : u.2 = 0) :
    hessFun (I := (𝓡 2).prod 𝓘(Real, Real)) roundThreeCylinderShrinkerMetric
    roundThreeCylinderShrinkerPotential x u v = 0 := by
  simpa [hu] using
    (roundThreeCylinderShrinkerPotential_hessian x u v)

theorem roundThreeCylinderShrinkerPotential_line_restriction
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
    (fun t : Real => roundThreeCylinderShrinkerPotential (y, t)) =
      (fun t : Real => 1 + t ^ 2 / 4) := by
  funext t
  exact roundThreeCylinderShrinkerPotential_apply (y, t)

end DifferentialGeometry.Geometry
