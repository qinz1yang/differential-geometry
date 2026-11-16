module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import DifferentialGeometry.Geometry.Connection.Product
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientGlobalSection

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N]

private def productLift
    (X : (x : M) → TangentSpace I x) (Y : (x : N) → TangentSpace J x)
    (x : M × N) : TangentSpace (I.prod J) x :=
  (X x.1, Y x.2)

omit [FiniteDimensional Real E] [FiniteDimensional Real F]
    [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] in
@[simp] private theorem productLift_apply
    (X : (x : M) → TangentSpace I x) (Y : (x : N) → TangentSpace J x)
    (x : M × N) :
    productLift (I := I) (J := J) X Y x = (X x.1, Y x.2) := rfl

theorem Operator.gradFun_prod
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : C^∞⟮I, M; Real⟯) (k : C^∞⟮J, N; Real⟯) (x : M × N) :
    Operator.gradFun (I := I.prod J) (g.prod h)
        (fun q : M × N => f q.1 + k q.2) x =
      (Operator.gradFun (I := I) g f x.1,
        Operator.gradFun (I := J) h k x.2) := by
  rw [← productLift_apply]
  symm
  apply Connection.gradFun_unique (I := I.prod J) (g.prod h)
  intro z
  let zM : TangentSpace I x.1 := z.1
  let zN : TangentSpace J x.2 := z.2
  have hfprod : ContMDiff (I.prod J) 𝓘(Real) ∞ (fun q : M × N => f q.1) :=
    f.contMDiff.comp contMDiff_fst
  have hkprod : ContMDiff (I.prod J) 𝓘(Real) ∞ (fun q : M × N => k q.2) :=
    k.contMDiff.comp contMDiff_snd
  have hdfst : mvfderiv (I := I.prod J) (fun q : M × N => f q.1) x z =
      mvfderiv (I := I) f x.1 zM := by
    rw [show (fun q : M × N => f q.1) = f ∘ Prod.fst by rfl]
    rw [mvfderiv_comp_apply x
      (f.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst z]
    rw [mfderiv_fst]
    change mvfderiv (I := I) f x.1 z.1 = mvfderiv (I := I) f x.1 zM
    rfl
  have hdsnd : mvfderiv (I := I.prod J) (fun q : M × N => k q.2) x z =
      mvfderiv (I := J) k x.2 zN := by
    rw [show (fun q : M × N => k q.2) = k ∘ Prod.snd by rfl]
    rw [mvfderiv_comp_apply x
      (k.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_snd z]
    rw [mfderiv_snd]
    change mvfderiv (I := J) k x.2 z.2 = mvfderiv (I := J) k x.2 zN
    rfl
  have hfstLift : mfderiv (I.prod J) I Prod.fst x
      (productLift (I := I) (J := J)
        (fun q : M => Operator.gradFun (I := I) g f q)
        (fun q : N => Operator.gradFun (I := J) h k q) x) =
      Operator.gradFun (I := I) g f x.1 := by
    rw [productLift_apply, mfderiv_fst]
    rfl
  have hsndLift : mfderiv (I.prod J) J Prod.snd x
      (productLift (I := I) (J := J)
        (fun q : M => Operator.gradFun (I := I) g f q)
        (fun q : N => Operator.gradFun (I := J) h k q) x) =
      Operator.gradFun (I := J) h k x.2 := by
    rw [productLift_apply, mfderiv_snd]
    rfl
  have hfstz : mfderiv (I.prod J) I Prod.fst x z = zM := by
    rw [mfderiv_fst]
    rfl
  have hsndz : mfderiv (I.prod J) J Prod.snd x z = zN := by
    rw [mfderiv_snd]
    rfl
  rw [SmoothRiemannianMetric.prod_inner_mfderiv, hfstLift, hsndLift, hfstz, hsndz]
  rw [Connection.gradFun_metricDual_mvfderiv,
    Connection.gradFun_metricDual_mvfderiv]
  calc
    mvfderiv (I := I) f x.1 zM + mvfderiv (I := J) k x.2 zN =
        mvfderiv (I := I.prod J) (fun q : M × N => f q.1) x z +
          mvfderiv (I := I.prod J) (fun q : M × N => k q.2) x z := by
      rw [hdfst, hdsnd]
    _ = mvfderiv (I := I.prod J)
        ((fun q : M × N => f q.1) + (fun q : M × N => k q.2)) x z := by
      rw [mvfderiv_add
        (hfprod.mdifferentiableAt (by simp)) (hkprod.mdifferentiableAt (by simp)),
        add_apply]
    _ = mvfderiv (I := I.prod J) (fun q : M × N => f q.1 + k q.2) x z := rfl

set_option backward.isDefEq.respectTransparency false in
theorem Operator.normGradSqFun_prod
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : C^∞⟮I, M; Real⟯) (k : C^∞⟮J, N; Real⟯) (x : M × N) :
    Operator.normGradSqFun (I := I.prod J) (g.prod h)
        (fun q : M × N => f q.1 + k q.2) x =
      Operator.normGradSqFun (I := I) g f x.1 +
        Operator.normGradSqFun (I := J) h k x.2 := by
  rw [Operator.normGradSqFun_def,
    Operator.gradFun_prod (I := I) (J := J) g h f k x,
    SmoothRiemannianMetric.prod_inner_mfderiv, mfderiv_fst, mfderiv_snd]
  change g.inner x.1 (Operator.gradFun (I := I) g f x.1)
        (Operator.gradFun (I := I) g f x.1) +
      h.inner x.2 (Operator.gradFun (I := J) h k x.2)
        (Operator.gradFun (I := J) h k x.2) = _
  rw [← Operator.normGradSqFun_def, ← Operator.normGradSqFun_def]

theorem Operator.hessFun_prod
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : C^∞⟮I, M; Real⟯) (k : C^∞⟮J, N; Real⟯)
    (x : M × N) (u v : TangentSpace (I.prod J) x) :
    Operator.hessFun (I := I.prod J) (g.prod h)
        (fun q : M × N => f q.1 + k q.2) x u v =
      Operator.hessFun (I := I) g f x.1 u.1 v.1 +
        Operator.hessFun (I := J) h k x.2 u.2 v.2 := by
  let uM : TangentSpace I x.1 := u.1
  let uN : TangentSpace J x.2 := u.2
  let vM : TangentSpace I x.1 := v.1
  let vN : TangentSpace J x.2 := v.2
  change Operator.hessFun (I := I.prod J) (g.prod h)
      (fun q : M × N => f q.1 + k q.2) x u v =
    Operator.hessFun (I := I) g f x.1 uM vM +
      Operator.hessFun (I := J) h k x.2 uN vN
  have hF : ContMDiff (I.prod J) 𝓘(Real) ∞
      (fun q : M × N => f q.1 + k q.2) :=
    (f.contMDiff.comp contMDiff_fst).add (k.contMDiff.comp contMDiff_snd)
  have hgrad :
      (fun q : M × N => Operator.gradFun (I := I.prod J) (g.prod h)
        (fun p : M × N => f p.1 + k p.2) q) =
      productLift (I := I) (J := J)
        (fun q : M => Operator.gradFun (I := I) g f q)
        (fun q : N => Operator.gradFun (I := J) h k q) := by
    funext q
    rw [Operator.gradFun_prod (I := I) (J := J) g h f k q]
    exact (productLift_apply (I := I) (J := J)
      (fun p : M => Operator.gradFun (I := I) g f p)
      (fun p : N => Operator.gradFun (I := J) h k p) q).symm
  have hgradM := Geometry.Operator.gradFun_contMDiff_total
    (I := I) g f.contMDiff
  have hgradN := Geometry.Operator.gradFun_contMDiff_total
    (I := J) h k.contMDiff
  let X := Curvature.smoothExtensionTangent (I := I) x.1 uM
  let Y := Curvature.smoothExtensionTangent (I := J) x.2 uN
  have hX := Curvature.smoothExtensionTangent_contMDiff (I := I) x.1 uM
  have hY := Curvature.smoothExtensionTangent_contMDiff (I := J) x.2 uN
  have hXx : X x.1 = uM := Curvature.smoothExtensionTangent_eq x.1 uM
  have hYx : Y x.2 = uN := Curvature.smoothExtensionTangent_eq x.2 uN
  have hu : u = productLift (I := I) (J := J) X Y x := by
    rw [productLift_apply, hXx, hYx]
    exact (Prod.eta u).symm
  let A : (q : M) → TangentSpace I q := fun q =>
    (Connection.leviCivitaConnection (I := I) g).toFun
      (fun p => Operator.gradFun (I := I) g f p) q (X q)
  let B : (q : N) → TangentSpace J q := fun q =>
    (Connection.leviCivitaConnection (I := J) h).toFun
      (fun p => Operator.gradFun (I := J) h k p) q (Y q)
  have hconn : (Connection.leviCivitaConnection (I := I.prod J) (g.prod h)).toFun
      (fun q : M × N => Operator.gradFun (I := I.prod J) (g.prod h)
        (fun p : M × N => f p.1 + k p.2) q) x u =
      productLift (I := I) (J := J) A B x := by
    rw [hgrad, hu]
    change (Connection.leviCivitaConnection (I := I.prod J) (g.prod h)).toFun
        (fun p : M × N =>
          (Operator.gradFun (I := I) g f p.1,
            Operator.gradFun (I := J) h k p.2)) x (X x.1, Y x.2) =
      (A x.1, B x.2)
    simpa only [A, B] using
      Connection.leviCivita_prod (I := I) (J := J) g h
      X (fun p => Operator.gradFun (I := I) g f p)
      Y (fun p => Operator.gradFun (I := J) h k p)
      hX hgradM hY hgradN x
  have hfstConn : mfderiv (I.prod J) I Prod.fst x
      (productLift (I := I) (J := J) A B x) = A x.1 := by
    rw [productLift_apply, mfderiv_fst]
    rfl
  have hsndConn : mfderiv (I.prod J) J Prod.snd x
      (productLift (I := I) (J := J) A B x) = B x.2 := by
    rw [productLift_apply, mfderiv_snd]
    rfl
  have hfstv : mfderiv (I.prod J) I Prod.fst x v = vM := by
    rw [mfderiv_fst]
    rfl
  have hsndv : mfderiv (I.prod J) J Prod.snd x v = vN := by
    rw [mfderiv_snd]
    rfl
  rw [Connection.hessFun_eq_cov_grad (I := I.prod J) (g.prod h) hF x u v]
  rw [Connection.hessFun_eq_cov_grad (I := I) g f.contMDiff x.1 uM vM]
  rw [Connection.hessFun_eq_cov_grad (I := J) h k.contMDiff x.2 uN vN]
  rw [hconn, SmoothRiemannianMetric.prod_inner_mfderiv,
    hfstConn, hsndConn, hfstv, hsndv]
  change g.inner x.1
      ((Connection.leviCivitaConnection (I := I) g).toFun
        (fun p => Operator.gradFun (I := I) g f p) x.1 (X x.1)) vM +
    h.inner x.2
      ((Connection.leviCivitaConnection (I := J) h).toFun
        (fun p => Operator.gradFun (I := J) h k p) x.2 (Y x.2)) vN = _
  rw [hXx, hYx]

theorem Operator.laplacian_prod
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : C^∞⟮I, M; Real⟯) (k : C^∞⟮J, N; Real⟯) (x : M × N) :
    Operator.laplacian (Connection.leviCivitaConnection (g.prod h)) (g.prod h)
        (fun q : M × N => f q.1 + k q.2) x =
      Operator.laplacian (Connection.leviCivitaConnection g) g f x.1 +
        Operator.laplacian (Connection.leviCivitaConnection h) h k x.2 := by
  let Pf : M × N → Real := fun q => f q.1 + k q.2
  have hPf : ContMDiff (I.prod J) 𝓘(Real) ∞ Pf :=
    (f.contMDiff.comp contMDiff_fst).add (k.contMDiff.comp contMDiff_snd)
  let Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun y => Operator.gradFun (I := I) g f y,
      Operator.WithBoundary.gradFun_contMDiff_total (I := I) g f.contMDiff⟩
  let W : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) :=
    ⟨fun y => Operator.gradFun (I := J) h k y,
      Operator.WithBoundary.gradFun_contMDiff_total (I := J) h k.contMDiff⟩
  have hgrad : (fun p : M × N => Operator.gradientFun (I := I.prod J) (g.prod h) Pf p) =
      fun p : M × N => (Z p.1, W p.2) := by
    funext p
    rw [Connection.gradient_eq_gradFun]
    exact Operator.gradFun_prod (I := I) (J := J) g h f k p
  have hprod : ∀ v : TangentSpace (I.prod J) x,
      (Connection.leviCivitaConnection (I := I.prod J) (g.prod h)).toFun
          (fun p : M × N => (Z p.1, W p.2)) x v =
        ((Connection.leviCivitaConnection (I := I) g).toFun Z x.1 v.1,
          (Connection.leviCivitaConnection (I := J) h).toFun W x.2 v.2) := by
    intro v
    exact Connection.leviCivita_productVectorField_apply g h Z W x v
  have hclm :
      (Connection.leviCivitaConnection (I := I.prod J) (g.prod h)).toFun
          (fun p : M × N => (Z p.1, W p.2)) x =
        ((Connection.leviCivitaConnection (I := I) g).toFun Z x.1).prodMap
          ((Connection.leviCivitaConnection (I := J) h).toFun W x.2) := by
    ext v
    exact hprod v
  have hlap :
      Operator.laplacian (Connection.leviCivitaConnection (I := I.prod J) (g.prod h))
          (g.prod h) Pf x =
        Operator.laplacian (Connection.leviCivitaConnection (I := I) g) g f x.1 +
          Operator.laplacian (Connection.leviCivitaConnection (I := J) h) h k x.2 := by
    change LinearMap.trace Real (TangentSpace (I.prod J) x)
        ((Connection.leviCivitaConnection (I := I.prod J) (g.prod h)).toFun
          (fun p : M × N => Operator.gradientFun (I := I.prod J) (g.prod h) Pf p) x).toLinearMap =
      LinearMap.trace Real (TangentSpace I x.1)
          ((Connection.leviCivitaConnection (I := I) g).toFun Z x.1).toLinearMap +
        LinearMap.trace Real (TangentSpace J x.2)
          ((Connection.leviCivitaConnection (I := J) h).toFun W x.2).toLinearMap
    rw [hgrad]
    rw [hclm]
    change LinearMap.trace Real (E × F)
        (LinearMap.prodMap
          ((Connection.leviCivitaConnection (I := I) g).toFun Z x.1).toLinearMap
          ((Connection.leviCivitaConnection (I := J) h).toFun W x.2).toLinearMap) =
      LinearMap.trace Real E
          ((Connection.leviCivitaConnection (I := I) g).toFun Z x.1).toLinearMap +
        LinearMap.trace Real F
          ((Connection.leviCivitaConnection (I := J) h).toFun W x.2).toLinearMap
    exact LinearMap.trace_prodMap' _ _
  exact hlap

section EuclideanProductCoordinate

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

private theorem euclidean_coordinate_hessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E] [FiniteDimensional Real E]
    (ℓ : E →L[Real] Real) (x : E) :
    Operator.hessFun (I := 𝓘(Real, E)) (euclideanMetric (E := E)) ℓ x = 0 := by
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(Real, E)) x)
  intro i
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(Real, E)) x)
  intro j
  rw [Operator.hessFun_basis_apply, Operator.chartHessianTensor_def,
    Operator.chartIteratedPartialDeriv_def]
  have heq : scalarOnE (I := 𝓘(Real, E)) x ℓ = ℓ := by
    funext y
    rw [scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  rw [heq]
  simp_rw [chartChristoffel_euclideanMetric]
  have hfirst : partialDeriv (E := E) j ℓ = fun _ : E => ℓ (chartModelBasis E j) := by
    funext y
    unfold partialDeriv
    rw [ℓ.fderiv]
  rw [hfirst]
  simp [partialDeriv]

theorem Operator.hessFun_euclideanProduct_coordinate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E] [FiniteDimensional Real E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [FiniteDimensional Real F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners Real F H} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
    (h : SmoothRiemannianMetric J N) (ℓ : E →L[Real] Real) (x : E × N) :
    Operator.hessFun (I := (𝓘(Real, E)).prod J) ((euclideanMetric (E := E)).prod h)
      (fun p : E × N => ℓ p.1) x = 0 := by
  let f : C^∞⟮𝓘(Real, E), E; Real⟯ := ⟨ℓ, ℓ.contDiff.contMDiff⟩
  let k : C^∞⟮J, N; Real⟯ := ⟨fun _ : N => 0, contMDiff_const⟩
  have hzero : Operator.hessFun (I := J) h (fun _ : N => (0 : Real)) x.2 = 0 := by
    change Operator.hessFun (I := J) h (0 : N → Real) x.2 = 0
    have hh := congrFun (Operator.hessFun_smul h 0 (fun _ : N => (1 : Real))) x.2
    simpa using hh
  ext u v
  have hh := Operator.hessFun_prod (euclideanMetric (E := E)) h f k x u v
  change Operator.hessFun ((euclideanMetric (E := E)).prod h)
      (fun p : E × N => ℓ p.1 + 0) x u v =
    Operator.hessFun (euclideanMetric (E := E)) ℓ x.1 u.1 v.1 +
      Operator.hessFun h (fun _ : N => (0 : Real)) x.2 u.2 v.2 at hh
  simp only [add_zero] at hh
  rw [hh, euclidean_coordinate_hessian, hzero]
  change (0 : Real) + 0 = 0
  exact zero_add 0

end EuclideanProductCoordinate

end DifferentialGeometry.Geometry
