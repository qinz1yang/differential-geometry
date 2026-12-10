module

public import DifferentialGeometry.Analysis.Convex.Concavity
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Comparison.Hessian.Radial
public section

open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Hessian



open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem eq_on_geodesic_of_hessFun_nonpos_of_bddBelow
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hH : ∀ x, ∀ v : TangentSpace I x, hessFun g f x v v ≤ 0)
    (hbounded : BddBelow (range f))
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hgeo : IsGeodesic g c) (a b : ℝ) : f (c a) = f (c b) := by
  have hfc : ContDiff ℝ ∞ (f ∘ c) := contMDiff_iff_contDiff.mp (hf.comp hc)
  have hsecond (t : ℝ) : deriv (deriv (f ∘ c)) t ≤ 0 := by
    have heq := deriv2_comp_geo_on g isOpen_univ hf.contMDiffOn hc hgeo
      (t := t) (mem_univ (c t))
    change deriv (deriv (f ∘ c)) t = hessFun g f (c t)
      (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) at heq
    rw [heq]
    exact hH _ _
  have hbound : BddBelow (range (f ∘ c)) :=
    hbounded.mono (range_comp_subset_range c f)
  exact eq_of_deriv2_nonpos_of_bddBelow (hfc.differentiable (by simp))
    ((ContDiff.iterate_deriv 1 hfc).differentiable (by simp)) hsecond hbound a b

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem eq_of_hessFun_nonpos_of_bddBelow_of_complete
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hH : ∀ x, ∀ v : TangentSpace I x, hessFun g f x v v ≤ 0)
    (hbounded : BddBelow (range f)) (p q : M) : f p = f q := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton M := DifferentialGeometry.subsingleton_of_preconnected_of_finrank_eq_zero I hdim
    exact congrArg f (Subsingleton.elim p q)
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : T2Space (TangentBundle I M) := inferInstance
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  obtain ⟨v, hv, -⟩ :=
    Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing g hEnorm p q
  have h := eq_on_geodesic_of_hessFun_nonpos_of_bddBelow g hf hH hbounded
    (intrinsicGeodesic_contMDiff g hEnorm p v)
    (intrinsicGeodesic_isGeodesic g hEnorm p v) 0 1
  simpa only [intrinsicGeodesic_zero, ← expMapIntrinsic_def, hv] using h

theorem eq_of_hessFun_nonpos_of_positive_of_complete
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hH : ∀ x, ∀ v : TangentSpace I x, hessFun g f x v v ≤ 0)
    (hpos : ∀ x, 0 < f x) (p q : M) : f p = f q := by
  apply eq_of_hessFun_nonpos_of_bddBelow_of_complete g hcomplete hf hH ?_ p q
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hpos x).le



end DifferentialGeometry.Geometry.Comparison.Hessian

section HessianRadialMinimizing

set_option autoImplicit false

open DifferentialGeometry.Geometry.Comparison.Hessian (branchHess_perp_le_of_minimizing)
open DifferentialGeometry.Geometry.Comparison.Hessian (branchHess_perp_radial_eq_zero)
open DifferentialGeometry.Geometry.Comparison.Hessian (branchHess_symm)

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem radialProjection_square_cancel (x L : Real) (hL : L ≠ 0) :
    (x / L ^ 2) ^ 2 * L ^ 2 = x ^ 2 / L ^ 2 := by
  field_simp [hL]

theorem branchHess_le_perpendicular_sq_of_minimizing
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (L : Real)
    (B : Exponential.Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈
      B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      Variation.Curve.arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        Variation.Curve.arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      metricRm04At (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) ∈
        DifferentialGeometry.tensor04SectionalNonnegativeCone
          (I := I) (M := M))
    (Y : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)) :
    let q := intrinsicGeodesic (I := I) g hEnorm p (L • u) 1
    let V := curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p (L • u)) 1
    hessFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q Y Y ≤
      (g.inner q Y Y - (g.inner q V Y) ^ 2 / L ^ 2) / L := by
  dsimp only
  let v : TangentSpace I p := L • u
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p v
  let q : M := γ 1
  let V : TangentSpace I q := curveVelocity (I := I) γ 1
  let Hess := hessFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q
  have hv : 0 < g.inner p v v := by
    dsimp only [v]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p L u, hu]
    positivity
  have hVsq : g.inner q V V = L ^ 2 := by
    calc
      g.inner q V V = g.inner p v v := by
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v 1
      _ = L ^ 2 := by
        dsimp only [v]
        rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p L u, hu, mul_one]
  let a : Real := g.inner q V Y / L ^ 2
  let Z : TangentSpace I q := Y - a • V
  have hZperp : g.inner q V Z = 0 := by
    dsimp only [Z, a]
    rw [map_sub, map_smul, smul_eq_mul, hVsq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne'), sub_self]
  have hsec' : ∀ t ∈ Set.Icc (0 : Real) L,
      ∀ W : TangentSpace I
          (intrinsicGeodesic (I := I) g hEnorm p u t),
        0 ≤ metricRm04StandardAt (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) W
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t) W := by
    intro t ht W
    exact
      (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
        (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm p u t)).mp
          (hsec t ht) W
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
  have hZbound : Hess Z Z ≤ g.inner q Z Z / L := by
    simpa only [Hess, q, γ, v] using
      branchHess_perp_le_of_minimizing (I := I) g hEnorm p u L B
        hL hu hsrc hmin hsec' Z hZperp
  have hZV : Hess Z V = 0 := by
    simpa only [Hess, q, γ, v, V] using
      branchHess_perp_radial_eq_zero (I := I) g hEnorm p v B hv hsrc Z hZperp
  have hsymm : Hess Z V = Hess V Z := by
    simpa only [Hess, q, γ, v, V] using
      branchHess_symm (I := I) g hEnorm p v B hv hsrc Z V
  have hVZ : Hess V Z = 0 := hsymm.symm.trans hZV
  have hsrcv : (v : E) ∈ B.hom.source := by
    exact hsrc
  have hVV : Hess V V = 0 := by
    simpa only [Hess, q, γ, v, V] using
      Comparison.Laplacian.branchHess_radial (I := I) B (u := v) hsrcv hv
  have hYdecomp : Y = Z + a • V := by
    exact (sub_add_cancel Y (a • V)).symm
  have hHZaV : Hess Z (a • V) = 0 := by
    calc
      Hess Z (a • V) = a • Hess Z V := (Hess Z).map_smul a V
      _ = 0 := by rw [hZV, smul_zero]
  have hHaVZ : Hess (a • V) Z = 0 := by
    calc
      Hess (a • V) Z = a • Hess V Z := LinearMap.map_smul₂ Hess a V Z
      _ = 0 := by rw [hVZ, smul_zero]
  have hHaVaV : Hess (a • V) (a • V) = 0 := by
    calc
      Hess (a • V) (a • V) = a • Hess V (a • V) :=
        LinearMap.map_smul₂ Hess a V (a • V)
      _ = a • (a • Hess V V) := by rw [(Hess V).map_smul]
      _ = 0 := by rw [hVV, smul_zero, smul_zero]
  have hHdecomp : Hess Y Y = Hess Z Z := by
    rw [hYdecomp]
    have hleft := LinearMap.map_add₂ Hess Z (a • V) (Z + a • V)
    have hrightZ := (Hess Z).map_add Z (a • V)
    have hrightaV := (Hess (a • V)).map_add Z (a • V)
    calc
      Hess (Z + a • V) (Z + a • V) =
          (Hess Z Z + Hess Z (a • V)) +
            (Hess (a • V) Z + Hess (a • V) (a • V)) :=
        hleft.trans
          (congrArg₂ (fun x y : Real => x + y) hrightZ hrightaV)
      _ = Hess Z Z := by rw [hHZaV, hHaVZ, hHaVaV, add_zero, add_zero, add_zero]
  have hZVinner : g.inner q Z V = 0 := by
    rw [g.symm q]
    exact hZperp
  have hGZaV : g.inner q Z (a • V) = 0 := by
    calc
      g.inner q Z (a • V) = a • g.inner q Z V :=
        (g.inner q Z).map_smul a V
      _ = 0 := by rw [hZVinner, smul_zero]
  have hGaVZ : g.inner q (a • V) Z = 0 := by
    calc
      g.inner q (a • V) Z = a • g.inner q V Z :=
        ContinuousLinearMap.map_smul₂ (g.inner q) a V Z
      _ = 0 := by rw [hZperp, smul_zero]
  have hGaVaV :
      g.inner q (a • V) (a • V) = a ^ 2 * g.inner q V V := by
    rw [ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul,
      smul_eq_mul]
    change a * (a * g.inner q V V) = a ^ 2 * g.inner q V V
    rw [pow_two, mul_assoc]
  have hnorm :
      g.inner q Y Y = g.inner q Z Z + a ^ 2 * g.inner q V V := by
    rw [hYdecomp]
    have hleft :=
      ContinuousLinearMap.map_add₂ (g.inner q) Z (a • V) (Z + a • V)
    have hrightZ := (g.inner q Z).map_add Z (a • V)
    have hrightaV := (g.inner q (a • V)).map_add Z (a • V)
    calc
      g.inner q (Z + a • V) (Z + a • V) =
          (g.inner q Z Z + g.inner q Z (a • V)) +
            (g.inner q (a • V) Z + g.inner q (a • V) (a • V)) :=
        hleft.trans
          (congrArg₂ (fun x y : Real => x + y) hrightZ hrightaV)
      _ = g.inner q Z Z + a ^ 2 * g.inner q V V := by
        rw [hGZaV, hGaVZ, hGaVaV, add_zero, zero_add]
  have hnorm_exact :
      g.inner q Z Z = g.inner q Y Y - (g.inner q V Y) ^ 2 / L ^ 2 := by
    rw [hnorm, hVsq]
    dsimp only [a]
    rw [radialProjection_square_cancel _ _ hL.ne']
    exact (add_sub_cancel_right _ _).symm
  calc
    Hess Y Y = Hess Z Z := hHdecomp
    _ ≤ g.inner q Z Z / L := hZbound
    _ = (g.inner q Y Y - (g.inner q V Y) ^ 2 / L ^ 2) / L := by rw [hnorm_exact]

theorem branchHess_le_gradient_sq_of_minimizing
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (L : Real)
    (B : Exponential.Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈
      B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      Variation.Curve.arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        Variation.Curve.arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      metricRm04At (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) ∈
        DifferentialGeometry.tensor04SectionalNonnegativeCone
          (I := I) (M := M))
    (Y : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm p (L • u) 1)) :
    let q := intrinsicGeodesic (I := I) g hEnorm p (L • u) 1
    hessFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q Y Y ≤
      (g.inner q Y Y -
        (g.inner q Y (gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q)) ^ 2) / L := by
  dsimp only
  let q := intrinsicGeodesic (I := I) g hEnorm p (L • u) 1
  let V := curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p (L • u)) 1
  have hv : 0 < g.inner p (L • u) (L • u) := by
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p L u, hu]
    positivity
  have hroot : Real.sqrt (g.inner p (L • u) (L • u)) = L := by
    rw [Exponential.sqrt_gInner_smul_self (I := I) g p hL.le u, hu, Real.sqrt_one, mul_one]
  have hgrad : gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q = L⁻¹ • V := by
    have h := Exponential.Inverse.grad_branchRadius (I := I) B hsrc hv
    rw [hroot] at h
    convert! h using 1
  have hpair : g.inner q Y (gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q) =
      g.inner q V Y / L := by
    rw [hgrad, map_smul, smul_eq_mul, g.symm q Y V, div_eq_inv_mul]
  have h := branchHess_le_perpendicular_sq_of_minimizing
    g hEnorm p u L B hL hu hsrc hmin hsec Y
  change hessFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q Y Y ≤
    (g.inner q Y Y - (g.inner q Y
      (gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) q)) ^ 2) / L
  rw [hpair, div_pow]
  exact h

end DifferentialGeometry.Geometry.Comparison.Hessian

end

end HessianRadialMinimizing
