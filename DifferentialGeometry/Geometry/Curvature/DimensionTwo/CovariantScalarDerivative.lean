module

public import DifferentialGeometry.Geometry.Metric.MetricCovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRmAlgebra
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

def gG (g : SmoothRiemannianMetric I M) {x : M} (v : Fin 4 → TangentSpace I x) : ℝ :=
  g.inner x (v 0) (v 3) * g.inner x (v 1) (v 2) - g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3)

omit [CompactSpace M] in
theorem metricRm04_apply_of_finrank_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (x : M) (v : Fin 4 → TangentSpace I x) :
    metricRm04 g x v = metricScalarAt g x / 2 * gG g v := by
  have hv : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
    funext i; fin_cases i <;> rfl
  have h := metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hdim x (v 0) (v 1) (v 2) (v 3)
  rw [metricRm04StandardAt, tensor04StandardAt, ← hv] at h
  rw [metricRm04_apply, h]
  rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem mvfderiv_inner_sections (g : SmoothRiemannianMetric I M)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) (x : M)
    (w : TangentSpace I x) :
    mvfderiv I (fun y => g.inner y (Y y) (Z y)) x w =
      g.inner x ((leviCivitaConnection g) (fun y => Y y) x w) (Z x) +
        g.inner x (Y x) ((leviCivitaConnection g) (fun y => Z y) x w) := by
  have hY : MDiffAt (T% (fun y => Y y)) x := (Y.contMDiff x).mdifferentiableAt (by simp)
  have hZ : MDiffAt (T% (fun y => Z y)) x := (Z.contMDiff x).mdifferentiableAt (by simp)
  have h := leviCivitaConnection_isMetricCompatible g hY hZ (mem_univ x) w
  exact h

omit [CompactSpace M] in
theorem covStep_metricRm04_apply_of_finrank_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (hR : ContMDiff I 𝓘(ℝ, ℝ) ∞ (metricScalarAt g)) (x : M)
    (w : TangentSpace I x) (v : Fin 4 → TangentSpace I x) :
    covStep g 4 (metricRm04 g) x (Fin.cons w v) =
      mvfderiv I (metricScalarAt g) x w / 2 * gG g v := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x w
  choose V hV using fun a : Fin 4 => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v a)
  have hv : v = fun q => V q x := funext fun q => (hV q).symm
  subst hv hX
  rw [covStep_eval_smooth_slots]
  set R := metricScalarAt g with hRdef
  set p : Fin 4 → Fin 4 → M → ℝ := fun i j y => g.inner y (V i y) (V j y) with hp
  set W : Fin 4 → TangentSpace I x := fun q =>
    (leviCivitaConnection g) (fun y => V q y) x (X x) with hW
  have hpd : ∀ i j, MDiffAt (p i j) x := fun i j =>
    Metric.metricInner_mdiffAt g (V i).contMDiff (V j).contMDiff x
  have hpv : ∀ i j, mvfderiv I (p i j) x (X x) =
      g.inner x (W i) (V j x) + g.inner x (V i x) (W j) := fun i j =>
    mvfderiv_inner_sections g (V i) (V j) x (X x)
  have hRd : MDiffAt R x := (hR x).mdifferentiableAt (by simp)
  have hfun : (fun y => metricRm04 g y (fun q => V q y)) =
      fun y => (R y * (2 : ℝ)⁻¹) * (p 0 3 y * p 1 2 y - p 0 2 y * p 1 3 y) := by
    funext y
    rw [metricRm04_apply_of_finrank_two hdim]
    simp only [gG, hp, div_eq_mul_inv, hRdef]
  have hsum : ∑ q : Fin 4, metricRm04 g x (Function.update (fun b => V b x) q (W q)) =
      R x / 2 * ∑ q : Fin 4, gG g (Function.update (fun b => V b x) q (W q)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => metricRm04_apply_of_finrank_two hdim g x _
  rw [hfun, hsum]
  have hc : MDiffAt (fun _ : M => (2 : ℝ)⁻¹) x := mdifferentiableAt_const
  have hR2 : MDiffAt (fun y => R y * (2 : ℝ)⁻¹) x := hRd.mul hc
  have hQ1 : MDiffAt (fun y => p 0 3 y * p 1 2 y) x := (hpd 0 3).mul (hpd 1 2)
  have hQ2 : MDiffAt (fun y => p 0 2 y * p 1 3 y) x := (hpd 0 2).mul (hpd 1 3)
  have e1 : mvfderiv I (fun y => R y * (2 : ℝ)⁻¹ * (p 0 3 y * p 1 2 y - p 0 2 y * p 1 3 y)) x =
      (R x * (2 : ℝ)⁻¹) • mvfderiv I (fun y => p 0 3 y * p 1 2 y - p 0 2 y * p 1 3 y) x +
        (p 0 3 x * p 1 2 x - p 0 2 x * p 1 3 x) • mvfderiv I (fun y => R y * (2 : ℝ)⁻¹) x :=
    mvfderiv_fun_mul hR2 (hQ1.sub hQ2)
  have e2 : mvfderiv I (fun y => R y * (2 : ℝ)⁻¹) x =
      R x • mvfderiv I (fun _ : M => (2 : ℝ)⁻¹) x + (2 : ℝ)⁻¹ • mvfderiv I R x :=
    mvfderiv_fun_mul hRd hc
  have e3 : mvfderiv I (fun y => p 0 3 y * p 1 2 y - p 0 2 y * p 1 3 y) x =
      mvfderiv I (fun y => p 0 3 y * p 1 2 y) x - mvfderiv I (fun y => p 0 2 y * p 1 3 y) x :=
    mvfderiv_fun_sub hQ1 hQ2
  have e4 : mvfderiv I (fun y => p 0 3 y * p 1 2 y) x =
      p 0 3 x • mvfderiv I (p 1 2) x + p 1 2 x • mvfderiv I (p 0 3) x :=
    mvfderiv_fun_mul (hpd 0 3) (hpd 1 2)
  have e5 : mvfderiv I (fun y => p 0 2 y * p 1 3 y) x =
      p 0 2 x • mvfderiv I (p 1 3) x + p 1 3 x • mvfderiv I (p 0 2) x :=
    mvfderiv_fun_mul (hpd 0 2) (hpd 1 3)
  rw [e1, e2, e3, e4, e5, mvfderiv_const]
  simp only [add_apply, sub_apply,
    smul_apply, zero_apply, smul_eq_mul, hpv,
    Fin.sum_univ_four, gG, Function.update_apply]
  simp only [hp]
  norm_num
  ring

private def slotsEquiv4 : (Fin 4 → Fin 2) ≃ (((Fin 2 × Fin 2) × Fin 2) × Fin 2) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := ![p.1.1.1, p.1.1.2, p.1.2, p.2]
  left_inv f := by
    funext a
    fin_cases a <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    rfl

private theorem sum_fin_cons {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → ℝ) :
    ∑ J, F J = ∑ a, ∑ J : Fin n → α, F (Fin.cons a J) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
private theorem sum_gG_sq (g : SmoothRiemannianMetric I M) {x : M}
    (e : Module.Basis (Fin 2) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin 2, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ J : Fin 4 → Fin 2, gG g (fun a => e (J a)) ^ 2 = 4 := by
  rw [Fintype.sum_equiv slotsEquiv4 _
    (fun p => gG g (fun a => e (![p.1.1.1, p.1.1.2, p.1.2, p.2] a)) ^ 2)
    (fun J => by
      congr 2
      funext a
      fin_cases a <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, gG, horth]
  norm_num

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
private theorem inner_self_eq_sum_sq (g : SmoothRiemannianMetric I M) {x : M}
    (e : Module.Basis (Fin 2) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin 2, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (u : TangentSpace I x) :
    g.inner x u u = ∑ a : Fin 2, g.inner x u (e a) ^ 2 := by
  have hr : ∀ a, g.inner x u (e a) = e.repr u a := by
    intro a
    rw [inner_eq_sum_repr_of_orthonormal g e horth u (e a)]
    fin_cases a <;> simp [Module.Basis.repr_self]
  rw [inner_eq_sum_repr_of_orthonormal g e horth u u, Fin.sum_univ_two, hr, hr]
  ring

omit [CompactSpace M] in
theorem normSq0S_covStep_metricRm04_of_finrank_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (hR : ContMDiff I 𝓘(ℝ, ℝ) ∞ (metricScalarAt g)) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (4 + 1) (covStep g 4 (metricRm04 g) x) =
      g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g (metricScalarAt g) x) := by
  obtain ⟨e, horth⟩ := exists_orthonormalBasis_of_finrank_two g x hdim
  rw [normSq0S_identity_eq_sum_sq g x (4 + 1) e (metricInverseInBasis_of_orthonormal g e horth),
    sum_fin_cons, inner_self_eq_sum_sq g e horth]
  have hcomp : ∀ (a : Fin 2) (J : Fin 4 → Fin 2),
      TensorField.Coordinates.component0S e (covStep g 4 (metricRm04 g) x) (Fin.cons a J) =
        mvfderiv I (metricScalarAt g) x (e a) / 2 * gG g (fun b => e (J b)) := by
    intro a J
    rw [TensorField.Coordinates.component0S_apply, ← covStep_metricRm04_apply_of_finrank_two hdim g hR x]
    congr 1
    funext b
    refine Fin.cases rfl (fun i => rfl) b
  simp_rw [hcomp, mul_pow, ← Finset.mul_sum, sum_gG_sq g e horth, inner_gradientFun]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section Tower

end Tower

end DifferentialGeometry.Geometry
