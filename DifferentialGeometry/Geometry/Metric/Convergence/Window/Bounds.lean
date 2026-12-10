module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.Window

attribute [local instance] Fintype.ofFinite


open scoped Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedDomain

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

def CurvDerivBoundOn
    (K : Set M) (p : Nat)
    (h : SmoothRiemannianMetric I M)
    (C : Real) : Prop :=
  forall x : M, x ∈ K -> CurvatureOperator.Derivatives.curvDerivNorm (I := I) p h x <= C

def CurvDerivBoundOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (p : Nat) (C : Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    CurvDerivBoundOn (I := I) K p (gSeq i t) C

def CurvDerivBoundsOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (C : Nat -> Real) : Prop :=
  forall p : Nat, CurvDerivBoundOnWindow (I := I) K β ψ gSeq p (C p)

def TwoTensorQuadBoundOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (T :
      forall _i : Nat, Real -> forall x : M,
        TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 x)
    (A : Real) : Prop :=
  0 <= A /\
    forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
      forall x : M, x ∈ K ->
        forall v : TangentSpace I x,
          |T i t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)| <=
            A * (gSeq i t).inner x v v

structure MetricLogDerivativeAssumptions
    (K : Set M) (β ψ t0 : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (T :
      forall _i : Nat, Real -> forall x : M,
        TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 x)
    (A : Real) : Prop where
  quad_bound : TwoTensorQuadBoundOnWindow (I := I) K β ψ gSeq T A
  metric_deriv :
    forall i : Nat, forall x : M, x ∈ K ->
      forall v : TangentSpace I x, v ≠ 0 ->
        forall t : Real, t ∈ Set.Icc β ψ ->
          HasDerivAt
            (fun s : Real => (gSeq i s).inner x v v)
            ((-2 : Real) * T i t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v))
            t
  log_integrable :
    forall i : Nat, forall x : M, x ∈ K ->
      forall v : TangentSpace I x, v ≠ 0 ->
        forall t : Real, t ∈ Set.Icc β ψ ->
          IntervalIntegrable
            (fun s : Real =>
              ((-2 : Real) * T i s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)) /
                (gSeq i s).inner x v v)
            MeasureTheory.volume t0 t

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricUniformEquivalentOnWindow_of_log_derivative_bound
    (K : Set M) (β ψ t0 C A : Real)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (T :
      forall _i : Nat, Real -> forall x : M,
        TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 x)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hC : 1 <= C)
    (hequiv0 :
      forall i : Nat,
        Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) K gRef (gSeq i t0) C)
    (hlog : MetricLogDerivativeAssumptions (I := I) K β ψ t0 gSeq T A) :
    Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq
      (fun t : Real => Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor C A t t0) := by
  intro i t ht
  refine ⟨?_, ?_⟩
  · have harg_nonneg : 0 <= 2 * A * |t - t0| := by
      nlinarith [hlog.quad_bound.1, abs_nonneg (t - t0)]
    have hexp : 1 <= Real.exp (2 * A * |t - t0|) :=
      Real.one_le_exp harg_nonneg
    have hprod : 0 <= (C - 1) * (Real.exp (2 * A * |t - t0|) - 1) :=
      mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hexp)
    change 1 <= C * Real.exp (2 * A * |t - t0|)
    nlinarith
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp
  have hwindow : Set.uIcc t0 t ⊆ Set.Icc β ψ :=
    Set.uIcc_subset_Icc ht0 ht
  let f : Real -> Real := fun s => (gSeq i s).inner x v v
  let f' : Real -> Real :=
    fun s => (-2 : Real) * T i s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)
  have hf_pos : forall s : Real, s ∈ Set.uIcc t0 t -> 0 < f s := by
    intro s _hs
    exact (gSeq i s).pos x v hv
  have hf_deriv :
      forall s : Real, s ∈ Set.uIcc t0 t -> HasDerivAt f (f' s) s := by
    intro s hs
    exact hlog.metric_deriv i x hx v hv s (hwindow hs)
  have hA : 0 <= A := hlog.quad_bound.1
  have hbound :
      forall s : Real, s ∈ Set.uIcc t0 t -> |f' s / f s| <= 2 * A := by
    intro s hs
    have hswin : s ∈ Set.Icc β ψ := hwindow hs
    have hquad := hlog.quad_bound.2 i s hswin x hx v
    have hden_pos : 0 < f s := hf_pos s hs
    have hnum :
        |(-2 : Real) * T i s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)| <=
          2 * (A * f s) := by
      calc
        |(-2 : Real) * T i s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)|
            = 2 * |T i s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v v)| := by
              rw [abs_mul]
              norm_num
        _ <= 2 * (A * f s) :=
              mul_le_mul_of_nonneg_left hquad (by norm_num)
    calc
      |f' s / f s|
          = |f' s| / f s := by
            rw [abs_div, abs_of_pos hden_pos]
      _ <= (2 * (A * f s)) / f s :=
            div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ = 2 * A := by
            field_simp [hden_pos.ne']
  have hscalar :
      Real.exp (-(2 * A) * |t - t0|) * f t0 <= f t /\
        f t <= Real.exp ((2 * A) * |t - t0|) * f t0 :=
    Variation.exp_bounds_of_log_deriv_bound f f' hf_pos hf_deriv hbound
  have h0 := (hequiv0 i).2 x hx v
  constructor
  · have hlow0 : C⁻¹ * gRef.inner x v v <= f t0 := h0.1
    have hlow_exp :
        Real.exp (-(2 * A) * |t - t0|) *
            (C⁻¹ * gRef.inner x v v) <=
          Real.exp (-(2 * A) * |t - t0|) * f t0 :=
      mul_le_mul_of_nonneg_left hlow0 (le_of_lt (Real.exp_pos _))
    calc
      (Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor C A t t0)⁻¹ * gRef.inner x v v
          = Real.exp (-(2 * A) * |t - t0|) *
              (C⁻¹ * gRef.inner x v v) := by
            have hCne : C ≠ 0 := by nlinarith
            change (C * Real.exp (2 * A * |t - t0|))⁻¹ * gRef.inner x v v =
              Real.exp (-(2 * A) * |t - t0|) * (C⁻¹ * gRef.inner x v v)
            rw [show -(2 * A) * |t - t0| = -(2 * A * |t - t0|) by ring,
              Real.exp_neg]
            field_simp [hCne, Real.exp_ne_zero]
      _ <= Real.exp (-(2 * A) * |t - t0|) * f t0 := hlow_exp
      _ <= f t := hscalar.1
  · have hhigh0 : f t0 <= C * gRef.inner x v v := h0.2
    have hhigh_exp :
        Real.exp ((2 * A) * |t - t0|) * f t0 <=
          Real.exp ((2 * A) * |t - t0|) *
            (C * gRef.inner x v v) :=
      mul_le_mul_of_nonneg_left hhigh0 (le_of_lt (Real.exp_pos _))
    calc
      f t <= Real.exp ((2 * A) * |t - t0|) * f t0 := hscalar.2
      _ <= Real.exp ((2 * A) * |t - t0|) *
          (C * gRef.inner x v v) := hhigh_exp
      _ = Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor C A t t0 * gRef.inner x v v := by
          change Real.exp ((2 * A) * |t - t0|) * (C * gRef.inner x v v) =
            C * Real.exp (2 * A * |t - t0|) * gRef.inner x v v
          ring

structure MetricWindowBoundsAssumptions
    (K : Set M) (β ψ t0 : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  compact : IsCompact K
  t0_mem : t0 ∈ Set.Icc β ψ
  equivC : Real
  equiv_at_t0 :
    forall i : Nat,
      Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) K gRef (gSeq i t0) equivC
  metricC : Nat -> Real
  metricC_nonneg : forall p : Nat, 0 <= metricC p
  metric_at_t0 :
    Convergence.CovariantDerivative.Bounds.MetricCovDerivBoundsAtTimeOn (I := I) K t0 gSeq gRef metricC
  curvC : Nat -> Real
  curvC_nonneg : forall p : Nat, 0 <= curvC p
  curv_on_window :
    CurvDerivBoundsOnWindow (I := I) K β ψ gSeq curvC

structure MetricSpatialWindowBounds
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  B : Real -> Real
  equiv_on_window :
    Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B
  metricC : Nat -> Real
  metric_on_window :
    Convergence.CovariantDerivative.Bounds.MetricCovDerivBoundsOnWindow (I := I) K β ψ gSeq gRef metricC

structure MetricSpatialOrderWindowBounds
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  B : Real -> Real
  equiv_on_window :
    Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B
  orderC : Nat -> Real
  orderC_nonneg : forall a : Nat, 0 <= orderC a
  order_on_window :
    forall a : Nat,
      Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a
        (orderC a)

noncomputable def metricSpatialWindowBounds
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (H : MetricSpatialOrderWindowBounds (I := I) K β ψ gSeq gRef) :
    MetricSpatialWindowBounds (I := I) K β ψ gSeq gRef where
  B := H.B
  equiv_on_window := H.equiv_on_window
  metricC := Convergence.CovariantDerivative.Bounds.metricCovCumulativeConstant H.orderC
  metric_on_window :=
    Convergence.CovariantDerivative.metricCovBoundsWindow_of_orderBounds (I := I) K β ψ gSeq gRef
      H.orderC H.orderC_nonneg H.order_on_window

noncomputable def metricMixedDeriv
    (p q : Nat) (h : Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (x : M) (t : Real) :
    TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (p + 2) x :=
  let F :=
    TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (p + 2) x
  let Dfiber := TensorInner.FiberMetric.tensor0SMetricData (I := I) gRef x (p + 2)
  letI : PreInnerProductSpace.Core Real F := Dfiber.toCore.toCore
  letI : SeminormedAddCommGroup F :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := Real) (F := F)
  letI : InnerProductSpace.Core Real F := Dfiber.toCore
  letI : NormedAddCommGroup F :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := Real) (F := F)
  letI : NormedSpace Real F :=
    InnerProductSpace.Core.toNormedSpace (𝕜 := Real) (F := F)
  iteratedDeriv (𝕜 := Real) (F := F) q
    (fun s : Real => Convergence.CovariantDerivative.metricCovDeriv (I := I) (h s) gRef p x) t

noncomputable def metricMixedDerivNorm
    (p q : Nat) (h : Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (x : M) (t : Real) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
      (metricMixedDeriv (I := I) p q h gRef x t))

omit [SigmaCompactSpace M] in
@[simp]
theorem metricMixedDerivNorm_zero
    (p : Nat) (h : Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (x : M) (t : Real) :
    metricMixedDerivNorm (I := I) p 0 h gRef x t =
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (h t) gRef x := by
  simp [metricMixedDerivNorm, metricMixedDeriv, Convergence.CovariantDerivative.Bounds.metricCovDerivNorm]

def MetricMixedDerivBoundOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (p q : Nat) (C : Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    forall x : M, x ∈ K ->
      metricMixedDerivNorm (I := I) p q (gSeq i) gRef x t <= C

def MetricMixedDerivBoundsOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Nat -> Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    forall p q : Nat,
      forall a : Nat, a <= p ->
        forall b : Nat, b <= q ->
          forall x : M, x ∈ K ->
            metricMixedDerivNorm (I := I) a b (gSeq i) gRef x t <= C p q

omit [SigmaCompactSpace M] in
theorem metricMixedWindow_of_pointwise
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (p q : Nat) (C : Real)
    (hpoint :
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          metricMixedDerivNorm (I := I) p q (gSeq i) gRef x t <= C) :
    MetricMixedDerivBoundOnWindow (I := I) K β ψ gSeq gRef p q C := by
  intro i t ht x hx
  exact hpoint i t ht x hx

omit [SigmaCompactSpace M] in
theorem metricMixedZeroWindow_of_spatial
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (a : Nat) (C : Real)
    (h :
      Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a C) :
    MetricMixedDerivBoundOnWindow (I := I) K β ψ gSeq gRef a 0 C := by
  refine metricMixedWindow_of_pointwise (I := I) K β ψ gSeq gRef a 0 C ?_
  intro i t ht x hx
  simpa using h i t ht x hx

omit [SigmaCompactSpace M] in
theorem metricMixedBoundsWindow_of_pointwise
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Nat -> Real)
    (hpoint :
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall p q : Nat,
          forall a : Nat, a <= p ->
            forall b : Nat, b <= q ->
              forall x : M, x ∈ K ->
                metricMixedDerivNorm (I := I) a b (gSeq i) gRef x t <= C p q) :
    MetricMixedDerivBoundsOnWindow (I := I) K β ψ gSeq gRef C := by
  intro i t ht p q a ha b hb x hx
  exact hpoint i t ht p q a ha b hb x hx

def MetricMixedDerivOneEvolutionOn
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (p : Nat)
    (nablaRic :
      Nat -> Real -> (x : M) ->
        TensorField.Tensor0SSpace
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (p + 2) x) :
    Prop :=
  forall i : Nat, forall x : M, x ∈ K -> forall t : Real, t ∈ Set.Icc β ψ ->
    metricMixedDeriv (I := I) p 1 (gSeq i) gRef x t =
      (-2 : Real) • nablaRic i t x

omit [SigmaCompactSpace M] in
theorem metricMixedDeriv_one_eq_of_evolution
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {p : Nat}
    {nablaRic :
      Nat -> Real -> (x : M) ->
        TensorField.Tensor0SSpace
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (p + 2) x}
    (hmixed :
      MetricMixedDerivOneEvolutionOn (I := I) K β ψ gSeq gRef p nablaRic)
    {i : Nat} {x : M} (hx : x ∈ K) {t : Real} (ht : t ∈ Set.Icc β ψ) :
    metricMixedDeriv (I := I) p 1 (gSeq i) gRef x t =
      (-2 : Real) • nablaRic i t x := by
  exact hmixed i x hx t ht

def metricMixedOneConstant (Cpp Csp0 Cppp : Real) : Real :=
  2 * (Cpp * Csp0 + Cppp)

omit [SigmaCompactSpace M] in
theorem metricMixedOneWindow_of_ric_bound
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {p : Nat} {Csp0 : Real}
    {nablaRic :
      Nat -> Real -> (x : M) ->
        TensorField.Tensor0SSpace
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (p + 2) x}
    (Cpp Cppp : Real)
    (Cpp_nonneg : 0 <= Cpp)
    (ric_bound :
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Real.sqrt
            (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
              (nablaRic i t x)) <=
            Cpp * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i t) gRef x + Cppp)
    (hmixed :
      MetricMixedDerivOneEvolutionOn (I := I) K β ψ gSeq gRef p nablaRic)
    (hspatial :
      Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef p Csp0) :
    MetricMixedDerivBoundOnWindow (I := I) K β ψ gSeq gRef p 1
      (metricMixedOneConstant Cpp Csp0 Cppp) := by
  refine
    metricMixedWindow_of_pointwise (I := I) K β ψ gSeq gRef p 1
      (metricMixedOneConstant Cpp Csp0 Cppp) ?_
  intro i t ht x hx
  have hmixed_eq :
      metricMixedDeriv (I := I) p 1 (gSeq i) gRef x t =
        (-2 : Real) • nablaRic i t x :=
    metricMixedDeriv_one_eq_of_evolution (I := I)
      (K := K) (β := β) (ψ := ψ) (gSeq := gSeq) (gRef := gRef)
      (p := p) (nablaRic := nablaRic) hmixed hx ht
  have hnorm_eq :
      metricMixedDerivNorm (I := I) p 1 (gSeq i) gRef x t =
        2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
              (nablaRic i t x)) := by
    unfold metricMixedDerivNorm
    rw [hmixed_eq]
    rw [TensorInner.Tensor0S.sqrt_normSq0S_smul]
    norm_num
  have hric :
      Real.sqrt
          (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
            (nablaRic i t x)) <=
        Cpp * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i t) gRef x + Cppp :=
    ric_bound i t ht x hx
  have hsp :
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i t) gRef x <= Csp0 :=
    hspatial i t ht x hx
  have hric_sp :
      Real.sqrt
          (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
            (nablaRic i t x)) <=
        Cpp * Csp0 + Cppp := by
    have hmul :
        Cpp * Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i t) gRef x <=
          Cpp * Csp0 :=
      mul_le_mul_of_nonneg_left hsp Cpp_nonneg
    exact le_trans hric (by linarith)
  have hmain :
      2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
              (nablaRic i t x)) <=
        metricMixedOneConstant Cpp Csp0 Cppp := by
    unfold metricMixedOneConstant
    exact mul_le_mul_of_nonneg_left hric_sp (by norm_num : (0 : Real) <= 2)
  simpa [hnorm_eq] using hmain

structure MetricMixedWindowBounds
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  B : Real -> Real
  equiv_on_window :
    Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B
  metricC : Nat -> Nat -> Real
  mixed_on_window :
    MetricMixedDerivBoundsOnWindow (I := I) K β ψ gSeq gRef metricC

def metricFirstOrderConstant
    (Ca Cb R timeRadius M0 : Real) : Real :=
  Real.sqrt (Cb ^ 3) *
    (2 *
      (3 * R * timeRadius +
        (3 / 2 : Real) * (Real.sqrt (Ca ^ 3) * M0)))

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
private lemma metricTensorField_eq_metricTensor0S
    [Module.Finite Real E]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x =
      metricTensor0S (I := I) g x := by
  ext v
  rw [Connection.MetricCompatibility.Tensor.metricTensorField_apply, metricTensor0S_apply]

omit [Module.Finite Real E] [SigmaCompactSpace M] in
theorem exists_uniform_zero_order_metric_covariant_derivative_bound
    [Module.Finite Real E] [IsManifold I 1 M]
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (B : Real -> Real)
    (hequiv : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 <= Bmax)
    (hBmax : forall t, t ∈ Set.Icc β ψ -> B t <= Bmax) :
    exists C : Real, forall i : Nat, forall t, t ∈ Set.Icc β ψ -> forall z, z ∈ K ->
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) 0 (gSeq i t) gRef z <= C := by
  classical
  let n : Real := Fintype.card (Fin (Module.finrank Real E))
  refine ⟨Real.sqrt (Bmax ^ 2) * Real.sqrt n, fun i t ht z hz => ?_⟩
  have hEqBt := hequiv i t ht
  have hEqMax : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) K gRef (gSeq i t) Bmax :=
    Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (I := I) hEqBt (hBmax t ht)
  have hsymm := Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) hEqMax
  have hcomp := sqrt_normSq0S_le_of_metric_equiv
    (I := I) (g := gSeq i t) (h := gRef) z 2 hBmax1
    (fun v => (hsymm.2 z hz v)) (metricTensor0S (I := I) (gSeq i t) z)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) (gSeq i t) z
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) (gSeq i t) z basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I z)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) (gSeq i t) basis hON
    intro a b
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' a b
  have hself :
      TensorInner.FiberMetric.normSq0S (I := I) (gSeq i t) z 2
          (metricTensor0S (I := I) (gSeq i t) z) = n := by
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) (gSeq i t) basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I z)))) hinv
    have hfr : Module.finrank Real (TangentSpace I z) = Module.finrank Real E := rfl
    rw [Fintype.card_fin, hfr] at hcard
    simpa only [n, Fintype.card_fin] using hcard
  have hcov :
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) 0 (gSeq i t) gRef z =
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z 2
          (metricTensor0S (I := I) (gSeq i t) z)) := by
    simp only [Convergence.CovariantDerivative.Bounds.metricCovDerivNorm, Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField]
    change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z 2
        (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (gSeq i t) z)) =
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z 2
        (metricTensor0S (I := I) (gSeq i t) z))
    rw [metricTensorField_eq_metricTensor0S]
  rw [hcov]
  exact le_trans hcomp (by rw [hself])

end FixedDomain

theorem metricCovDerivOrderBoundOn_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (K : Set N) (a : ℕ) (h gRef : SmoothRiemannianMetric I N) (C : ℝ)
    (hbound : Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) K a h gRef C)
    (Φ : M ≃ₘ⟮I, I⟯ N) {V : Set M} (hV : ∀ x ∈ V, (Φ : M → N) x ∈ K) :
    Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) V a
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) C := by
  intro x hx
  rw [Convergence.CovariantDerivative.metricCovDerivNorm_pullback (I := I) a h gRef Φ x]
  exact hbound (Φ x) (hV x hx)

theorem metricCovDerivOrderBoundOnWindow_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (K : Set N) (β ψ : ℝ) (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N)
    (gRef : SmoothRiemannianMetric I N) (a : ℕ) (C : ℝ)
    (hbound : Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a C)
    (Φ : M ≃ₘ⟮I, I⟯ N) {V : Set M} (hV : ∀ x ∈ V, (Φ : M → N) x ∈ K) :
    Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) V β ψ
      (fun i t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) a C := by
  intro i t ht
  exact metricCovDerivOrderBoundOn_pullback (I := I) K a (gSeq i t) gRef C (hbound i t ht) Φ hV


end DifferentialGeometry.Geometry.Metric.Convergence.Window
