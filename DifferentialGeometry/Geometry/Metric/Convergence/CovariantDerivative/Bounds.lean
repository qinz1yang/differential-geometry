module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Connection
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Frame
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.Basic
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

public section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

attribute [local instance] Fintype.ofFinite


open scoped Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedDomain

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
private theorem componentRS_eq_gen
    [IsManifold I 1 M]
    {Idx : Type*} [Fintype Idx] {r s : Nat} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (T : TensorField.TensorRSSpace r s I x)
    (upper : Fin r -> Idx) (lower : Fin s -> Idx) :
    TensorField.Coordinates.componentRS (I := I) basis T upper lower =
      TensorField.Coordinates.componentRSField (I := I) basis T upper lower := rfl

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem localFrameOneOfInf
    {Idx : Type*} {u : Set M}
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) :
    IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u where
  linearIndependent := hframe.linearIndependent
  generating := hframe.generating
  contMDiffOn := fun i =>
    (hframe.contMDiffOn i).of_le (by decide : (1 : WithTop ℕ∞) <= ∞)

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] in
protected theorem Bounds.MetricUniformEquivalentOn.trans
    {K : Set M} {g h f : SmoothRiemannianMetric I M} {C₁ C₂ : Real}
    (hgh : MetricUniformEquivalentOn (I := I) K g h C₁)
    (hhf : MetricUniformEquivalentOn (I := I) K h f C₂) :
    MetricUniformEquivalentOn (I := I) K g f (C₁ * C₂) := by
  obtain ⟨hC₁, hb₁⟩ := hgh
  obtain ⟨hC₂, hb₂⟩ := hhf
  have hC₁0 : (0 : Real) < C₁ := lt_of_lt_of_le one_pos hC₁
  have hC₂0 : (0 : Real) < C₂ := lt_of_lt_of_le one_pos hC₂
  refine ⟨by nlinarith, fun x hx v => ?_⟩
  obtain ⟨hg₁, hg₂⟩ := hb₁ x hx v
  obtain ⟨hh₁, hh₂⟩ := hb₂ x hx v
  constructor
  · have hstep : C₂⁻¹ * (C₁⁻¹ * g.inner x v v) ≤ C₂⁻¹ * h.inner x v v :=
      mul_le_mul_of_nonneg_left hg₁ (inv_nonneg.2 hC₂0.le)
    calc
      (C₁ * C₂)⁻¹ * g.inner x v v = C₂⁻¹ * (C₁⁻¹ * g.inner x v v) := by
        rw [mul_inv]
        ring
      _ ≤ C₂⁻¹ * h.inner x v v := hstep
      _ ≤ f.inner x v v := hh₁
  · calc
      f.inner x v v ≤ C₂ * h.inner x v v := hh₂
      _ ≤ C₂ * (C₁ * g.inner x v v) := mul_le_mul_of_nonneg_left hg₂ hC₂0.le
      _ = (C₁ * C₂) * g.inner x v v := by ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricUniformEquivalentOn_of_le
    {K : Set M} {gRef h : SmoothRiemannianMetric I M} {C C' : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (hCC' : C <= C') :
    Bounds.MetricUniformEquivalentOn (I := I) K gRef h C' := by
  constructor
  · exact le_trans hEq.1 hCC'
  · intro x hx v
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hEq.1
    have hgin_nonneg : 0 <= gRef.inner x v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact le_of_lt (gRef.pos x v hv)
    have hinv_le : C'⁻¹ <= C⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hC_pos hCC'
    constructor
    · exact le_trans
        (mul_le_mul_of_nonneg_right hinv_le hgin_nonneg)
        (hEq.2 x hx v).1
    · exact le_trans (hEq.2 x hx v).2
        (mul_le_mul_of_nonneg_right hCC' hgin_nonneg)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem Bounds.MetricUniformEquivalentOn.trans_one_add
    {K : Set M} {g h f : SmoothRiemannianMetric I M} {eps₀ eps₁ : Real}
    (hgh : MetricUniformEquivalentOn (I := I) K g h (1 + eps₀))
    (hhf : MetricUniformEquivalentOn (I := I) K h f (1 + eps₁))
    (heps₀ : 0 ≤ eps₀) (heps₀_one : eps₀ ≤ 1) (heps₁ : 0 ≤ eps₁) :
    MetricUniformEquivalentOn (I := I) K g f (1 + 3 * (eps₀ + eps₁)) := by
  have hC : (1 + eps₀) * (1 + eps₁) ≤ 1 + 3 * (eps₀ + eps₁) := by
    nlinarith [mul_le_of_le_one_left heps₁ heps₀_one]
  exact metricUniformEquivalentOn_of_le (hgh.trans hhf) hC

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricUniformEquivalentOnWindow_mono
    {K K' : Set M} {β ψ : Real} {gRef : SmoothRiemannianMetric I M}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M} {B : Real -> Real}
    (hKK : K' ⊆ K)
    (h : Bounds.MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B) :
    Bounds.MetricUniformEquivalentOnWindow (I := I) K' β ψ gRef gSeq B :=
  fun i t ht => ⟨(h i t ht).1, fun x hx v => (h i t ht).2 x (hKK hx) v⟩

omit [SigmaCompactSpace M] in
theorem covNorm_le_add
    (a : Nat) (g h gRef : SmoothRiemannianMetric I M) (x : M) :
    Bounds.metricCovDerivNorm (I := I) a g gRef x <=
      Bounds.metricCovDerivNorm (I := I) a h gRef x + metricDerivNorm (I := I) a g h gRef x := by
  simp only [Bounds.metricCovDerivNorm, metricDerivNorm, metricDiffCovDerivAt]
  have htri := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le (I := I) gRef x (a + 2)
    (metricCovDeriv (I := I) g gRef a x - metricCovDeriv (I := I) h gRef a x)
    (metricCovDeriv (I := I) h gRef a x)
  have hcancel : metricCovDeriv (I := I) g gRef a x - metricCovDeriv (I := I) h gRef a x
      + metricCovDeriv (I := I) h gRef a x = metricCovDeriv (I := I) g gRef a x :=
    sub_add_cancel _ _
  rw [hcancel] at htri
  linarith [htri]

omit [SigmaCompactSpace M] in
theorem metricCovBound_of_pointwise
    (K : Set M) (p : Nat)
    (h gRef : SmoothRiemannianMetric I M) (C : Real)
    (hC : 0 <= C)
    (hpoint :
      forall a : Nat, a <= p ->
        forall x : M, x ∈ K ->
          Bounds.metricCovDerivNorm (I := I) a h gRef x <= C) :
    Bounds.MetricCovDerivBoundOn (I := I) K p h gRef C := by
  unfold Bounds.MetricCovDerivBoundOn Bounds.metricCovDerivNormSupOn
  refine Real.sSup_le ?_ hC
  intro r hr
  rcases hr with ⟨a, ha, x, hx, hr⟩
  simpa [← hr] using hpoint a ha x hx

omit [SigmaCompactSpace M] in
theorem metricCovBoundOne_of_orders
    (K : Set M) (h gRef : SmoothRiemannianMetric I M) (C : Real)
    (hC : 0 <= C)
    (h0 : Bounds.MetricCovDerivOrderBoundOn (I := I) K 0 h gRef C)
    (h1 : Bounds.MetricCovDerivOrderBoundOn (I := I) K 1 h gRef C) :
    Bounds.MetricCovDerivBoundOn (I := I) K 1 h gRef C := by
  refine metricCovBound_of_pointwise (I := I) K 1 h gRef C hC ?_
  intro a ha x hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · exact h0 x hx
  · exact h1 x hx

omit [SigmaCompactSpace M] in
theorem metricCovAtTime_of_pointwise
    (K : Set M) (t0 : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Real)
    (hC : forall p : Nat, 0 <= C p)
    (hpoint :
      forall i p : Nat, 0 < p ->
        forall a : Nat, a <= p ->
          forall x : M, x ∈ K ->
            Bounds.metricCovDerivNorm (I := I) a (gSeq i t0) gRef x <= C p) :
    Bounds.MetricCovDerivBoundsAtTimeOn (I := I) K t0 gSeq gRef C := by
  intro i p hp
  exact
    metricCovBound_of_pointwise (I := I) K p (gSeq i t0) gRef (C p)
      (hC p) (hpoint i p hp)

omit [SigmaCompactSpace M] in
theorem metricCovOrderWindow_mono
    {K K' : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {a : Nat} {C : Real}
    (hKK : K' ⊆ K)
    (h : Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a C) :
    Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K' β ψ gSeq gRef a C :=
  fun i t ht x hx => h i t ht x (hKK hx)

omit [SigmaCompactSpace M] in
theorem metricCovOrderWindow_of_pointwise
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (a : Nat) (C : Real)
    (hpoint :
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Bounds.metricCovDerivNorm (I := I) a (gSeq i t) gRef x <= C) :
    Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a C := by
  intro i t ht x hx
  exact hpoint i t ht x hx

omit [SigmaCompactSpace M] in
theorem metricCovBoundOneWindow_of_orders
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (C : Real)
    (hC : 0 <= C)
    (h0 :
      Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef 0 C)
    (h1 :
      Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef 1 C) :
    forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
      Bounds.MetricCovDerivBoundOn (I := I) K 1 (gSeq i t) gRef C := by
  intro i t ht
  exact metricCovBoundOne_of_orders (I := I) K (gSeq i t) gRef C hC
    (h0 i t ht) (h1 i t ht)

omit [SigmaCompactSpace M] in
theorem metricCovWindow_of_pointwise
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Real)
    (hC : forall p : Nat, 0 <= C p)
    (hpoint :
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall p : Nat,
          forall a : Nat, a <= p ->
            forall x : M, x ∈ K ->
              Bounds.metricCovDerivNorm (I := I) a (gSeq i t) gRef x <= C p) :
    Bounds.MetricCovDerivBoundsOnWindow (I := I) K β ψ gSeq gRef C := by
  intro i t ht p
  exact
    metricCovBound_of_pointwise (I := I) K p (gSeq i t) gRef (C p)
      (hC p) (hpoint i t ht p)

omit [SigmaCompactSpace M] in
theorem metricCovBoundsWindow_of_orderBounds
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Real)
    (hC : forall a : Nat, 0 <= C a)
    (horder :
      forall a : Nat,
        Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a
          (C a)) :
    Bounds.MetricCovDerivBoundsOnWindow (I := I) K β ψ gSeq gRef
      (Bounds.metricCovCumulativeConstant C) := by
  refine
    metricCovWindow_of_pointwise (I := I) K β ψ gSeq gRef
      (Bounds.metricCovCumulativeConstant C) ?_ ?_
  · intro p
    have h0mem : 0 ∈ Finset.range (p + 1) := by
      simp
    exact le_trans (hC 0) (Finset.le_sup' C h0mem)
  · intro i t ht p a ha x hx
    have hamem : a ∈ Finset.range (p + 1) := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    exact le_trans (horder a i t ht x hx) (Finset.le_sup' C hamem)

omit [SigmaCompactSpace M] in
theorem metricCov1_coord
    {Idx : Type*} [Fintype Idx] {u : Set M}
    (g h : SmoothRiemannianMetric I M)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (d a b : Idx) :
    TensorField.Coordinates.component0S (I := I) (hframe.toBasisAt hx)
        (metricCovDeriv (I := I) g h 1 x)
        (Fin.cons d (fun q : Fin 2 => if q = 0 then a else b) :
          Fin 3 -> Idx) =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
        (I := I) g
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        frame (localFrameOneOfInf (I := I) frame hframe) x d a b := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h
  let hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u :=
    localFrameOneOfInf (I := I) frame hframe
  rw [metricCovDeriv_one_component_localFrame
    (I := I) (h := g) (gRef := h) frame hframe hu hx d a b]
  unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.metricCompForMetricInFrame
  have ha :
      (cov (frame a) x) (frame d x) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d a p
            •
            frame p x :=
    DifferentialGeometry.Geometry.Coordinates.Connection.covariantDerivative_eq_sum_christoffel
      (I := I) cov frame hframe1 hx d a
  have hb :
      (cov (frame b) x) (frame d x) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d b p
            •
            frame p x :=
    DifferentialGeometry.Geometry.Coordinates.Connection.covariantDerivative_eq_sum_christoffel
      (I := I) cov frame hframe1 hx d b
  rw [ha, hb]
  simp [map_sum, map_smul, cov]
  ring

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_two_eval_smooth_slots
    (h gRef : SmoothRiemannianMetric I M)
    (X :
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
    (V : Fin 3 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
    (x : M) :
    metricCovDeriv (I := I) h gRef 2 x
        (Fin.cons (X x) (fun a : Fin 3 => V a x)) =
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) h gRef 1 p
              (fun a : Fin 3 => V a p)) x (X x) -
        ∑ a : Fin 3,
          metricCovDeriv (I := I) h gRef 1 x
            (Function.update (fun b : Fin 3 => V b x) a
              (((DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                gRef)
                  (fun p : M => V a p) x) (X x))) := by
  classical
  have _hM1 : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have _hM2 : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have _hMsucc : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let cov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef
  let A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3 :=
    metricCovDeriv (I := I) h gRef 1
  let hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) cov (∞ : WithTop ℕ∞) := by
    simpa [cov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) gRef
  let hreg :=
    Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H)
      (I := I) (M := M) 3 cov hcov A
  have hreal :
      Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 3 cov A
        (Connection.TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 3 cov A hreg) := by
    exact Connection.TensorNabla.Iterated.totalNabla0S_realizes
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 cov A hreg
  have hmain :=
    Connection.TensorNabla.Iterated.TotalNabla0SRealizes.eval_smooth_slots
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      hreal X V x
  change
    (Connection.TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 3 cov A hreg x)
        (Fin.cons (X x) (fun a : Fin 3 => V a x)) =
      mvfderiv (I := I) (fun p : M => A p (fun a : Fin 3 => V a p))
        x (X x) -
        ∑ a : Fin 3,
          A x
            (Function.update (fun b : Fin 3 => V b x) a
              ((cov (fun p : M => V a p) x) (X x)))
  exact hmain

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_three_eval_smooth_slots
    (h gRef : SmoothRiemannianMetric I M)
    (X :
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
    (V : Fin 4 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
    (x : M) :
    metricCovDeriv (I := I) h gRef 3 x
        (Fin.cons (X x) (fun a : Fin 4 => V a x)) =
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) h gRef 2 p
              (fun a : Fin 4 => V a p)) x (X x) -
        ∑ a : Fin 4,
          metricCovDeriv (I := I) h gRef 2 x
            (Function.update (fun b : Fin 4 => V b x) a
              (((DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                gRef)
                  (fun p : M => V a p) x) (X x))) := by
  classical
  have _hM1 : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have _hM2 : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have _hMsucc : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  let cov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef
  let A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4 :=
    metricCovDeriv (I := I) h gRef 2
  let hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) cov (∞ : WithTop ℕ∞) := by
    simpa [cov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) gRef
  let hreg :=
    Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H)
      (I := I) (M := M) 4 cov hcov A
  have hreal :
      Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 4 cov A
        (Connection.TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 4 cov A hreg) := by
    exact Connection.TensorNabla.Iterated.totalNabla0S_realizes
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 cov A hreg
  have hmain :=
    Connection.TensorNabla.Iterated.TotalNabla0SRealizes.eval_smooth_slots
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      hreal X V x
  change
    (Connection.TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 4 cov A hreg x)
        (Fin.cons (X x) (fun a : Fin 4 => V a x)) =
      mvfderiv (I := I) (fun p : M => A p (fun a : Fin 4 => V a p))
        x (X x) -
        ∑ a : Fin 4,
          A x
            (Function.update (fun b : Fin 4 => V b x) a
              ((cov (fun p : M => V a p) x) (X x)))
  exact hmain

omit [SigmaCompactSpace M] in
theorem metricCov2_coord
    {Idx : Type*} [Fintype Idx] {u : Set M}
    (g h : SmoothRiemannianMetric I M)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (d a b c : Idx) :
    TensorField.Coordinates.component0S (I := I) (hframe.toBasisAt hx)
        (metricCovDeriv (I := I) g h 2 x)
        (Fin.cons d (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c) : Fin 4 -> Idx) =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
        (I := I) g
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        frame (localFrameOneOfInf (I := I) frame hframe) x d a b c := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h
  let hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u :=
    localFrameOneOfInf (I := I) frame hframe
  obtain ⟨sec, hsec⟩ :=
    hframe.exists_contMDiffSection_eqOn_nhd hu hx
  let X :
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) := sec d
  let V : Fin 3 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) :=
    fun q => sec (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c q)
  have hsec_ev (i : Idx) :
      (fun y : M => sec i y) =ᶠ[𝓝 x] frame i :=
    hsec.mono fun y hy => hy i
  have hsec_x (i : Idx) : sec i x = frame i x :=
    (hsec_ev i).self_of_nhds
  have hXx : X x = frame d x := hsec_x d
  have hVx (q : Fin 3) : V q x = frame (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c q) x :=
    hsec_x (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c q)
  have slots3_cons (i j k : Idx) :
      (Fin.cons i (fun q : Fin 2 => if q = 0 then j else k) :
        Fin 3 -> Idx) =
        DifferentialGeometry.Geometry.Coordinates.Fields.slots3 i j k := by
    funext q
    cases q using Fin.cases with
    | zero =>
        simp [DifferentialGeometry.Geometry.Coordinates.Fields.slots3]
    | succ q =>
        rw [Fin.cons_succ]
        fin_cases q <;> simp [DifferentialGeometry.Geometry.Coordinates.Fields.slots3]
  have hslots :
      (fun q : Fin 4 =>
          hframe.toBasisAt hx
            ((Fin.cons d (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c) : Fin 4 -> Idx) q))
              =
        Fin.cons (X x) (fun q : Fin 3 => V q x) := by
    funext q
    cases q using Fin.cases with
    | zero =>
        simpa [X, IsLocalFrameOn.toBasisAt_coe] using hXx.symm
    | succ q =>
        simpa [V, IsLocalFrameOn.toBasisAt_coe] using (hVx q).symm
  rw [TensorField.Coordinates.component0S_apply]
  rw [hslots]
  have hmain :=
    metricCovDeriv_two_eval_smooth_slots (I := I) g h X V x
  rw [hmain]
  have hscalar :
      (fun y : M =>
          metricCovDeriv (I := I) g h 1 y
            (fun q : Fin 3 => V q y)) =ᶠ[𝓝 x]
        (fun y : M =>
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
            (I := I) g cov frame hframe1 y a b c) := by
    filter_upwards [hsec_ev a, hsec_ev b, hsec_ev c, hu.mem_nhds hx]
      with y hsa hsb hsc hy
    have hVy :
        (fun q : Fin 3 => V q y) =
          fun q : Fin 3 => frame (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c q) y := by
      funext q
      fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Coordinates.Fields.slots3, hsa, hsb, hsc]
    have hslot3 :
        (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c) :
          Fin 3 -> Idx) =
          DifferentialGeometry.Geometry.Coordinates.Fields.slots3 a b c := by
      exact slots3_cons a b c
    have hcomp :=
      metricCov1_coord (I := I) g h frame hframe hu hy a b c
    rw [TensorField.Coordinates.component0S_apply] at hcomp
    simpa [hVy, hslot3, IsLocalFrameOn.toBasisAt_coe, cov, hframe1] using hcomp
  have hext :
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) g h 1 p
              (fun q : Fin 3 => V q p)) x (X x) =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 y a b c) x (frame d x) := by
    calc
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) g h 1 p
              (fun q : Fin 3 => V q p)) x (X x)
          =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 y a b c) x (X x) := by
          exact DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
            (I := I) (X x) hscalar
      _ =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 y a b c) x (frame d x) := by
          rw [hXx]
  have hcov_slot (i : Idx) :
      (cov (frame i) x) (frame d x) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d i p
            •
            frame p x :=
    DifferentialGeometry.Geometry.Coordinates.Connection.covariantDerivative_eq_sum_christoffel
      (I := I) cov frame hframe1 hx d i
  have hcorr0 :
      metricCovDeriv (I := I) g h 1 x
        (Function.update (fun q : Fin 3 => V q x) 0
          ((cov (fun y : M => V 0 y) x) (X x))) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d a p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x p b c := by
    have hcov0 :
        (cov (fun y : M => V 0 y) x) (X x) =
          ∑ p : Idx,
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d a
              p •
              frame p x := by
      have hV0 : MDiffAt (T% (fun y : M => V 0 y)) x :=
        (V 0).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hframea : MDiffAt (T% (frame a)) x :=
        (hframe.contMDiffAt hu hx a).mdifferentiableAt (by simp)
      have hcov_eq :
          (cov (fun y : M => V 0 y) x) (X x) =
            (cov (frame a) x) (frame d x) := by
        have hV0_ev : (fun y : M => V 0 y) =ᶠ[𝓝 x] frame a := by
          simpa [V, DifferentialGeometry.Geometry.Coordinates.Fields.slots3] using hsec_ev a
        have hcov_congr :=
          cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hV0 hframea (by simp) hV0_ev
        rw [hXx]
        rw [hcov_congr]
      rw [hcov_eq, hcov_slot a]
    let A := metricCovDeriv (I := I) g h 1 x
    let slots : Fin 3 -> TangentSpace I x := fun q => V q x
    calc
      A
          (Function.update slots 0
            ((cov (fun y : M => V 0 y) x) (X x)))
          =
        A
          (Function.update slots 0
            (∑ p : Idx,
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                a p •
                frame p x)) := by
          rw [hcov0]
      _ =
        ∑ p : Idx,
          A
            (Function.update slots 0
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d a p •
                frame p x)) := by
          have hsum :=
            A.toMultilinearMap.map_update_sum
              (Finset.univ : Finset Idx) (0 : Fin 3)
              (fun p : Idx =>
                DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                  d a p •
                  frame p x) slots
          exact hsum
      _ =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d a p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x p b c := by
          refine Finset.sum_congr rfl ?_
          intro p _
          have hcomp :=
            metricCov1_coord (I := I) g h frame hframe hu hx p b c
          rw [TensorField.Coordinates.component0S_apply] at hcomp
          have hsmul :=
            A.map_update_smul slots (0 : Fin 3)
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d a p)
              (frame p x)
          have hslots0 :
              Function.update slots 0 (frame p x) =
                fun q : Fin 3 =>
                  frame
                    ((Fin.cons p (fun q : Fin 2 => if q = 0 then b else c) :
                      Fin 3 -> Idx) q) x := by
            funext q
            fin_cases q
            · rfl
            · exact hsec_x b
            · exact hsec_x c
          have hframeComp :
              A (Function.update slots 0 (frame p x)) =
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x p b c := by
            rw [hslots0]
            simpa [A, cov, hframe1, IsLocalFrameOn.toBasisAt_coe] using hcomp
          calc
            A
                (Function.update slots 0
                  (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame
                    hframe1 x d a p •
                    frame p x))
                =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                a p *
                A (Function.update slots 0 (frame p x)) := by
                rw [hsmul]
                simp [smul_eq_mul]
            _ =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                a p *
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x p b c := by
                rw [hframeComp]
  have hcorr1 :
      metricCovDeriv (I := I) g h 1 x
        (Function.update (fun q : Fin 3 => V q x) 1
          ((cov (fun y : M => V 1 y) x) (X x))) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d b p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x a p c := by
    have hcov1 :
        (cov (fun y : M => V 1 y) x) (X x) =
          ∑ p : Idx,
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d b
              p •
              frame p x := by
      have hV1 : MDiffAt (T% (fun y : M => V 1 y)) x :=
        (V 1).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hframeb : MDiffAt (T% (frame b)) x :=
        (hframe.contMDiffAt hu hx b).mdifferentiableAt (by simp)
      have hcov_eq :
          (cov (fun y : M => V 1 y) x) (X x) =
            (cov (frame b) x) (frame d x) := by
        have hV1_ev : (fun y : M => V 1 y) =ᶠ[𝓝 x] frame b := by
          simpa [V, DifferentialGeometry.Geometry.Coordinates.Fields.slots3] using hsec_ev b
        have hcov_congr :=
          cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hV1 hframeb (by simp) hV1_ev
        rw [hXx]
        rw [hcov_congr]
      rw [hcov_eq, hcov_slot b]
    let A := metricCovDeriv (I := I) g h 1 x
    let slots : Fin 3 -> TangentSpace I x := fun q => V q x
    calc
      A
          (Function.update slots 1
            ((cov (fun y : M => V 1 y) x) (X x)))
          =
        A
          (Function.update slots 1
            (∑ p : Idx,
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                b p •
                frame p x)) := by
          rw [hcov1]
      _ =
        ∑ p : Idx,
          A
            (Function.update slots 1
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d b p •
                frame p x)) := by
          have hsum :=
            A.toMultilinearMap.map_update_sum
              (Finset.univ : Finset Idx) (1 : Fin 3)
              (fun p : Idx =>
                DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                  d b p •
                  frame p x) slots
          exact hsum
      _ =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d b p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x a p c := by
          refine Finset.sum_congr rfl ?_
          intro p _
          have hcomp :=
            metricCov1_coord (I := I) g h frame hframe hu hx a p c
          rw [TensorField.Coordinates.component0S_apply] at hcomp
          have hsmul :=
            A.map_update_smul slots (1 : Fin 3)
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d b p)
              (frame p x)
          have hslots1 :
              Function.update slots 1 (frame p x) =
                fun q : Fin 3 =>
                  frame
                    ((Fin.cons a (fun q : Fin 2 => if q = 0 then p else c) :
                      Fin 3 -> Idx) q) x := by
            funext q
            fin_cases q
            · exact hsec_x a
            · rfl
            · exact hsec_x c
          have hframeComp :
              A (Function.update slots 1 (frame p x)) =
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x a p c := by
            rw [hslots1]
            simpa [A, cov, hframe1, IsLocalFrameOn.toBasisAt_coe] using hcomp
          calc
            A
                (Function.update slots 1
                  (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame
                    hframe1 x d b p •
                    frame p x))
                =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                b p *
                A (Function.update slots 1 (frame p x)) := by
                rw [hsmul]
                simp [smul_eq_mul]
            _ =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                b p *
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x a p c := by
                rw [hframeComp]
  have hcorr2 :
      metricCovDeriv (I := I) g h 1 x
        (Function.update (fun q : Fin 3 => V q x) 2
          ((cov (fun y : M => V 2 y) x) (X x))) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d c p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x a b p := by
    have hcov2 :
        (cov (fun y : M => V 2 y) x) (X x) =
          ∑ p : Idx,
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d c
              p •
              frame p x := by
      have hV2 : MDiffAt (T% (fun y : M => V 2 y)) x :=
        (V 2).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hframec : MDiffAt (T% (frame c)) x :=
        (hframe.contMDiffAt hu hx c).mdifferentiableAt (by simp)
      have hcov_eq :
          (cov (fun y : M => V 2 y) x) (X x) =
            (cov (frame c) x) (frame d x) := by
        have hV2_ev : (fun y : M => V 2 y) =ᶠ[𝓝 x] frame c := by
          simpa [V, DifferentialGeometry.Geometry.Coordinates.Fields.slots3] using hsec_ev c
        have hcov_congr :=
          cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hV2 hframec (by simp) hV2_ev
        rw [hXx]
        rw [hcov_congr]
      rw [hcov_eq, hcov_slot c]
    let A := metricCovDeriv (I := I) g h 1 x
    let slots : Fin 3 -> TangentSpace I x := fun q => V q x
    calc
      A
          (Function.update slots 2
            ((cov (fun y : M => V 2 y) x) (X x)))
          =
        A
          (Function.update slots 2
            (∑ p : Idx,
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                c p •
                frame p x)) := by
          rw [hcov2]
      _ =
        ∑ p : Idx,
          A
            (Function.update slots 2
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d c p •
                frame p x)) := by
          have hsum :=
            A.toMultilinearMap.map_update_sum
              (Finset.univ : Finset Idx) (2 : Fin 3)
              (fun p : Idx =>
                DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                  d c p •
                  frame p x) slots
          exact hsum
      _ =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d c p
            *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
              (I := I) g cov frame hframe1 x a b p := by
          refine Finset.sum_congr rfl ?_
          intro p _
          have hcomp :=
            metricCov1_coord (I := I) g h frame hframe hu hx a b p
          rw [TensorField.Coordinates.component0S_apply] at hcomp
          have hsmul :=
            A.map_update_smul slots (2 : Fin 3)
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                d c p)
              (frame p x)
          have hslots2 :
              Function.update slots 2 (frame p x) =
                fun q : Fin 3 =>
                  frame
                    ((Fin.cons a (fun q : Fin 2 => if q = 0 then b else p) :
                      Fin 3 -> Idx) q) x := by
            funext q
            fin_cases q
            · exact hsec_x a
            · exact hsec_x b
            · rfl
          have hframeComp :
              A (Function.update slots 2 (frame p x)) =
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x a b p := by
            rw [hslots2]
            simpa [A, cov, hframe1, IsLocalFrameOn.toBasisAt_coe] using hcomp
          calc
            A
                (Function.update slots 2
                  (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame
                    hframe1 x d c p •
                    frame p x))
                =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                c p *
                A (Function.update slots 2 (frame p x)) := by
                rw [hsmul]
                simp [smul_eq_mul]
            _ =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x d
                c p *
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivForMetricCompInFrame
                  (I := I) g cov frame hframe1 x a b p := by
                rw [hframeComp]
  rw [hext]
  rw [Fin.sum_univ_three]
  rw [hcorr0, hcorr1, hcorr2]
  unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
  ring

omit [SigmaCompactSpace M] in
theorem metricCov3_coord
    {Idx : Type*} [Fintype Idx] {u : Set M}
    (g h : SmoothRiemannianMetric I M)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (m d a b c : Idx) :
    TensorField.Coordinates.component0S (I := I) (hframe.toBasisAt hx)
        (metricCovDeriv (I := I) g h 3 x)
        (Fin.cons m (DifferentialGeometry.Geometry.Coordinates.Fields.slots4 d a b c) : Fin 5 -> Idx) =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv3ForMetricCompInFrame
        (I := I) g
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        frame (localFrameOneOfInf (I := I) frame hframe) x m d a b c := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h
  let hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u :=
    localFrameOneOfInf (I := I) frame hframe
  let slot : Fin 4 -> Idx := DifferentialGeometry.Geometry.Coordinates.Fields.slots4 d a b c
  obtain ⟨sec, hsec⟩ :=
    hframe.exists_contMDiffSection_eqOn_nhd hu hx
  let X :
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) := sec m
  let V : Fin 4 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) :=
    fun q => sec (slot q)
  have hsec_ev (i : Idx) :
      (fun y : M => sec i y) =ᶠ[𝓝 x] frame i :=
    hsec.mono fun y hy => hy i
  have hsec_x (i : Idx) : sec i x = frame i x :=
    (hsec_ev i).self_of_nhds
  have hXx : X x = frame m x := hsec_x m
  have hVx (q : Fin 4) : V q x = frame (slot q) x :=
    hsec_x (slot q)
  have slots4_cons (i j k l : Idx) :
      (Fin.cons i (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 j k l) : Fin 4 -> Idx) =
        DifferentialGeometry.Geometry.Coordinates.Fields.slots4 i j k l := by
    funext q
    cases q using Fin.cases with
    | zero =>
        simp [DifferentialGeometry.Geometry.Coordinates.Fields.slots4]
    | succ q =>
        rw [Fin.cons_succ]
        fin_cases q <;> simp [DifferentialGeometry.Geometry.Coordinates.Fields.slots3,
          DifferentialGeometry.Geometry.Coordinates.Fields.slots4]
  have slots4_eta (s : Fin 4 -> Idx) :
      (Fin.cons (s 0) (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 (s 1) (s 2) (s 3)) :
        Fin 4 -> Idx) = s := by
    funext q
    cases q using Fin.cases with
    | zero =>
        simp
    | succ q =>
        rw [Fin.cons_succ]
        fin_cases q <;> simp [DifferentialGeometry.Geometry.Coordinates.Fields.slots3]
  have hslots :
      (fun q : Fin 5 =>
          hframe.toBasisAt hx
            ((Fin.cons m (DifferentialGeometry.Geometry.Coordinates.Fields.slots4 d a b c) : Fin 5 -> Idx)
              q)) =
        Fin.cons (X x) (fun q : Fin 4 => V q x) := by
    funext q
    cases q using Fin.cases with
    | zero =>
        simpa [X, IsLocalFrameOn.toBasisAt_coe] using hXx.symm
    | succ q =>
        simpa [V, slot, IsLocalFrameOn.toBasisAt_coe] using (hVx q).symm
  rw [TensorField.Coordinates.component0S_apply]
  rw [hslots]
  have hmain :=
    metricCovDeriv_three_eval_smooth_slots (I := I) g h X V x
  rw [hmain]
  have hscalar :
      (fun y : M =>
          metricCovDeriv (I := I) g h 2 y
            (fun q : Fin 4 => V q y)) =ᶠ[𝓝 x]
        (fun y : M =>
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
            (I := I) g cov frame hframe1 y d a b c) := by
    filter_upwards [hsec_ev d, hsec_ev a, hsec_ev b, hsec_ev c, hu.mem_nhds hx]
      with y hsd hsa hsb hsc hy
    have hVy :
        (fun q : Fin 4 => V q y) =
          fun q : Fin 4 => frame (slot q) y := by
      funext q
      fin_cases q <;> simp [V, slot, DifferentialGeometry.Geometry.Coordinates.Fields.slots4, hsd, hsa, hsb,
        hsc]
    have hcomp :=
      metricCov2_coord (I := I) g h frame hframe hu hy d a b c
    rw [TensorField.Coordinates.component0S_apply] at hcomp
    simpa [hVy, slot, slots4_cons, IsLocalFrameOn.toBasisAt_coe, cov, hframe1]
      using hcomp
  have hext :
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) g h 2 p
              (fun q : Fin 4 => V q p)) x (X x) =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
              (I := I) g cov frame hframe1 y d a b c) x (frame m x) := by
    calc
      mvfderiv (I := I)
          (fun p : M =>
            metricCovDeriv (I := I) g h 2 p
              (fun q : Fin 4 => V q p)) x (X x)
          =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
              (I := I) g cov frame hframe1 y d a b c) x (X x) := by
          exact DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.oneForm_mvfderiv_congr_eventually
            (I := I) (X x) hscalar
      _ =
        mvfderiv (I := I)
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
              (I := I) g cov frame hframe1 y d a b c) x (frame m x) := by
          rw [hXx]
  have hcov_slot (i : Idx) :
      (cov (frame i) x) (frame m x) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m i p
            •
            frame p x :=
    DifferentialGeometry.Geometry.Coordinates.Connection.covariantDerivative_eq_sum_christoffel
      (I := I) cov frame hframe1 hx m i
  let A := metricCovDeriv (I := I) g h 2 x
  let slotsT : Fin 4 -> TangentSpace I x := fun q => V q x
  have hcorr (r : Fin 4) :
      A
        (Function.update slotsT r
          ((cov (fun y : M => V r y) x) (X x))) =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
            (slot r) p *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
              (I := I) g cov frame hframe1 x
              ((Function.update slot r p) 0)
              ((Function.update slot r p) 1)
              ((Function.update slot r p) 2)
              ((Function.update slot r p) 3) := by
    have hcovr :
        (cov (fun y : M => V r y) x) (X x) =
          ∑ p : Idx,
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
              (slot r) p •
              frame p x := by
      have hVr : MDiffAt (T% (fun y : M => V r y)) x :=
        (V r).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hfr : MDiffAt (T% (frame (slot r))) x :=
        (hframe.contMDiffAt hu hx (slot r)).mdifferentiableAt (by simp)
      have hcov_eq :
          (cov (fun y : M => V r y) x) (X x) =
            (cov (frame (slot r)) x) (frame m x) := by
        have hVr_ev : (fun y : M => V r y) =ᶠ[𝓝 x] frame (slot r) := by
          simpa [V] using hsec_ev (slot r)
        have hcov_congr :=
          cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hVr hfr (by simp) hVr_ev
        rw [hXx]
        rw [hcov_congr]
      rw [hcov_eq, hcov_slot (slot r)]
    calc
      A
          (Function.update slotsT r
            ((cov (fun y : M => V r y) x) (X x)))
          =
        A
          (Function.update slotsT r
            (∑ p : Idx,
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
                (slot r) p •
                frame p x)) := by
          rw [hcovr]
      _ =
        ∑ p : Idx,
          A
            (Function.update slotsT r
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                m (slot r) p •
                frame p x)) := by
          have hsum :=
            A.toMultilinearMap.map_update_sum
              (Finset.univ : Finset Idx) r
              (fun p : Idx =>
                DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                  m (slot r) p •
                  frame p x) slotsT
          exact hsum
      _ =
        ∑ p : Idx,
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
            (slot r) p *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
              (I := I) g cov frame hframe1 x
              ((Function.update slot r p) 0)
              ((Function.update slot r p) 1)
              ((Function.update slot r p) 2)
              ((Function.update slot r p) 3) := by
          refine Finset.sum_congr rfl ?_
          intro p _hp
          let slot' : Fin 4 -> Idx := Function.update slot r p
          have hcomp :=
            metricCov2_coord (I := I) g h frame hframe hu hx
              (slot' 0) (slot' 1) (slot' 2) (slot' 3)
          rw [TensorField.Coordinates.component0S_apply] at hcomp
          have hsmul :=
            A.map_update_smul slotsT r
              (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x
                m (slot r) p)
              (frame p x)
          have hslotsUpdate :
              Function.update slotsT r (frame p x) =
                fun q : Fin 4 => frame (slot' q) x := by
            funext q
            by_cases hqr : q = r
            · subst q
              simp [slot', Function.update]
            · simp [slot', slotsT, V, Function.update, hqr, hsec_x (slot q)]
          have hslotEta :
              (Fin.cons (slot' 0) (DifferentialGeometry.Geometry.Coordinates.Fields.slots3 (slot' 1)
                (slot' 2) (slot' 3)) :
                Fin 4 -> Idx) = slot' :=
            slots4_eta slot'
          have hframeComp :
              A (Function.update slotsT r (frame p x)) =
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
                  (I := I) g cov frame hframe1 x
                  (slot' 0) (slot' 1) (slot' 2) (slot' 3) := by
            rw [hslotsUpdate]
            simpa [A, cov, hframe1, IsLocalFrameOn.toBasisAt_coe, hslotEta] using hcomp
          calc
            A
                (Function.update slotsT r
                  (DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame
                    hframe1 x m (slot r) p •
                    frame p x))
                =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
                (slot r) p *
                A (Function.update slotsT r (frame p x)) := by
                rw [hsmul]
                simp [smul_eq_mul]
            _ =
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame cov frame hframe1 x m
                (slot r) p *
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv2ForMetricCompInFrame
                  (I := I) g cov frame hframe1 x
                  (slot' 0) (slot' 1) (slot' 2) (slot' 3) := by
                rw [hframeComp]
  rw [hext]
  rw [Fin.sum_univ_four]
  rw [hcorr 0, hcorr 1, hcorr 2, hcorr 3]
  unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv3ForMetricCompInFrame
  simp [slot, Function.update, cov]
  ring

omit [SigmaCompactSpace M] in
theorem metricCovDeriv_one_component_eq_metricCovAtBase
    {Idx : Type*} {u : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (base var : Real) (d a b : Idx) :
    TensorField.Coordinates.component0S (I := I) (hframe.toBasisAt hx)
        (metricCovDeriv (I := I) (g var) (g base) 1 x)
        (Fin.cons d (fun q : Fin 2 => if q = 0 then a else b) :
          Fin 3 -> Idx) =
      DifferentialGeometry.Geometry.Connection.metricCovAtBase (I := I)
        (Bounds.lcMetricFamily (I := I) (M := M) g) frame base var x d a b := by
  classical
  rw [metricCovDeriv_one_component_localFrame (I := I)
    (h := g var) (gRef := g base) frame hframe hu hx d a b]
  unfold DifferentialGeometry.Geometry.Connection.metricCovAtBase Bounds.lcMetricFamily
  ring

omit [SigmaCompactSpace M] in
theorem componentL2Sq3_metricCovDeriv_one_eq_metricCovAtBase
    {Idx : Type*} [Fintype Idx] {u : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (base var : Real) :
    DifferentialGeometry.Geometry.Connection.componentL2Sq3
        (fun d a b : Idx =>
          TensorField.Coordinates.component0S (I := I) (hframe.toBasisAt hx)
            (metricCovDeriv (I := I) (g var) (g base) 1 x)
            (Fin.cons d (fun q : Fin 2 => if q = 0 then a else b) :
              Fin 3 -> Idx)) =
      DifferentialGeometry.Geometry.Connection.componentL2Sq3
        (fun d a b : Idx =>
          DifferentialGeometry.Geometry.Connection.metricCovAtBase (I := I)
            (Bounds.lcMetricFamily (I := I) (M := M) g) frame base var x d a b) := by
  unfold DifferentialGeometry.Geometry.Connection.componentL2Sq3
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun r : Real => r ^ 2)
    (metricCovDeriv_one_component_eq_metricCovAtBase
      (I := I) g frame hframe hu hx base var p.1 p.2.1 p.2.2)

omit [SigmaCompactSpace M] in
theorem metricGammaEquiv
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (base var : Real)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) (g var) gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0)
    (hmetric_id : ∀ i j : Idx,
      (g var).inner x (frame i x) (frame j x) =
        if i = j then 1 else 0) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := g var) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base) x)) <=
      (3 / 2 : Real) *
        Real.sqrt
          (TensorInner.FiberMetric.normSq0S
            (I := I) (g var) x 3
            (metricCovDeriv (I := I) (g var) (g base) 1 x)) ∧
    Real.sqrt
        (TensorInner.FiberMetric.normSq0S
          (I := I) (g var) x 3
          (metricCovDeriv (I := I) (g var) (g base) 1 x)) <=
      2 *
        Real.sqrt
          (TensorInner.FiberMetric.normSqRS
            (I := I) (g := g var) (x := x) 1 2
            (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
              (I := I)
              ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
              ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base) x)) := by
  classical
  let hframe1 : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u :=
    { linearIndependent := hframe.linearIndependent
      generating := hframe.generating
      contMDiffOn := fun i => (hframe.contMDiffOn i).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ∞) }
  have hLC :
      ∀ s : Real,
        DifferentialGeometry.Geometry.Connection.IsLeviCivita
          (I := I) ((Bounds.lcMetricFamily (I := I) (M := M) g).connection s)
          ((Bounds.lcMetricFamily (I := I) (M := M) g).metric s) := by
    intro s
    simpa [Bounds.lcMetricFamily] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isLeviCivita
        (I := I) (g s)
  have hinvBasis :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (g var) x (hframe.toBasisAt hx)
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
    intro i j
    constructor
    · simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
        TensorInner.Tensor0S.Coordinates.diagonalInvMetric, IsLocalFrameOn.toBasisAt_coe,
        hmetric_id]
    · simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
        TensorInner.Tensor0S.Coordinates.diagonalInvMetric, IsLocalFrameOn.toBasisAt_coe,
        hmetric_id]
  have hmetricSq :
      TensorInner.FiberMetric.normSq0S
          (I := I) (g var) x 3
          (metricCovDeriv (I := I) (g var) (g base) 1 x) =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3
          (fun d a b : Idx =>
            DifferentialGeometry.Geometry.Connection.metricCovAtBase (I := I)
              (Bounds.lcMetricFamily (I := I) (M := M) g) frame base var x d a b) := by
    exact
      DifferentialGeometry.Geometry.Connection.normSq0S_three_eq_componentL2Sq3_of_components
        (I := I) (g := g var) x (hframe.toBasisAt hx) hinvBasis
        (metricCovDeriv (I := I) (g var) (g base) 1 x)
        (fun d a b : Idx =>
          DifferentialGeometry.Geometry.Connection.metricCovAtBase (I := I)
            (Bounds.lcMetricFamily (I := I) (M := M) g) frame base var x d a b)
        (by
          intro d a b
          exact metricCovDeriv_one_component_eq_metricCovAtBase
            (I := I) g frame hframe hu hx base var d a b)
  have hconnSq :
      TensorInner.FiberMetric.normSqRS
          (I := I) (g := g var) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base) x) =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3
          (fun a b e : Idx =>
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
                ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
                frame hframe1 x a b e -
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
                ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base)
                frame hframe1 x a b e) := by
    exact
      DifferentialGeometry.Geometry.Connection.normSqRS_connectionDifference_eq_componentL2Sq3
        (I := I) (G := Bounds.lcMetricFamily (I := I) (M := M) g) gInv
        frame hframe1 hu hx base var hinv hinv_id
  have hcomp :=
    DifferentialGeometry.Geometry.Connection.covGamma_l2_equiv
      (I := I) (G := Bounds.lcMetricFamily (I := I) (M := M) g) hLC
      gInv frame hframe1 hu hx base var hinv hinv_id hmetric_id
  constructor
  · rw [hconnSq, hmetricSq]
    exact hcomp.1
  · rw [hconnSq, hmetricSq]
    exact hcomp.2

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_normSq0S_three_diag_le
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g h : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (μ : Idx -> Real) (C : Real)
    (hC : 0 <= C)
    (hginv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) g x basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (hhinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis
        (TensorInner.Tensor0S.Coordinates.diagonalInvMetric μ))
    (hμ_nonneg : forall i : Idx, 0 <= μ i)
    (hμ_le : forall i : Idx, μ i <= C)
    (A : TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A) <=
      Real.sqrt (C ^ 3) *
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 3 A) := by
  have hsq :
      TensorInner.FiberMetric.normSq0S (I := I) h x 3 A <=
        C ^ 3 * TensorInner.FiberMetric.normSq0S (I := I) g x 3 A := by
    simpa using
      TensorInner.Tensor0S.Coordinates.normSq0S_diag_le
        (I := I) (g := g) (h := h) (x := x) (s := 3)
        basis μ C hginv hhinv hμ_nonneg hμ_le A
  calc
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A)
        <= Real.sqrt
          (C ^ 3 * TensorInner.FiberMetric.normSq0S (I := I) g x 3 A) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C ^ 3) *
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 3 A) := by
          rw [Real.sqrt_mul (pow_nonneg hC 3)]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem exists_diagInv_of_metricUniformEquivalentOn
    {K : Set M} {g h : SmoothRiemannianMetric I M} {C : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K g h C)
    {x : M} (hx : x ∈ K) :
    exists
      μ : Fin (Module.finrank Real (TangentSpace I x)) -> Real,
    exists
      basis :
        Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
          (TangentSpace I x),
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) g x basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I x)))) ∧
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis
        (TensorInner.Tensor0S.Coordinates.diagonalInvMetric μ) ∧
      (forall i : Fin (Module.finrank Real (TangentSpace I x)), 0 <= μ i) ∧
      (forall i : Fin (Module.finrank Real (TangentSpace I x)), μ i <= C) := by
  classical
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let core : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let _ := core
  let normedAddCommGroup : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _
      D.toCore
  let _ := normedAddCommGroup
  let innerProductSpace : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let _ := innerProductSpace
  let T : TangentSpace I x →ₗ[Real] TangentSpace I x :=
    ((TensorInner.Fiber.tangentFlatEquiv (I := I) g x).symm.toLinearMap).comp
      (TensorInner.Fiber.tangentFlatEquiv (I := I) h x).toLinearMap
  have hTg (X Y : TangentSpace I x) :
      g.inner x (T X) Y = h.inner x X Y := by
    change (TensorInner.Fiber.tangentFlatEquiv (I := I) g x
        ((TensorInner.Fiber.tangentFlatEquiv (I := I) g x).symm
          ((TensorInner.Fiber.tangentFlatEquiv (I := I) h x) X))) Y =
      h.inner x X Y
    rw [(TensorInner.Fiber.tangentFlatEquiv (I := I) g x).apply_symm_apply]
    rfl
  have hT : T.IsSymmetric := by
    intro X Y
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (T X) Y,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D X (T Y)]
    calc
      g.inner x (T X) Y = h.inner x X Y := hTg X Y
      _ = h.inner x Y X := h.symm x X Y
      _ = g.inner x (T Y) X := (hTg Y X).symm
      _ = g.inner x X (T Y) := g.symm x (T Y) X
  let n := Module.finrank Real (TangentSpace I x)
  have hn : Module.finrank Real (TangentSpace I x) = n := rfl
  let ob := hT.eigenvectorBasis hn
  let basis : Module.Basis (Fin n) Real (TangentSpace I x) := ob.toBasis
  let lam : Fin n -> Real := fun i => hT.eigenvalues hn i
  let μ : Fin n -> Real := fun i => (lam i)⁻¹
  have hg_orth :
      forall i j : Fin n,
        g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have hij := ob.inner_eq_ite i j
    have hinner :
        Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change D.inner (ob i) (ob j) = if i = j then 1 else 0
    exact hinner.symm.trans hij
  have hT_eig (i : Fin n) :
      T (basis i) = lam i • basis i := by
    simp [basis, lam, ob, hT.apply_eigenvectorBasis hn i]
  have hh_diag :
      forall i j : Fin n,
        h.inner x (basis i) (basis j) = if i = j then lam i else 0 := by
    intro i j
    calc
      h.inner x (basis i) (basis j) =
          g.inner x (T (basis i)) (basis j) := (hTg (basis i) (basis j)).symm
      _ = g.inner x (lam i • basis i) (basis j) := by rw [hT_eig i]
      _ = if i = j then lam i else 0 := by
          by_cases hij : i = j
          · simp [hij, hg_orth]
          · simp [hij, hg_orth]
  have hginv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) g x basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) := by
    intro i j
    constructor
    · simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
        TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hg_orth]
    · simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
        TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hg_orth]
  have ellipticity_pos : forall i : Fin n, 0 < lam i := by
    intro i
    have hne : basis i ≠ 0 := by
      simpa [basis] using ob.orthonormal.ne_zero i
    have hpos : 0 < h.inner x (basis i) (basis i) := h.pos x (basis i) hne
    have hii := hh_diag i i
    rw [hii] at hpos
    simpa using hpos
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hEq.1
  have hlam_lower : forall i : Fin n, C⁻¹ <= lam i := by
    intro i
    have hlow := (hEq.2 x hx (basis i)).1
    have hgii := hg_orth i i
    have hhii := hh_diag i i
    simpa [hgii, hhii] using hlow
  have hμ_nonneg : forall i : Fin n, 0 <= μ i := by
    intro i
    exact le_of_lt (inv_pos.mpr (ellipticity_pos i))
  have hμ_le : forall i : Fin n, μ i <= C := by
    intro i
    have h :=
      (one_div_le (ellipticity_pos i) hC_pos).mpr (by
        simpa [one_div] using hlam_lower i)
    simpa [μ, one_div] using h
  have hhinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.diagonalInvMetric μ) := by
    intro i j
    have hμlam (i : Fin n) : μ i * lam i = 1 := by
      simpa [μ] using inv_mul_cancel₀ (ne_of_gt (ellipticity_pos i))
    have hlamμ (i : Fin n) : lam i * μ i = 1 := by
      simpa [μ] using mul_inv_cancel₀ (ne_of_gt (ellipticity_pos i))
    constructor
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j
          simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hh_diag, hμlam]
        · simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hh_diag, hij]
      · intro k _ hk
        simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, Ne.symm hk]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst j
          simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hh_diag, hlamμ]
        · simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hh_diag, hij]
      · intro k _ hk
        simp [TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hk]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  exact ⟨μ, basis, hginv, hhinv, hμ_nonneg, hμ_le⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricUniformEquivalentOn_symm
    {K : Set M} {g h : SmoothRiemannianMetric I M} {C : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K g h C) :
    Bounds.MetricUniformEquivalentOn (I := I) K h g C := by
  constructor
  · exact hEq.1
  · intro x hx v
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hEq.1
    have hC_nonneg : 0 <= C := le_of_lt hC_pos
    have hCinv_nonneg : 0 <= C⁻¹ := inv_nonneg.mpr hC_nonneg
    have hlow := (hEq.2 x hx v).1
    have hhigh := (hEq.2 x hx v).2
    constructor
    · calc
        C⁻¹ * h.inner x v v <= C⁻¹ * (C * g.inner x v v) :=
          mul_le_mul_of_nonneg_left hhigh hCinv_nonneg
        _ = g.inner x v v := by
          field_simp [hC_pos.ne']
    · calc
        g.inner x v v = C * (C⁻¹ * g.inner x v v) := by
          field_simp [hC_pos.ne']
        _ <= C * h.inner x v v :=
          mul_le_mul_of_nonneg_left hlow hC_nonneg

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
private theorem metricField_zero
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x = metricTensor0S (I := I) g x := by
  ext v
  rw [Connection.MetricCompatibility.Tensor.metricTensorField_apply, metricTensor0S_apply]

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
private theorem covOrder_zero_point
    [Module.Finite ℝ E]
    (g gRef : SmoothRiemannianMetric I M) (x : M) {C : Real} (hC1 : 1 ≤ C)
    (hpair : ∀ v : TangentSpace I x,
      C⁻¹ * g.inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * g.inner x v v) :
    Bounds.metricCovDerivNorm (I := I) 0 g gRef x ≤
      C * Real.sqrt (Module.finrank Real E : Real) := by
  classical
  have hcomp := sqrt_normSq0S_le_of_metric_equiv
    (I := I) (g := g) (h := gRef) x 2 hC1 hpair (metricTensor0S (I := I) g x)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro a b
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' a b
  have hself :
      TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) =
        (Module.finrank Real E : Real) := by
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) g basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) hinv
    have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
    rw [Fintype.card_fin, hfr] at hcard
    exact hcard
  have hcov :
      Bounds.metricCovDerivNorm (I := I) 0 g gRef x =
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x 2
          (metricTensor0S (I := I) g x)) := by
    simp only [Bounds.metricCovDerivNorm, metricCovDeriv_eq_covDerivOfField]
    change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x 2
        (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x)) =
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x 2
        (metricTensor0S (I := I) g x))
    rw [metricField_zero]
  have hC0 : (0 : Real) ≤ C := le_trans zero_le_one hC1
  have hsq : Real.sqrt (C ^ 2) = C := by
    rw [Real.sqrt_sq hC0]
  rw [hcov]
  calc
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef x 2
        (metricTensor0S (I := I) g x)) ≤
      Real.sqrt (C ^ 2) * Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 2
        (metricTensor0S (I := I) g x)) := hcomp
    _ = C * Real.sqrt (Module.finrank Real E : Real) := by rw [hsq, hself]

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
theorem covOrder_zero_le
    [Module.Finite ℝ E]
    {K : Set M} (g gRef : SmoothRiemannianMetric I M) {C : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef g C) :
    Bounds.MetricCovDerivOrderBoundOn (I := I) K 0 g gRef
      (C * Real.sqrt (Module.finrank Real E : Real)) := by
  intro x hx
  have hsymm := metricUniformEquivalentOn_symm (I := I) hEq
  exact covOrder_zero_point (I := I) g gRef x hEq.1 (hsymm.2 x hx)

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_normSq0S_three_le_of_metricUniformEquivalentOn
    {K : Set M} {g h : SmoothRiemannianMetric I M} {C : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K g h C)
    {x : M} (hx : x ∈ K)
    (A : TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A) <=
      Real.sqrt (C ^ 3) *
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 3 A) := by
  obtain ⟨μ, basis, hginv, hhinv, hμ_nonneg, hμ_le⟩ :=
    exists_diagInv_of_metricUniformEquivalentOn
      (I := I) (K := K) (g := g) (h := h) (C := C) hEq hx
  exact
    sqrt_normSq0S_three_diag_le
      (I := I) (g := g) (h := h) (x := x)
      (hC := le_trans zero_le_one hEq.1) basis μ C
      hginv hhinv hμ_nonneg hμ_le A

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_normSq0S_three_le_of_metricUniformEquivalentOn_symm
    {K : Set M} {g h : SmoothRiemannianMetric I M} {C : Real}
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K g h C)
    {x : M} (hx : x ∈ K)
    (A : TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 3 A) <=
      Real.sqrt (C ^ 3) *
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A) :=
  sqrt_normSq0S_three_le_of_metricUniformEquivalentOn
    (I := I) (K := K) (g := h) (h := g) (C := C)
    (metricUniformEquivalentOn_symm (I := I) hEq) hx A

omit [SigmaCompactSpace M] in
theorem covOne_le_connectionDifference
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u K : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (hxK : x ∈ K)
    (base var C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K (g base) (g var) C)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) (g var) gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0)
    (hmetric_id : ∀ i j : Idx,
      (g var).inner x (frame i x) (frame j x) =
        if i = j then 1 else 0) :
    Bounds.metricCovDerivNorm (I := I) 1 (g var) (g base) x <=
      Real.sqrt (C ^ 3) *
        (2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSqRS
              (I := I) (g := g var) (x := x) 1 2
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
                ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base) x))) := by
  let A :=
    metricCovDeriv (I := I) (g var) (g base) 1 x
  have hcompare :
      Bounds.metricCovDerivNorm (I := I) 1 (g var) (g base) x <=
        Real.sqrt (C ^ 3) *
          Real.sqrt
            (TensorInner.FiberMetric.normSq0S (I := I) (g var) x 3 A) := by
    simpa [Bounds.metricCovDerivNorm, A] using
      sqrt_normSq0S_three_le_of_metricUniformEquivalentOn_symm
        (I := I) (K := K) (g := g base) (h := g var) (C := C)
        hEq hxK A
  have hgamma :=
    (metricGammaEquiv
      (I := I) g gInv frame hframe hu hx base var
      hinv hinv_id hmetric_id).2
  exact le_trans hcompare
    (mul_le_mul_of_nonneg_left hgamma (Real.sqrt_nonneg _))

omit [SigmaCompactSpace M] in
theorem connectionDifference_le_covOne
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u K : Set M}
    (g : Real -> SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (hxK : x ∈ K)
    (base var C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K (g base) (g var) C)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) (g var) gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0)
    (hmetric_id : ∀ i j : Idx,
      (g var).inner x (frame i x) (frame j x) =
        if i = j then 1 else 0) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := g var) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection var)
            ((Bounds.lcMetricFamily (I := I) (M := M) g).connection base) x)) <=
      (3 / 2 : Real) *
        (Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 (g var) (g base) x) := by
  let A :=
    metricCovDeriv (I := I) (g var) (g base) 1 x
  have hnorm :
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) (g var) x 3 A) <=
        Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 (g var) (g base) x := by
    simpa [Bounds.metricCovDerivNorm, A] using
      sqrt_normSq0S_three_le_of_metricUniformEquivalentOn
        (I := I) (K := K) (g := g base) (h := g var) (C := C)
        hEq hxK A
  have hgamma :=
    (metricGammaEquiv
      (I := I) g gInv frame hframe hu hx base var
      hinv hinv_id hmetric_id).1
  exact le_trans hgamma
    (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : Real) <= 3 / 2))

omit [SigmaCompactSpace M] in
theorem covOne_le_diff
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u K : Set M}
    (h gRef : SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) h gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0)
    (hmetric_id : ∀ i j : Idx,
      h.inner x (frame i x) (frame j x) =
        if i = j then 1 else 0) :
    Bounds.metricCovDerivNorm (I := I) 1 h gRef x <=
      Real.sqrt (C ^ 3) *
        (2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSqRS
              (I := I) (g := h) (x := x) 1 2
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x))) := by
  let pair : Real -> SmoothRiemannianMetric I M :=
    fun s => if s = (0 : Real) then gRef else h
  have hEq' :
      Bounds.MetricUniformEquivalentOn (I := I) K (pair 0) (pair 1) C := by
    simpa [pair] using hEq
  have hinv' :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) (pair 1) gInv frame := by
    simpa [pair] using hinv
  have hmetric_id' : ∀ i j : Idx,
      (pair 1).inner x (frame i x) (frame j x) =
        if i = j then 1 else 0 := by
    simpa [pair] using hmetric_id
  have hmain :=
    covOne_le_connectionDifference
      (I := I) (K := K) (u := u) pair gInv frame hframe hu hx hxK
      (base := 0) (var := 1) (C := C)
      hEq' hinv' hinv_id hmetric_id'
  simpa [pair, Bounds.lcMetricFamily] using hmain

omit [SigmaCompactSpace M] in
theorem diff_le_covOne
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u K : Set M}
    (h gRef : SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) h gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0)
    (hmetric_id : ∀ i j : Idx,
      h.inner x (frame i x) (frame j x) =
        if i = j then 1 else 0) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := h) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              x)) <=
      (3 / 2 : Real) *
        (Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 h gRef x) := by
  let pair : Real -> SmoothRiemannianMetric I M :=
    fun s => if s = (0 : Real) then gRef else h
  have hEq' :
      Bounds.MetricUniformEquivalentOn (I := I) K (pair 0) (pair 1) C := by
    simpa [pair] using hEq
  have hinv' :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) (pair 1) gInv frame := by
    simpa [pair] using hinv
  have hmetric_id' : ∀ i j : Idx,
      (pair 1).inner x (frame i x) (frame j x) =
        if i = j then 1 else 0 := by
    simpa [pair] using hmetric_id
  have hmain :=
    connectionDifference_le_covOne
      (I := I) (K := K) (u := u) pair gInv frame hframe hu hx hxK
      (base := 0) (var := 1) (C := C)
      hEq' hinv' hinv_id hmetric_id'
  simpa [pair, Bounds.lcMetricFamily] using hmain

omit [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem diffNormSq_eq_l2
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}
    (h gRef : SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) h gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0) :
    TensorInner.FiberMetric.normSqRS
        (I := I) (g := h) (x := x) 1 2
        (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
          (I := I)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x) =
      DifferentialGeometry.Geometry.Connection.componentL2Sq3
        (fun a b e : Idx =>
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
              frame hframe x a b e -
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              frame hframe x a b e) := by
  let pair : Real -> SmoothRiemannianMetric I M :=
    fun s => if s = (0 : Real) then gRef else h
  have hinv' :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) ((Bounds.lcMetricFamily (I := I) (M := M) pair).metric 1)
        gInv frame := by
    simpa [pair, Bounds.lcMetricFamily] using hinv
  have hmain :=
    DifferentialGeometry.Geometry.Connection.normSqRS_connectionDifference_eq_componentL2Sq3
      (I := I) (G := Bounds.lcMetricFamily (I := I) (M := M) pair)
      gInv frame hframe hu hx
      (base := 0) (var := 1) hinv' hinv_id
  simpa [pair, Bounds.lcMetricFamily] using hmain

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem normSqRS_one_two_eq_componentL2Sq3
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 2 x) :
    TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2 A =
      DifferentialGeometry.Geometry.Connection.componentL2Sq3
        (fun a b e : Idx =>
          TensorField.Coordinates.componentRS (I := I) basis A
            (fun _ : Fin 1 => e)
            (fun q : Fin 2 => if q = 0 then a else b)) := by
  classical
  rw [TensorInner.TensorRS.normSqRS_one_two_identity_eq_sum
    (I := I) h x basis hinv A]
  rw [DifferentialGeometry.Geometry.Connection.componentL2Sq3_eq_sum_upper_first]
  simp only [TensorField.Coordinates.componentRSField_apply, TensorField.Coordinates.componentRS_apply]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
theorem applyCons3
    {Idx : Type*}
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (A : TensorField.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (a : Idx) (tail : Fin 2 -> Idx) :
    A (fun q : Fin 3 => basis ((Fin.cons a tail : Fin 3 -> Idx) q)) =
      A (Fin.cons (basis a) (fun q : Fin 2 => basis (tail q))) := by
  have hslots :
      (fun q : Fin 3 => basis ((Fin.cons a tail : Fin 3 -> Idx) q)) =
        Fin.cons (basis a) (fun q : Fin 2 => basis (tail q)) := by
    funext q
    fin_cases q <;> rfl
  rw [hslots]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem coord_eq_inner_id
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (a : Idx) (V : TangentSpace I x) :
    basis.coord a V = h.inner x (basis a) V := by
  have hcoord :=
    TensorInner.Cotangent.coord_eq_sum_inverseMetric_mul_inner
      (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
      hinv a V
  simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric]
    using hcoord

omit [SigmaCompactSpace M] in
theorem covOneCompDiff
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (a b c : Idx) :
    TensorField.Coordinates.component0S (I := I) basis
        (metricCovDeriv (I := I) h gRef 1 x)
        (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c)) =
      TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
          (fun _ : Fin 1 => b)
          (fun q : Fin 2 => if q = 0 then a else c) +
        TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
          (fun _ : Fin 1 => c)
          (fun q : Fin 2 => if q = 0 then a else b) := by
  classical
  let covH := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h
  let covG := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef
  let alpha := Connection.MetricCompatibility.Tensor.metricTensorField (I := I) h
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis a)).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis b)).choose
  let Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis c)).choose
  have hX : X x = basis a :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis a)).choose_spec
  have hY : Y x = basis b :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis b)).choose_spec
  have hZ : Z x = basis c :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis c)).choose_spec
  have hleft :
      TensorField.Coordinates.component0S (I := I) basis
          (metricCovDeriv (I := I) h gRef 1 x)
          (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c)) =
        Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 covG X alpha x
          (fun q : Fin 2 => if q = 0 then Y x else Z x) := by
    rw [TensorField.Coordinates.component0S_apply]
    rw [applyCons3 (I := I) basis
      (metricCovDeriv (I := I) h gRef 1 x)
      a (fun q : Fin 2 => if q = 0 then b else c)]
    have htail :
        (fun q : Fin 2 => basis (if q = 0 then b else c)) =
          (fun q : Fin 2 => if q = 0 then Y x else Z x) := by
      funext q
      fin_cases q <;> simp [hY, hZ]
    rw [← hX, htail]
    change
      metricCovDeriv (I := I) h gRef 1 x
          (Fin.cons (X x) (fun q : Fin 2 => if q = 0 then Y x else Z x)) =
        Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 covG X (metricCovDeriv (I := I) h gRef 0) x
          (fun q : Fin 2 => if q = 0 then Y x else Z x)
    simpa [covG] using
      metricCovDeriv_one_apply_section (I := I) h gRef X x
        (fun q : Fin 2 => if q = 0 then Y x else Z x)
  have hnabla :
      Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 covG X alpha x
          (fun q : Fin 2 => if q = 0 then Y x else Z x) =
        alpha x
          (fun q : Fin 2 =>
            if q = 0 then
              ((CovariantDerivative.difference covH covG x) (Y x)) (X x)
            else Z x) +
          alpha x
            (fun q : Fin 2 =>
              if q = 0 then Y x
              else ((CovariantDerivative.difference covH covG x) (Z x)) (X x)) := by
    have hsub :=
      Connection.TensorNabla.Iterated.nabla0SFun_sub_cov_two
        (I := I) covH covG X Y Z alpha x
    have hzero :
        Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := M) 2 covH X alpha x = 0 := by
      simpa [covH, alpha] using
        Connection.MetricCompatibility.Tensor.nabla_metric_zero (I := I) covH h
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
            (I := I) h) X x
    let slots : Fin 2 -> TangentSpace I x :=
      fun q : Fin 2 => if q = 0 then Y x else Z x
    let N : Real :=
      Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 covG X alpha x slots
    let T1 : Real :=
      alpha x
        (fun q : Fin 2 =>
          if q = 0 then
            ((CovariantDerivative.difference covH covG x) (Y x)) (X x)
          else Z x)
    let T2 : Real :=
      alpha x
        (fun q : Fin 2 =>
          if q = 0 then Y x
          else ((CovariantDerivative.difference covH covG x) (Z x)) (X x))
    have hraw : 0 - N = -(T1 + T2) := by
      rw [hzero] at hsub
      let NG := Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 covG X alpha x
      change ((0 - NG) slots = _) at hsub
      rw [show (0 - NG) = 0 + -NG by exact sub_eq_add_neg 0 NG,
        add_apply,
        TensorField.Tensor0SSpace.zero_apply, zero_add,
        show -NG = (-1 : Real) • NG by exact (neg_one_smul Real NG).symm,
        TensorField.Tensor0SSpace.smul_apply, neg_one_smul] at hsub
      simpa [slots, N, T1, T2, NG] using hsub
    have hN : N = T1 + T2 := by
      linarith
    simpa [slots, N, T1, T2] using hN
  have hterm1 :
      alpha x
          (fun q : Fin 2 =>
            if q = 0 then
              ((CovariantDerivative.difference covH covG x) (Y x)) (X x)
            else Z x) =
        TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) covH covG x)
          (fun _ : Fin 1 => c)
          (fun q : Fin 2 => if q = 0 then a else b) := by
    rw [componentRS_eq_gen, Connection.TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt]
    rw [coord_eq_inner_id (I := I) h basis hinv c]
    simp only [Fin.isValue, hY, hX, hZ, Connection.MetricCompatibility.Tensor.metricTensorField_apply,
      ↓reduceIte, one_ne_zero, alpha]
    exact h.symm x
      (((CovariantDerivative.difference covH covG x) (basis b)) (basis a))
      (basis c)
  have hterm2 :
      alpha x
          (fun q : Fin 2 =>
            if q = 0 then Y x
            else ((CovariantDerivative.difference covH covG x) (Z x)) (X x)) =
        TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) covH covG x)
          (fun _ : Fin 1 => b)
          (fun q : Fin 2 => if q = 0 then a else c) := by
    rw [componentRS_eq_gen, Connection.TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt]
    rw [coord_eq_inner_id (I := I) h basis hinv b]
    simp [alpha, Connection.MetricCompatibility.Tensor.metricTensorField_apply, hX, hY, hZ]
  calc
    TensorField.Coordinates.component0S (I := I) basis
        (metricCovDeriv (I := I) h gRef 1 x)
        (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c)) =
      Connection.TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 covG X alpha x
          (fun q : Fin 2 => if q = 0 then Y x else Z x) := hleft
    _ = alpha x
          (fun q : Fin 2 =>
            if q = 0 then
              ((CovariantDerivative.difference covH covG x) (Y x)) (X x)
            else Z x) +
          alpha x
            (fun q : Fin 2 =>
              if q = 0 then Y x
              else ((CovariantDerivative.difference covH covG x) (Z x)) (X x)) := hnabla
    _ =
      TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
          (fun _ : Fin 1 => b)
          (fun q : Fin 2 => if q = 0 then a else c) +
        TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
          (fun _ : Fin 1 => c)
          (fun q : Fin 2 => if q = 0 then a else b) := by
        rw [hterm1, hterm2]
        simp [covH, covG, add_comm]

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem connectionDifferenceBasisSymm
    {Idx : Type*}
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (a b : Idx) :
    ((CovariantDerivative.difference
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (basis b)) (basis a) =
      ((CovariantDerivative.difference
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (basis a)) (basis b) := by
  classical
  let covH := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h
  let covG := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis a)).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis b)).choose
  have hX : X x = basis a :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis a)).choose_spec
  have hY : Y x = basis b :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis b)).choose_spec
  have hXd :
      MDiffAt (T% (fun p : M => X p)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYd :
      MDiffAt (T% (fun p : M => Y p)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hdY :
      ((CovariantDerivative.difference covH covG x) (Y x)) (X x) =
        ((covH (fun p : M => Y p) x) (X x)) -
          ((covG (fun p : M => Y p) x) (X x)) := by
    have hdiff :=
      IsCovariantDerivativeOn.difference_apply
        (hcov := covH.isCovariantDerivativeOnUniv)
        (hcov' := covG.isCovariantDerivativeOnUniv)
        (σ := fun p : M => Y p) (x := x) (hx := by trivial) hYd
    exact congrArg (fun L : TangentSpace I x →L[Real] TangentSpace I x =>
      L (X x)) hdiff
  have hdX :
      ((CovariantDerivative.difference covH covG x) (X x)) (Y x) =
        ((covH (fun p : M => X p) x) (Y x)) -
          ((covG (fun p : M => X p) x) (Y x)) := by
    have hdiff :=
      IsCovariantDerivativeOn.difference_apply
        (hcov := covH.isCovariantDerivativeOnUniv)
        (hcov' := covG.isCovariantDerivativeOnUniv)
        (σ := fun p : M => X p) (x := x) (hx := by trivial) hXd
    exact congrArg (fun L : TangentSpace I x →L[Real] TangentSpace I x =>
      L (Y x)) hdiff
  have htorH :=
    DifferentialGeometry.Geometry.Connection.torsion_free_apply (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
        (I := I) h)
      (X := fun p : M => X p) (Y := fun p : M => Y p) hXd hYd
  have htorG :=
    DifferentialGeometry.Geometry.Connection.torsion_free_apply (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
        (I := I) gRef)
      (X := fun p : M => X p) (Y := fun p : M => Y p) hXd hYd
  have hsub :
      ((covH (fun p : M => Y p) x) (X x)) -
          ((covG (fun p : M => Y p) x) (X x)) =
        ((covH (fun p : M => X p) x) (Y x)) -
          ((covG (fun p : M => X p) x) (Y x)) := by
    have htor : ((covH (fun p : M => Y p) x) (X x)) -
          ((covH (fun p : M => X p) x) (Y x)) =
        ((covG (fun p : M => Y p) x) (X x)) -
          ((covG (fun p : M => X p) x) (Y x)) := by
      rw [htorH, htorG]
    exact sub_eq_sub_iff_sub_eq_sub.mp htor
  calc
    ((CovariantDerivative.difference
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (basis b)) (basis a)
        = ((CovariantDerivative.difference covH covG x) (Y x)) (X x) := by
          simp [covH, covG, hX, hY]
    _ = ((covH (fun p : M => Y p) x) (X x)) -
          ((covG (fun p : M => Y p) x) (X x)) := hdY
    _ = ((covH (fun p : M => X p) x) (Y x)) -
          ((covG (fun p : M => X p) x) (Y x)) := hsub
    _ = ((CovariantDerivative.difference covH covG x) (X x)) (Y x) := hdX.symm
    _ = ((CovariantDerivative.difference
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (basis a)) (basis b) := by
          simp [covH, covG, hX, hY]

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem connectionDifferenceCompSymm
    {Idx : Type*} [Fintype Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (a b e : Idx) :
    TensorField.Coordinates.componentRS (I := I) basis
        (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
          (I := I)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (fun _ : Fin 1 => e)
        (fun q : Fin 2 => if q = 0 then a else b) =
      TensorField.Coordinates.componentRS (I := I) basis
        (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
          (I := I)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
        (fun _ : Fin 1 => e)
        (fun q : Fin 2 => if q = 0 then b else a) := by
  rw [componentRS_eq_gen, Connection.TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt]
  rw [componentRS_eq_gen, Connection.TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt]
  exact congrArg (basis.coord e)
    (connectionDifferenceBasisSymm (I := I) h gRef basis a b)

omit [SigmaCompactSpace M] in
theorem covOne_le_diff_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (hcombo :
      ∀ a b c : Idx,
        TensorField.Coordinates.component0S (I := I) basis
            (metricCovDeriv (I := I) h gRef 1 x)
            (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c)) =
          TensorField.Coordinates.componentRS (I := I) basis
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x)
              (fun _ : Fin 1 => b)
              (fun q : Fin 2 => if q = 0 then a else c) +
            TensorField.Coordinates.componentRS (I := I) basis
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x)
              (fun _ : Fin 1 => c)
              (fun q : Fin 2 => if q = 0 then a else b)) :
    Real.sqrt
        (TensorInner.FiberMetric.normSq0S (I := I) h x 3
          (metricCovDeriv (I := I) h gRef 1 x)) <=
      2 *
        Real.sqrt
          (TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2
            (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
              (I := I)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
                x)) := by
  classical
  let A0 :=
    metricCovDeriv (I := I) h gRef 1 x
  let D0 :=
    Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
      (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x
  let A : Idx -> Idx -> Idx -> Real :=
    fun a b c =>
      TensorField.Coordinates.component0S (I := I) basis A0
        (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c))
  let D : Idx -> Idx -> Idx -> Real :=
    fun a b e =>
      TensorField.Coordinates.componentRS (I := I) basis D0
        (fun _ : Fin 1 => e)
        (fun q : Fin 2 => if q = 0 then a else b)
  have hA :
      TensorInner.FiberMetric.normSq0S (I := I) h x 3 A0 =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3 A := by
    exact
      DifferentialGeometry.Geometry.Connection.normSq0S_three_eq_componentL2Sq3_of_components
        (I := I) h x basis hinv A0 A (by intro d a b; rfl)
  have hD :
      TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2 D0 =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3 D := by
    exact normSqRS_one_two_eq_componentL2Sq3 (I := I) h basis hinv D0
  have hmain :
      Real.sqrt (DifferentialGeometry.Geometry.Connection.componentL2Sq3 A) <=
        2 * Real.sqrt (DifferentialGeometry.Geometry.Connection.componentL2Sq3 D) := by
    exact DifferentialGeometry.Geometry.Connection.metricCov_l2_le (Idx := Idx) A D (by
      intro a b c
      simpa [A, D, A0, D0, add_comm, add_left_comm, add_assoc] using hcombo a b c)
  rw [hA, hD]
  exact hmain

omit [SigmaCompactSpace M] in
theorem covOne_le_diff_basis_lc
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    Real.sqrt
        (TensorInner.FiberMetric.normSq0S (I := I) h x 3
          (metricCovDeriv (I := I) h gRef 1 x)) <=
      2 *
        Real.sqrt
          (TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2
            (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
              (I := I)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
                x)) := by
  exact covOne_le_diff_basis (I := I) h gRef basis hinv
    (fun a b c => covOneCompDiff (I := I) h gRef basis hinv a b c)

omit [SigmaCompactSpace M] in
theorem diff_le_covOne_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (hcombo :
      ∀ a b e : Idx,
        2 *
          TensorField.Coordinates.componentRS (I := I) basis
            (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
              (I := I)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
                x)
            (fun _ : Fin 1 => e)
            (fun q : Fin 2 => if q = 0 then a else b) =
          TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons a (fun q : Fin 2 => if q = 0 then b else e)) +
            TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons b (fun q : Fin 2 => if q = 0 then a else e)) -
            TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons e (fun q : Fin 2 => if q = 0 then a else b))) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              x)) <=
      (3 / 2 : Real) *
        Real.sqrt
          (TensorInner.FiberMetric.normSq0S (I := I) h x 3
            (metricCovDeriv (I := I) h gRef 1 x)) := by
  classical
  let A0 :=
    metricCovDeriv (I := I) h gRef 1 x
  let D0 :=
    Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
      (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x
  let A : Idx -> Idx -> Idx -> Real :=
    fun a b c =>
      TensorField.Coordinates.component0S (I := I) basis A0
        (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c))
  let D : Idx -> Idx -> Idx -> Real :=
    fun a b e =>
      TensorField.Coordinates.componentRS (I := I) basis D0
        (fun _ : Fin 1 => e)
        (fun q : Fin 2 => if q = 0 then a else b)
  have hA :
      TensorInner.FiberMetric.normSq0S (I := I) h x 3 A0 =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3 A := by
    exact
      DifferentialGeometry.Geometry.Connection.normSq0S_three_eq_componentL2Sq3_of_components
        (I := I) h x basis hinv A0 A (by intro d a b; rfl)
  have hD :
      TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2 D0 =
        DifferentialGeometry.Geometry.Connection.componentL2Sq3 D := by
    exact normSqRS_one_two_eq_componentL2Sq3 (I := I) h basis hinv D0
  have hmain :
      Real.sqrt (DifferentialGeometry.Geometry.Connection.componentL2Sq3 D) <=
        (3 / 2 : Real) * Real.sqrt (DifferentialGeometry.Geometry.Connection.componentL2Sq3 A) := by
    exact DifferentialGeometry.Geometry.Connection.gammaSub_l2_le (Idx := Idx) A D (by
      intro a b e
      simpa [A, D, A0, D0, add_comm, add_left_comm, add_assoc] using hcombo a b e)
  rw [hA, hD]
  exact hmain

omit [SigmaCompactSpace M] in
theorem connectionDifferenceCompEq
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (a b e : Idx) :
    2 *
        TensorField.Coordinates.componentRS (I := I) basis
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x)
          (fun _ : Fin 1 => e)
          (fun q : Fin 2 => if q = 0 then a else b) =
      TensorField.Coordinates.component0S (I := I) basis
          (metricCovDeriv (I := I) h gRef 1 x)
          (Fin.cons a (fun q : Fin 2 => if q = 0 then b else e)) +
        TensorField.Coordinates.component0S (I := I) basis
          (metricCovDeriv (I := I) h gRef 1 x)
          (Fin.cons b (fun q : Fin 2 => if q = 0 then a else e)) -
        TensorField.Coordinates.component0S (I := I) basis
          (metricCovDeriv (I := I) h gRef 1 x)
          (Fin.cons e (fun q : Fin 2 => if q = 0 then a else b)) := by
  classical
  let A0 := metricCovDeriv (I := I) h gRef 1 x
  let D0 :=
    Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
      (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef) x
  let A : Idx -> Idx -> Idx -> Real := fun i j k =>
    TensorField.Coordinates.component0S (I := I) basis A0
      (Fin.cons i (fun q : Fin 2 => if q = 0 then j else k))
  let D : Idx -> Idx -> Idx -> Real := fun i j k =>
    TensorField.Coordinates.componentRS (I := I) basis D0
      (fun _ : Fin 1 => k)
      (fun q : Fin 2 => if q = 0 then i else j)
  have hAabe : A a b e = D a e b + D a b e := by
    simpa [A, D, A0, D0] using
      covOneCompDiff (I := I) h gRef basis hinv a b e
  have hAbae : A b a e = D b e a + D b a e := by
    simpa [A, D, A0, D0] using
      covOneCompDiff (I := I) h gRef basis hinv b a e
  have hAeab : A e a b = D e b a + D e a b := by
    simpa [A, D, A0, D0] using
      covOneCompDiff (I := I) h gRef basis hinv e a b
  have hsym_ba : D b a e = D a b e := by
    simpa [D, D0] using
      connectionDifferenceCompSymm (I := I) h gRef basis b a e
  have hsym_ae : D a e b = D e a b := by
    simpa [D, D0] using
      connectionDifferenceCompSymm (I := I) h gRef basis a e b
  have hsym_be : D b e a = D e b a := by
    simpa [D, D0] using
      connectionDifferenceCompSymm (I := I) h gRef basis b e a
  change 2 * D a b e = A a b e + A b a e - A e a b
  calc
    2 * D a b e = D a b e + D a b e := by ring
    _ = (D a e b + D a b e) + (D b e a + D b a e) -
        (D e b a + D e a b) := by
          rw [hsym_ba, hsym_ae, hsym_be]
          ring
    _ = A a b e + A b a e - A e a b := by
          rw [hAabe, hAbae, hAeab]

omit [SigmaCompactSpace M] in
theorem diff_le_covOne_basis_lc
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (h gRef : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              x)) <=
      (3 / 2 : Real) *
        Real.sqrt
          (TensorInner.FiberMetric.normSq0S (I := I) h x 3
            (metricCovDeriv (I := I) h gRef 1 x)) := by
  exact diff_le_covOne_basis (I := I) h gRef basis hinv
    (fun a b e => connectionDifferenceCompEq (I := I) h gRef basis hinv a b e)

omit [SigmaCompactSpace M] in
theorem covOne_le_diff_basis_ref
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {K : Set M}
    (h gRef : SmoothRiemannianMetric I M) {x : M} (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (hcombo :
      ∀ a b c : Idx,
        TensorField.Coordinates.component0S (I := I) basis
            (metricCovDeriv (I := I) h gRef 1 x)
            (Fin.cons a (fun q : Fin 2 => if q = 0 then b else c)) =
          TensorField.Coordinates.componentRS (I := I) basis
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x)
              (fun _ : Fin 1 => b)
              (fun q : Fin 2 => if q = 0 then a else c) +
            TensorField.Coordinates.componentRS (I := I) basis
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x)
              (fun _ : Fin 1 => c)
              (fun q : Fin 2 => if q = 0 then a else b)) :
    Bounds.metricCovDerivNorm (I := I) 1 h gRef x <=
      Real.sqrt (C ^ 3) *
        (2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSqRS
              (I := I) (g := h) (x := x) 1 2
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x))) := by
  let A0 :=
    metricCovDeriv (I := I) h gRef 1 x
  have hcompare :
      Bounds.metricCovDerivNorm (I := I) 1 h gRef x <=
        Real.sqrt (C ^ 3) *
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A0) := by
    simpa [Bounds.metricCovDerivNorm, A0] using
      sqrt_normSq0S_three_le_of_metricUniformEquivalentOn_symm
        (I := I) (K := K) (g := gRef) (h := h) (C := C)
        hEq hxK A0
  have hbasis :=
    covOne_le_diff_basis (I := I) h gRef basis hinv hcombo
  exact le_trans hcompare
    (mul_le_mul_of_nonneg_left hbasis (Real.sqrt_nonneg _))

omit [SigmaCompactSpace M] in
theorem covOne_le_diff_basis_ref_lc
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {K : Set M}
    (h gRef : SmoothRiemannianMetric I M) {x : M} (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    Bounds.metricCovDerivNorm (I := I) 1 h gRef x <=
      Real.sqrt (C ^ 3) *
        (2 *
          Real.sqrt
            (TensorInner.FiberMetric.normSqRS
              (I := I) (g := h) (x := x) 1 2
              (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
                (I := I)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
                (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
                  gRef) x))) := by
  exact covOne_le_diff_basis_ref (I := I) h gRef hxK C hEq basis hinv
    (fun a b c => covOneCompDiff (I := I) h gRef basis hinv a b c)

omit [SigmaCompactSpace M] in
theorem diff_le_covOne_basis_ref
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {K : Set M}
    (h gRef : SmoothRiemannianMetric I M) {x : M} (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (hcombo :
      ∀ a b e : Idx,
        2 *
          TensorField.Coordinates.componentRS (I := I) basis
            (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
              (I := I)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
                x)
            (fun _ : Fin 1 => e)
            (fun q : Fin 2 => if q = 0 then a else b) =
          TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons a (fun q : Fin 2 => if q = 0 then b else e)) +
            TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons b (fun q : Fin 2 => if q = 0 then a else e)) -
            TensorField.Coordinates.component0S (I := I) basis
              (metricCovDeriv (I := I) h gRef 1 x)
              (Fin.cons e (fun q : Fin 2 => if q = 0 then a else b))) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := h) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              x)) <=
      (3 / 2 : Real) *
        (Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 h gRef x) := by
  let A0 :=
    metricCovDeriv (I := I) h gRef 1 x
  have hbasis :=
    diff_le_covOne_basis (I := I) h gRef basis hinv hcombo
  have hnorm :
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 3 A0) <=
        Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 h gRef x := by
    simpa [Bounds.metricCovDerivNorm, A0] using
      sqrt_normSq0S_three_le_of_metricUniformEquivalentOn
        (I := I) (K := K) (g := gRef) (h := h) (C := C)
        hEq hxK A0
  exact le_trans hbasis
    (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : Real) <= 3 / 2))

omit [SigmaCompactSpace M] in
theorem diff_le_covOne_basis_ref_lc
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {K : Set M}
    (h gRef : SmoothRiemannianMetric I M) {x : M} (hxK : x ∈ K)
    (C : Real)
    (hEq : Bounds.MetricUniformEquivalentOn (I := I) K gRef h C)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis
        (I := I) h x basis (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := h) (x := x) 1 2
          (Connection.TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) h)
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) gRef)
              x)) <=
      (3 / 2 : Real) *
        (Real.sqrt (C ^ 3) *
          Bounds.metricCovDerivNorm (I := I) 1 h gRef x) := by
  exact diff_le_covOne_basis_ref (I := I) h gRef hxK C hEq basis hinv
    (fun a b e => connectionDifferenceCompEq (I := I) h gRef basis hinv a b e)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricInvBasisId
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}
    (h : SmoothRiemannianMetric I M)
    (gInv : DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    {x : M} (hx : x ∈ u)
    (hinv :
      DifferentialGeometry.Geometry.Curvature.InverseMetricComponentsInFrame
        (I := I) h gInv frame)
    (hinv_id : ∀ e l : Idx, gInv x e l = if e = l then 1 else 0) :
    TensorInner.Cotangent.MetricInverseInBasis
      (I := I) h x (hframe.toBasisAt hx)
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor
  · simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric,
      IsLocalFrameOn.toBasisAt_coe, hinv_id] using (hinv x i j).1
  · simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric,
      IsLocalFrameOn.toBasisAt_coe, hinv_id] using (hinv x i j).2

omit [SigmaCompactSpace M] in
private theorem tensor02CovDeriv_eq_covDerivOfField_local
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (gRef : SmoothRiemannianMetric I M) :
    ∀ a : ℕ,
      Bounds.tensor02CovDeriv (I := I) A gRef a =
        Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A a := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
      change metricCovDerivStep (I := I) gRef a
          (Bounds.tensor02CovDeriv (I := I) A gRef a) =
        Convergence.CovariantDerivative.covDerivOfField (I := I) gRef A (a + 1)
      rw [ih, Convergence.CovariantDerivative.covDerivOfField_succ]

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Topology.Manifold

theorem tensor02CovDerivNormWith_nonneg {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    {eps : ℝ} (heps : 0 ≤ eps)
    (g : SmoothRiemannianMetric ThreeModel M) (a : ℕ) (x : M) :
    Bounds.tensor02CovDerivNormWith (I := ThreeModel) a
      (0 : TensorField.Coordinates.Field.Tensor0SField (I := ThreeModel) (M := M) (n := ∞) 2) g g x ≤ eps := by
  have hnz : ∀ (s : ℕ) (y : M),
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := ThreeModel) g y s
        (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
          (I := ThreeModel) (M := M) s y)) = 0 := by
    intro s y
    have hz : TensorInner.FiberMetric.inner0S (I := ThreeModel) g y s
        (0 : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
          (I := ThreeModel) (M := M) s y) 0 = 0 := by
      change (TensorInner.FiberMetric.tensor0SMetricData (I := ThreeModel) g y s).flat 0 0 = 0
      rw [(TensorInner.FiberMetric.tensor0SMetricData (I := ThreeModel) g y s).flat.map_zero]
      exact LinearMap.zero_apply _
    rw [TensorInner.FiberMetric.normSq0S_eq_inner, hz, Real.sqrt_zero]
  have hfield : Bounds.tensor02CovDeriv (I := ThreeModel)
      (0 : TensorField.Coordinates.Field.Tensor0SField (I := ThreeModel) (M := M) (n := ∞) 2) g a = 0 := by
    rw [tensor02CovDeriv_eq_covDerivOfField_local, Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
  have hzd : Bounds.tensor02CovDeriv (I := ThreeModel)
      (0 : TensorField.Coordinates.Field.Tensor0SField (I := ThreeModel) (M := M) (n := ∞) 2) g a x = 0 := by
    rw [hfield]
    simp
  change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := ThreeModel) g x (a + 2)
    (Bounds.tensor02CovDeriv (I := ThreeModel)
      (0 : TensorField.Coordinates.Field.Tensor0SField (I := ThreeModel) (M := M) (n := ∞) 2) g a x)) ≤ eps
  rw [hzd, hnz]
  exact heps

theorem metricDerivNorm_le_covNorm_add {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (q : ℕ) (A B h : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) q A B h x ≤
      Bounds.metricCovDerivNorm (I := I) q A h x + Bounds.metricCovDerivNorm (I := I) q B h x := by
  simp only [Bounds.metricCovDerivNorm, metricDerivNorm, metricDiffCovDerivAt]
  have htri := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le (I := I) h x (q + 2)
    (metricCovDeriv (I := I) A h q x) ((-1 : ℝ) • metricCovDeriv (I := I) B h q x)
  have hneg := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul (I := I) h x (q + 2)
    (-1 : ℝ) (metricCovDeriv (I := I) B h q x)
  rw [hneg, abs_neg, abs_one, one_mul] at htri
  have heq : metricCovDeriv (I := I) A h q x + (-1 : ℝ) • metricCovDeriv (I := I) B h q x =
      metricCovDeriv (I := I) A h q x - metricCovDeriv (I := I) B h q x := by
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [heq] at htri
  exact htri

end FixedDomain


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
