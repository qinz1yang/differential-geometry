module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

public section

set_option autoImplicit false
section

open Set Filter Bundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]

omit [CompleteSpace E] [T2Space M] in
theorem scalar_subsolution_affine_bound
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real -> (x : M) -> TangentSpace I x)
    (F : Real -> M -> Real) (a b : Real)
    (hw_cont : ContinuousOn
      (fun p : Real × M => (a + b * p.1) - F p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hF_time : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, DifferentiableWithinAt Real
        (fun s : Real => F s x) (Set.Icc 0 T) t)
    (hF_space : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall y : M, MDifferentiableAt I 𝓘(Real, Real) (F t) y)
    (hF_grad : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t) y) x)
    (hinit : forall x : M, F 0 x <= a)
    (hsub : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X F t x <=
        b) :
    forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, F t x <= a + b * t := by
  let w : Real -> M -> Real := fun t x => (a + b * t) - F t x
  have hw0 : forall x : M, 0 <= w 0 x := by
    intro x
    have : F 0 x <= a := hinit x
    simp only [w]
    nlinarith [this]
  have hw_time : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, DifferentiableWithinAt Real (fun s : Real => w s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    have hbarrier : DifferentiableWithinAt Real
        (fun s : Real => a + b * s) (Set.Icc 0 T) t := by
      have hlin : DifferentiableWithinAt Real (fun s : Real => b * s) (Set.Icc 0 T) t := by
        simpa using
          (differentiableWithinAt_fun_id (𝕜 := Real) (s := Set.Icc 0 T) (x := t)).const_mul b
      exact (differentiableWithinAt_const a).add hlin
    exact hbarrier.sub (hF_time t ht htpos x)
  have hw_mdiff : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, MDifferentiableAt I 𝓘(Real, Real) (w t) x := by
    intro t ht htpos x
    have : MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (a + b * t) - F t y) x :=
      mdifferentiableAt_const.sub (hF_space t ht htpos x)
    simpa [w] using this
  have hw_grad : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht htpos x
    have hplain :
        (fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w t) y) =
        (fun y : M =>
          - DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t)
            y) := by
      funext y
      have hwt : w t = (fun z : M => (a + b * t) - F t z) := rfl
      rw [hwt]
      calc
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t)
            (fun z : M => (a + b * t) - F t z) y =
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t)
              (fun _ : M => (a + b * t)) y -
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t) y := by
            exact DifferentialGeometry.Geometry.Operator.gradientFun_sub (I := I) (G.metric t)
              mdifferentiableAt_const (hF_space t ht htpos y)
        _ = - DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t)
          y := by
            rw [DifferentialGeometry.Geometry.Operator.gradientFun_const]
            simp
    have hsection :
        (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w t) y) =
        (T% fun y : M =>
          - DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t)
            y) := by
      funext y
      simpa using congrFun hplain y
    rw [hsection]
    have hneg :
        (T% fun y : M =>
          - DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t) y) =
        (T% ((-1 : Real) • fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (F t) y)) := by
      funext y
      simp
    rw [hneg]
    exact (hF_grad t ht htpos x).smul_const_section (a := (-1 : Real))
  have hnegative : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      forall x : M, w t x < 0 ->
        0 <= DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X w t
          x := by
    intro t ht htpos x _hwneg
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
      (uniqueDiffOn_Icc (lt_of_lt_of_le htpos ht.2)).uniqueDiffWithinAt ht
    have hident :
        DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X w t x =
          b - DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X F t
            x := by
      simpa [w] using
        parabolic_affine_sub_nhds (I := I) (G := G) T X F a b t x huniq
          (hF_time t ht htpos x)
          (Filter.Eventually.of_forall (hF_space t ht htpos)) (hF_grad t ht htpos x)
    rw [hident]
    have := hsub t ht htpos x
    linarith
  have hw_nonneg :
      forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= w t x :=
    DifferentialGeometry.Analysis.Parabolic.strict_barrier_nonnegative_of_positive_time (I := I) G T X w
      hw_cont hw0 hw_time hw_mdiff hw_grad hnegative
  intro t ht x
  have := hw_nonneg t ht x
  simp only [w] at this
  linarith

end

omit [CompleteSpace E] in
theorem scalar_lower_affine_barrier
    [I.Boundaryless] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (T K : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (v : ℝ → M → ℝ)
    (hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hv_time : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hv_mdiff : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) x)
    (hv_grad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (v t) y) x)
    (hv0 : ∀ x : M, 1 ≤ v 0 x)
    (hP : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      -K ≤ parabolicOperatorWithDrift (I := I) G T X v t x) :
    ∀ t ∈ Icc 0 T, ∀ x : M, 1 - K * t ≤ v t x := by
  let F : ℝ → M → ℝ := fun t x => 1 - v t x
  have hcont : ContinuousOn (fun p : ℝ × M => (0 + K * p.1) - F p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    have hlin : ContinuousOn (fun p : ℝ × M => K * p.1 - 1)
        (spacetimeSlab (M := M) T) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).continuousOn
    have h := hlin.add hv_cont
    convert h using 1
    ext p
    simp only [Pi.add_apply]
    dsimp only [F]
    ring
  have hF_time : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => F s x) (Icc 0 T) t := by
    intro t ht htpos x
    exact (differentiableWithinAt_const (1 : ℝ)).sub (hv_time t ht htpos x)
  have hF_space : ∀ t ∈ Icc 0 T, 0 < t → ∀ y : M,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y := by
    intro t ht htpos y
    exact mdifferentiableAt_const.sub (hv_mdiff t ht htpos y)
  have hF_grad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (F t) y) x := by
    intro t ht htpos x
    have hsection :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (F t) y) =
          (T% fun y : M => -gradientFun (I := I) (G.metric t) (v t) y) := by
      funext y
      apply congrArg (fun q => (⟨y, q⟩ : TotalSpace E (TangentSpace I)))
      dsimp only [F]
      rw [gradientFun_sub (I := I) (G.metric t) mdifferentiableAt_const
        (hv_mdiff t ht htpos y), gradientFun_const]
      simp
    rw [hsection]
    exact mdifferentiableAt_neg_section (hv_grad t ht htpos x)
  have hinit : ∀ x : M, F 0 x ≤ 0 := by
    intro x
    dsimp only [F]
    linarith [hv0 x]
  have hsub : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift (I := I) G T X F t x ≤ K := by
    intro t ht htpos x
    have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t :=
      (uniqueDiffOn_Icc (lt_of_lt_of_le htpos ht.2)).uniqueDiffWithinAt ht
    have hident := parabolic_const_sub (I := I) G T X v 1 t x huniq
      (hv_time t ht htpos x) (fun y => hv_mdiff t ht htpos y) (hv_grad t ht htpos x)
    dsimp only [F]
    rw [hident]
    linarith [hP t ht htpos x]
  have h := scalar_subsolution_affine_bound (I := I) (M := M) G T X F 0 K
    hcont hF_time hF_space hF_grad hinit hsub
  intro t ht x
  have := h t ht x
  dsimp only [F] at this
  linarith

omit [CompleteSpace E] in
theorem scalar_two_sided_affine_barrier
    [I.Boundaryless] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (T K : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (v : ℝ → M → ℝ)
    (hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hv_time : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hv_mdiff : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) x)
    (hv_grad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (v t) y) x)
    (hv0 : ∀ x : M, v 0 x = 1)
    (hP : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      |parabolicOperatorWithDrift (I := I) G T X v t x| ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x : M, 1 - K * t ≤ v t x ∧ v t x ≤ 1 + K * t := by
  have hlow : ∀ t ∈ Icc 0 T, ∀ x : M, 1 - K * t ≤ v t x := by
    apply scalar_lower_affine_barrier G T K X v hv_cont hv_time hv_mdiff hv_grad
      (fun x => le_of_eq (hv0 x).symm)
    intro t ht htpos x
    exact (abs_le.mp (hP t ht htpos x)).1
  have hcont : ContinuousOn (fun p : ℝ × M => (1 + K * p.1) - v p.1 p.2)
      (spacetimeSlab (M := M) T) :=
    ((continuous_const.add (continuous_const.mul continuous_fst)).continuousOn.sub hv_cont)
  have hinit : ∀ x : M, v 0 x ≤ 1 := by
    intro x
    rw [hv0 x]
  have hsub : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift (I := I) G T X v t x ≤ K := by
    intro t ht htpos x
    exact (abs_le.mp (hP t ht htpos x)).2
  have hupper := scalar_subsolution_affine_bound (I := I) (M := M) G T X v 1 K
    hcont hv_time hv_mdiff hv_grad hinit hsub
  intro t ht x
  exact ⟨hlow t ht x, hupper t ht x⟩

end DifferentialGeometry.Analysis.Parabolic
