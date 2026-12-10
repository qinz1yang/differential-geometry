module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

public section


set_option autoImplicit false

noncomputable section

open Set Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem metricCovDerivNorm_cont (a : Nat) (h gRef : SmoothRiemannianMetric I M) :
    Continuous (fun z : M => Bounds.metricCovDerivNorm (I := I) a h gRef z) := by
  have hc := TensorInner.FiberMetric.normSq0S_cont (I := I) (M := M) gRef
    (metricCovDeriv (I := I) h gRef a)
  change Continuous fun z : M =>
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z (a + 2)
      (metricCovDeriv (I := I) h gRef a z))
  exact Real.continuous_sqrt.comp hc

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_cont (a : Nat) (gk gInf gRef : SmoothRiemannianMetric I M) :
    Continuous (fun z : M => metricDerivNorm (I := I) a gk gInf gRef z) := by
  have hc := TensorInner.FiberMetric.normSq0S_cont (I := I) (M := M) gRef
    (metricCovDeriv (I := I) gk gRef a - metricCovDeriv (I := I) gInf gRef a)
  have heq : (fun z : M => TensorInner.FiberMetric.normSq0S (I := I) gRef z (a + 2)
      ((metricCovDeriv (I := I) gk gRef a - metricCovDeriv (I := I) gInf gRef a) z)) =
      fun z : M => TensorInner.FiberMetric.normSq0S (I := I) gRef z (a + 2)
        (metricDiffCovDerivAt (I := I) a gk gInf gRef z) := by
    funext z
    congr 1
  rw [heq] at hc
  change Continuous fun z : M =>
    Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z (a + 2)
      (metricDiffCovDerivAt (I := I) a gk gInf gRef z))
  exact Real.continuous_sqrt.comp hc

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem sqrtNormSq0S_bddOn {K : Set M} (hK : IsCompact K) (s : Nat)
    (gRef : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    exists C : Real, 0 <= C /\ forall z, z ∈ K ->
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z s (A z)) <= C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_refl 0, fun z hz => absurd hz (Set.notMem_empty z)⟩
  have hc : Continuous (fun z : M =>
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z s (A z))) :=
    Real.continuous_sqrt.comp (TensorInner.FiberMetric.normSq0S_cont (I := I) gRef A)
  obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  refine ⟨max 0 (Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gRef z₀ s (A z₀))),
    le_max_left _ _, fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩

omit [SigmaCompactSpace M] in
theorem metricCovDerivNorm_bddOn {K : Set M} (hK : IsCompact K)
    (a : Nat) (h gRef : SmoothRiemannianMetric I M) :
    exists C : Real, forall z, z ∈ K ->
      Bounds.metricCovDerivNorm (I := I) a h gRef z <= C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz => absurd hz (Set.notMem_empty z)⟩
  obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne
    ((metricCovDerivNorm_cont (I := I) a h gRef).continuousOn)
  exact ⟨Bounds.metricCovDerivNorm (I := I) a h gRef z₀, fun z hz => hmax hz⟩

section InitialBound

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
theorem exists_metricCovDerivNorm_bound
    [Module.Finite ℝ E] [CompactSpace M]
    (g gRef : SmoothRiemannianMetric I M) :
    ∃ initialC : Nat → Real, (∀ r : Nat, 0 ≤ initialC r) ∧
      ∀ r : Nat, ∀ x : M,
        Bounds.metricCovDerivNorm (I := I) r g gRef x ≤ initialC r := by
  have hb : ∀ r : Nat, ∃ C : Real, ∀ x : M,
      Bounds.metricCovDerivNorm (I := I) r g gRef x ≤ C := by
    intro r
    obtain ⟨C, hC⟩ := metricCovDerivNorm_bddOn (I := I) isCompact_univ r g gRef
    exact ⟨C, fun x => hC x (Set.mem_univ x)⟩
  choose C hC using hb
  refine ⟨fun r => max (C r) 0, fun r => le_max_right _ _, ?_⟩
  intro r x
  exact le_trans (hC r x) (le_max_left _ _)

end InitialBound

omit [SigmaCompactSpace M] in
theorem cov_bdd_of_eventual {K : Set M} (hK : IsCompact K)
    (a : ℕ) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (hevent : ∃ k₀ : ℕ, ∃ C : Real, ∀ k : ℕ, k₀ ≤ k → ∀ z ∈ K,
      Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef z ≤ C) :
    ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef z ≤ C := by
  obtain ⟨k₀, Ctail, htail⟩ := hevent
  have hinit : ∀ n : ℕ, ∃ C : Real, ∀ k : ℕ, k < n → ∀ z ∈ K,
      Bounds.metricCovDerivNorm (I := I) a (gSeq k) gRef z ≤ C := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k hk => by omega⟩
    | succ n ih =>
      obtain ⟨Cn, hCn⟩ := ih
      obtain ⟨Ck, hCk⟩ := metricCovDerivNorm_bddOn (I := I) hK a (gSeq n) gRef
      refine ⟨max Cn Ck, fun k hk z hz => ?_⟩
      by_cases hkn : k < n
      · exact (hCn k hkn z hz).trans (le_max_left _ _)
      · have hkeq : k = n := by omega
        subst k
        exact (hCk z hz).trans (le_max_right _ _)
  obtain ⟨Cinit, hCinit⟩ := hinit k₀
  refine ⟨max Cinit Ctail, fun k z hz => ?_⟩
  by_cases hk : k < k₀
  · exact (hCinit k hk z hz).trans (le_max_left _ _)
  · exact (htail k (by omega) z hz).trans (le_max_right _ _)

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_bddOn {K : Set M} (hK : IsCompact K)
    (p : Nat) (gk gInf gRef : SmoothRiemannianMetric I M) :
    exists C : Real, 0 <= C /\ forall a : Nat, a <= p -> forall z, z ∈ K ->
      metricDerivNorm (I := I) a gk gInf gRef z <= C := by
  have h1 : forall a : Nat, exists C : Real, forall z, z ∈ K ->
      metricDerivNorm (I := I) a gk gInf gRef z <= C := by
    intro a
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun z hz => absurd hz (Set.notMem_empty z)⟩
    obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne
      ((metricDerivNorm_cont (I := I) a gk gInf gRef).continuousOn)
    exact ⟨metricDerivNorm (I := I) a gk gInf gRef z₀, fun z hz => hmax hz⟩
  choose Cf hCf using h1
  have hne0 : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
  refine ⟨max 0 ((Finset.range (p + 1)).sup' hne0 Cf), le_max_left 0 _,
    fun a ha z hz => ?_⟩
  refine le_trans (hCf a z hz) (le_trans ?_ (le_max_right 0 _))
  exact Finset.le_sup' Cf (Finset.mem_range.2 (Nat.lt_succ_of_le ha))

omit [SigmaCompactSpace M] in
theorem derivNorm_le_sup {K : Set M} (hK : IsCompact K)
    {a p : ℕ} (hap : a ≤ p) (gk gInf gRef : SmoothRiemannianMetric I M)
    {x : M} (hx : x ∈ K) :
    metricDerivNorm (I := I) a gk gInf gRef x ≤
      metricDerivNormSupOn (I := I) K p gk gInf gRef := by
  obtain ⟨C, _, hC⟩ := metricDerivNorm_bddOn (I := I) hK p gk gInf gRef
  have hbdd : BddAbove {r : Real | ∃ q : ℕ, q ≤ p ∧ ∃ z : M, z ∈ K ∧
      metricDerivNorm (I := I) q gk gInf gRef z = r} := by
    refine ⟨C, ?_⟩
    rintro r ⟨q, hqp, z, hz, rfl⟩
    exact hC q hqp z hz
  exact le_csSup hbdd ⟨a, hap, x, hx, rfl⟩


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

end
