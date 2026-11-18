module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Naturality

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
noncomputable def algebraicCurvatureTensorProjection
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor04At (I := I) (M := M) x →ₗ[Real]
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
  MetricFiberData.submoduleProjection
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureTensorProjection_inner
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor04At (I := I) (M := M) x)
    (B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4
        (algebraicCurvatureTensorProjection (I := I) g x A :
          Tensor04At (I := I) (M := M) x) B =
      inner0S (I := I) g x 4 A B :=
  MetricFiberData.submoduleProjection_inner
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A B

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem algebraicCurvatureTensorProjection_coe
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    algebraicCurvatureTensorProjection (I := I) g x
        (A : Tensor04At (I := I) (M := M) x) = A :=
  MetricFiberData.submoduleProjection_eq_self
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A A.2

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureTensorProjection_eq_self
    (g : SmoothRiemannianMetric I M) (x : M)
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (algebraicCurvatureTensorProjection (I := I) g x A :
      Tensor04At (I := I) (M := M) x) = A :=
  congrArg Subtype.val
    (MetricFiberData.submoduleProjection_eq_self
      (tensor0SMetricData (I := I) g x 4)
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A hA)

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureTensorProjection_norm_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor04At (I := I) (M := M) x) :
    tensor04FiberNorm (I := I) g x
        (algebraicCurvatureTensorProjection (I := I) g x A :
          Tensor04At (I := I) (M := M) x) ≤
      tensor04FiberNorm (I := I) g x A := by
  unfold tensor04FiberNorm tensor0SFiberNorm normSq0S
  exact Real.sqrt_le_sqrt
    (MetricFiberData.submoduleProjection_inner_self_le
      (tensor0SMetricData (I := I) g x 4)
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A)

omit [SigmaCompactSpace M] in
theorem metricRm04At_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04At (I := I) (M := M) g x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  let K := metricCurvatureSections (I := I) (M := M) g
  apply mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z W
    simpa [metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04InputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes Y X Z W)
  · intro X Y Z W
    simpa [metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes X Y Z W)
  · intro X Y Z W
    simpa [metricRm04StandardAt_apply, metricRm04_apply] using
      (firstBianchiAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes X Y Z W)

omit [SigmaCompactSpace M] in
noncomputable def metricAlgebraicCurvatureTensorAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
  ⟨metricRm04At (I := I) (M := M) g x,
    metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (M := M) g x⟩

omit [SigmaCompactSpace M] in
@[simp]
theorem metricAlgebraicCurvatureTensorAt_coe
    (g : SmoothRiemannianMetric I M) (x : M) :
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x :
      Tensor04At (I := I) (M := M) x) =
        metricRm04At (I := I) (M := M) g x :=
  rfl


private lemma sum_pair_eq_two_mul_sum_lt
    {Idx : Type*} [Fintype Idx] [LinearOrder Idx]
    (F : Idx → Idx → ℝ) (hsym : ∀ i j, F i j = F j i)
    (hdiag : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Idx × Idx => p.1 < p.2), F p.1 p.2 := by
  classical
  let P : Finset (Idx × Idx) := Finset.univ.filter (fun p : Idx × Idx => p.1 < p.2)
  let R : Finset (Idx × Idx) := Finset.univ.filter (fun p : Idx × Idx => p.2 < p.1)
  let D : Finset (Idx × Idx) := Finset.univ.filter (fun p : Idx × Idx => p.1 = p.2)
  have hRD : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro p hpR hpD
    have hpR' : p.2 < p.1 := by
      simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using hpR
    have hpD' : p.1 = p.2 := by
      simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and] using hpD
    rw [hpD'] at hpR'
    exact lt_irrefl p.2 hpR' 
  have hDR : Disjoint D R := hRD.symm
  have hcomp : Finset.univ.filter (fun p : Idx × Idx => ¬ p.1 < p.2) = D ∪ R := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, D, R]
    constructor
    · intro h
      have hle : p.2 ≤ p.1 := le_of_not_gt h
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl heq.symm
    · intro h
      rcases h with heq | hlt
      · simp [heq]
      · exact not_lt_of_gt hlt
  have hDsum : (∑ p ∈ D, F p.1 p.2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa [hp] using hdiag p.1
  have hRsum : (∑ p ∈ R, F p.1 p.2) = ∑ p ∈ P, F p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 hp1 p2 hp2 h
      cases p1
      cases p2
      simp_all
    · intro q hq
      refine ⟨(q.2, q.1), ?_, ?_⟩
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact hq
      · simp
    · intro p hp
      exact hsym p.1 p.2
  calc
    (∑ i, ∑ j, F i j) = ∑ p : Idx × Idx, F p.1 p.2 := by
      rw [Fintype.sum_prod_type]
    _ = (∑ p ∈ P, F p.1 p.2) +
          (∑ p ∈ Finset.univ.filter (fun p : Idx × Idx => ¬ p.1 < p.2), F p.1 p.2) := by
      rw [Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Idx × Idx)))
        (p := fun p : Idx × Idx => p.1 < p.2) (f := fun p => F p.1 p.2)]
    _ = (∑ p ∈ P, F p.1 p.2) + (0 + ∑ p ∈ P, F p.1 p.2) := by
      rw [hcomp, Finset.sum_union hDR, hDsum, hRsum]
    _ = 2 * ∑ p ∈ P, F p.1 p.2 := by ring

private lemma sum_four_by_pairs
    {Idx : Type*} [Fintype Idx] [LinearOrder Idx]
    (X : Idx → Idx → Idx → Idx → ℝ)
    (hij : ∀ i j k l, X i j k l = X j i k l)
    (hkl : ∀ i j k l, X i j k l = X i j l k)
    (hdi : ∀ i k l, X i i k l = 0)
    (hdj : ∀ i j k, X i j k k = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, X i j k l) =
      4 * ∑ p ∈ Finset.univ.filter (fun p : Idx × Idx => p.1 < p.2),
        ∑ q ∈ Finset.univ.filter (fun q : Idx × Idx => q.1 < q.2),
          X p.1 p.2 q.2 q.1 := by
  classical
  let P : Finset (Idx × Idx) := Finset.univ.filter (fun p : Idx × Idx => p.1 < p.2)
  have hinner : ∀ i j,
      (∑ k, ∑ l, X i j k l) = 2 * ∑ q ∈ P, X i j q.1 q.2 := by
    intro i j
    exact sum_pair_eq_two_mul_sum_lt (fun k l => X i j k l)
      (fun k l => hkl i j k l) (fun k => hdj i j k)
  have hinnerP : ∀ i j,
      (∑ q ∈ P, X i j q.1 q.2) = ∑ q ∈ P, X i j q.2 q.1 := by
    intro i j
    refine Finset.sum_congr rfl ?_
    intro q hq
    exact hkl i j q.1 q.2
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, X i j k l)
        = ∑ i, ∑ j, 2 * ∑ q ∈ P, X i j q.1 q.2 := by
          simp_rw [hinner]
    _ = 2 * ∑ i, ∑ j, ∑ q ∈ P, X i j q.1 q.2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
    _ = 2 * (2 * ∑ p ∈ P, ∑ q ∈ P, X p.1 p.2 q.1 q.2) := by
          congr 1
          exact sum_pair_eq_two_mul_sum_lt
            (fun i j => ∑ q ∈ P, X i j q.1 q.2)
            (by
              intro i j
              apply Finset.sum_congr rfl
              intro q hq
              exact hij i j q.1 q.2)
            (by
              intro i
              refine Finset.sum_eq_zero ?_
              intro q hq
              exact hdi i q.1 q.2)
    _ = 4 * ∑ p ∈ P, ∑ q ∈ P, X p.1 p.2 q.2 q.1 := by
          rw [show (∑ p ∈ P, ∑ q ∈ P, X p.1 p.2 q.1 q.2) =
              ∑ p ∈ P, ∑ q ∈ P, X p.1 p.2 q.2 q.1 by
            refine Finset.sum_congr rfl ?_
            intro p hp
            exact hinnerP p.1 p.2]
          ring

private def slots4Biv {Idx : Type*} (i j k l : Idx) : Fin 4 → Idx :=
  fun q => if q = 0 then i else if q = 1 then j else if q = 2 then k else l

private def slots4EquivBiv (Idx : Type*) :
    (Fin 4 → Idx) ≃ ((((Idx × Idx) × Idx) × Idx)) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4Biv p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4Biv]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4Biv]

private lemma sum_tuple_eq_sum_slotsBiv
    {Idx : Type*} [Fintype Idx] {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Idx) → α) :
    (∑ I0 : Fin 4 → Idx, F I0) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        F (slots4Biv i j k l) := by
  classical
  rw [Fintype.sum_equiv (slots4EquivBiv Idx) F
    (fun p : ((((Idx × Idx) × Idx) × Idx)) =>
      F (slots4Biv p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    have hslot :
        slots4Biv (slots4EquivBiv Idx I0).1.1.1 (slots4EquivBiv Idx I0).1.1.2
            (slots4EquivBiv Idx I0).1.2 (slots4EquivBiv Idx I0).2 = I0 := by
      change (slots4EquivBiv Idx).symm (slots4EquivBiv Idx I0) = I0
      exact (slots4EquivBiv Idx).left_inv I0
    rw [hslot]


omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureTensorProjection_comp_of_isometry
    (g0 g1 : SmoothRiemannianMetric I M) {p y : M}
    (e : TangentSpace I p ≃L[Real] TangentSpace I y)
    (he : ∀ v w : TangentSpace I p,
      g1.inner y (e v) (e w) = g0.inner p v w)
    (A : Tensor04At (I := I) (M := M) y) :
    (algebraicCurvatureTensorProjection (I := I) g0 p
        (A.compContinuousLinearMap (fun _ : Fin 4 => e.toContinuousLinearMap)) :
      Tensor04At (I := I) (M := M) p) =
      ((algebraicCurvatureTensorProjection (I := I) g1 y A :
        Tensor04At (I := I) (M := M) y)).compContinuousLinearMap
        (fun _ : Fin 4 => e.toContinuousLinearMap) := by
  classical
  let A0 : Tensor04At (I := I) (M := M) p :=
    A.compContinuousLinearMap (fun _ : Fin 4 => e.toContinuousLinearMap)
  let P0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    algebraicCurvatureTensorProjection (I := I) g0 p A0
  let P1 : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    algebraicCurvatureTensorProjection (I := I) g1 y A
  let Q : algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    ⟨(P1 : Tensor04At (I := I) (M := M) y).compContinuousLinearMap
        (fun _ : Fin 4 => e.toContinuousLinearMap),
      compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
        (I := I) e.toContinuousLinearMap P1⟩
  have hchar : ∀ B : algebraicCurvatureTensorSubmodule (I := I) (M := M) p,
      inner0S (I := I) g0 p 4 (P0 : Tensor04At (I := I) (M := M) p) B =
        inner0S (I := I) g0 p 4 (Q : Tensor04At (I := I) (M := M) p) B := by
    intro B
    let B1 : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
      ⟨(B : Tensor04At (I := I) (M := M) p).compContinuousLinearMap
          (fun _ : Fin 4 => e.symm.toContinuousLinearMap),
        compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
          (I := I) e.symm.toContinuousLinearMap B⟩
    have hcompB : (B1 : Tensor04At (I := I) (M := M) y).compContinuousLinearMap
        (fun _ : Fin 4 => e.toContinuousLinearMap) =
        (B : Tensor04At (I := I) (M := M) p) := by
      ext v
      change (B : Tensor04At (I := I) (M := M) p)
          (fun i : Fin 4 => e.symm (e (v i))) =
        (B : Tensor04At (I := I) (M := M) p) v
      congr 1
      funext i
      simp
    calc
      inner0S (I := I) g0 p 4 (P0 : Tensor04At (I := I) (M := M) p) B
          = inner0S (I := I) g0 p 4 A0
              (B : Tensor04At (I := I) (M := M) p) :=
            algebraicCurvatureTensorProjection_inner (I := I) g0 p A0 B
      _ = inner0S (I := I) g1 y 4 A
            (B1 : Tensor04At (I := I) (M := M) y) := by
            have hnat := inner0S_comp_of_isometry (I := I) (M := M)
              (g0 := g0) (g1 := g1) (p := p) (y := y) e he 4 A
              (B1 : Tensor04At (I := I) (M := M) y)
            simpa [A0, hcompB] using hnat
      _ = inner0S (I := I) g1 y 4
            (P1 : Tensor04At (I := I) (M := M) y)
            (B1 : Tensor04At (I := I) (M := M) y) := by
            rw [algebraicCurvatureTensorProjection_inner]
      _ = inner0S (I := I) g0 p 4
            (Q : Tensor04At (I := I) (M := M) p) B := by
            have hnat := inner0S_comp_of_isometry (I := I) (M := M)
              (g0 := g0) (g1 := g1) (p := p) (y := y) e he 4
              (P1 : Tensor04At (I := I) (M := M) y)
              (B1 : Tensor04At (I := I) (M := M) y)
            simpa [Q, hcompB] using hnat.symm
  have hdiff : ∀ B : algebraicCurvatureTensorSubmodule (I := I) (M := M) p,
      inner0S (I := I) g0 p 4
        (((P0 - Q : algebraicCurvatureTensorSubmodule (I := I) (M := M) p) :
          Tensor04At (I := I) (M := M) p)) B = 0 := by
    intro B
    rw [show (((P0 - Q : algebraicCurvatureTensorSubmodule (I := I) (M := M) p) :
          Tensor04At (I := I) (M := M) p)) =
        (P0 : Tensor04At (I := I) (M := M) p) -
          (Q : Tensor04At (I := I) (M := M) p) by rfl]
    rw [inner0S_sub_left]
    exact sub_eq_zero.mpr (hchar B)
  have hself := hdiff (P0 - Q)
  have hzero : (((P0 - Q : algebraicCurvatureTensorSubmodule (I := I) (M := M) p)) :
      Tensor04At (I := I) (M := M) p) = 0 :=
    ((tensor0SMetricData (I := I) g0 p 4).inner_self_eq_zero_iff _).mp hself
  have hPQ : P0 = Q := Subtype.ext (sub_eq_zero.mp hzero)
  exact congrArg Subtype.val hPQ


omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem inner0S_algebraic_eq_four_mul_bivectorInner
    {n : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4
        (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
            (basis p.1) (basis p.2) (basis q.2) (basis q.1) *
          tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
            (basis p.1) (basis p.2) (basis q.2) (basis q.1) := by
  classical
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin n)) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric,
      show g.inner x (basis i) (basis j) = if i = j then 1 else 0 by
        simpa using horth i j]
  have hcoord := inner0S_eq_coord (I := I) g x 4 basis
    (identityInvMetric (Idx := Fin n)) hinv
    (A : Tensor04At (I := I) (M := M) x)
    (B : Tensor04At (I := I) (M := M) x)
  rw [hcoord]
  change (∑ I0 : Fin 4 → Fin n, ∑ J0 : Fin 4 → Fin n,
      (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
        tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) I0 *
        tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) J0) =
    4 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis p.1) (basis p.2) (basis q.2) (basis q.1) *
        tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
          (basis p.1) (basis p.2) (basis q.2) (basis q.1)
  have hcollapse : (∑ I0 : Fin 4 → Fin n, ∑ J0 : Fin 4 → Fin n,
      (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
        tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) I0 *
        tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) J0) =
      ∑ I0 : Fin 4 → Fin n,
        tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
            (fun i : Fin n => basis i) I0 *
          tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
            (fun i : Fin n => basis i) I0 := by
    refine Finset.sum_congr rfl ?_
    intro I0 hI0
    have hJ : (∑ J0 : Fin 4 → Fin n,
        (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
          tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
            (fun i : Fin n => basis i) J0) =
        tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) I0 := by
      have hprod : ∀ J0 : Fin 4 → Fin n,
          (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) =
            if J0 = I0 then (1 : ℝ) else 0 := by
        intro J0
        by_cases h : J0 = I0
        · subst J0
          simp
        · have hne : ∃ a : Fin 4, J0 a ≠ I0 a := by
            by_contra hne
            exact h (by
              funext a
              by_contra ha
              exact hne ⟨a, ha⟩)
          rcases hne with ⟨a, ha⟩
          have hzero : (∏ b : Fin 4,
              identityInvMetric (Idx := Fin n) (I0 b) (J0 b)) = 0 := by
            exact Finset.prod_eq_zero (Finset.mem_univ a) (by
              rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (Ne.symm ha)])
          simp [h, hzero]
      calc
        (∑ J0 : Fin 4 → Fin n,
            (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
              tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
                (fun i : Fin n => basis i) J0)
            = (∑ J0 : Fin 4 → Fin n,
                (if J0 = I0 then (1 : ℝ) else 0) *
                  tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
                    (fun i : Fin n => basis i) J0) := by
              refine Finset.sum_congr rfl ?_
              intro J0 hJ0
              rw [hprod J0]
        _ = tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
              (fun i : Fin n => basis i) I0 := by
              simp
    calc
      (∑ J0 : Fin 4 → Fin n,
          (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
            tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
              (fun i : Fin n => basis i) I0 *
            tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
              (fun i : Fin n => basis i) J0)
          = tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
              (fun i : Fin n => basis i) I0 *
              (∑ J0 : Fin 4 → Fin n,
                (∏ a : Fin 4, identityInvMetric (Idx := Fin n) (I0 a) (J0 a)) *
                  tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
                    (fun i : Fin n => basis i) J0) := by
            simp [Finset.mul_sum, mul_left_comm, mul_comm]
      _ = tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
            (fun i : Fin n => basis i) I0 *
          tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
            (fun i : Fin n => basis i) I0 := by
            rw [hJ]
  rw [hcollapse]
  have htuple := sum_tuple_eq_sum_slotsBiv (Idx := Fin n)
    (fun I0 : Fin 4 → Fin n =>
      tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) I0 *
        tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun i : Fin n => basis i) I0)
  rw [htuple]
  have hA1 := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.2
  have hB1 := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp B.2
  let X : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i j k l =>
      tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis l) *
        tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis l)
  have hX : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
          (fun m : Fin n => basis m) (slots4Biv i j k l) *
        tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun m : Fin n => basis m) (slots4Biv i j k l)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, X i j k l := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    refine Finset.sum_congr rfl ?_
    intro k hk
    refine Finset.sum_congr rfl ?_
    intro l hl
    unfold X
    rw [show tensor0SComponent (I := I) (A : Tensor04At (I := I) (M := M) x)
          (fun m : Fin n => basis m) (slots4Biv i j k l) =
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis l) from by
        simp only [tensor0SComponent_apply, tensor04StandardAt_apply]
        congr 1
        funext a
        fin_cases a <;> simp [slots4Biv, vec4]]
    rw [show tensor0SComponent (I := I) (B : Tensor04At (I := I) (M := M) x)
          (fun m : Fin n => basis m) (slots4Biv i j k l) =
        tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis l) from by
        simp only [tensor0SComponent_apply, tensor04StandardAt_apply]
        congr 1
        funext a
        fin_cases a <;> simp [slots4Biv, vec4]]
  rw [hX]
  have hmain := sum_four_by_pairs X
    (by
      intro i j k l
      have h1 := hA1.1 (basis i) (basis j) (basis k) (basis l)
      have h2 := hB1.1 (basis i) (basis j) (basis k) (basis l)
      unfold X
      rw [h1, h2]
      ring)
    (by
      intro i j k l
      have h1 := hA1.2.1 (basis i) (basis j) (basis k) (basis l)
      have h2 := hB1.2.1 (basis i) (basis j) (basis k) (basis l)
      unfold X
      rw [h1, h2]
      ring)
    (by
      intro i k l
      have h1 := hA1.1 (basis i) (basis i) (basis k) (basis l)
      have h2 := hB1.1 (basis i) (basis i) (basis k) (basis l)
      have hA0 : tensor04StandardAt (I := I) (M := M)
          (A : Tensor04At (I := I) (M := M) x)
          (basis i) (basis i) (basis k) (basis l) = 0 := by linarith
      have hB0 : tensor04StandardAt (I := I) (M := M)
          (B : Tensor04At (I := I) (M := M) x)
          (basis i) (basis i) (basis k) (basis l) = 0 := by linarith
      unfold X
      rw [hA0, hB0]
      ring)
    (by
      intro i j k
      have h1 := hA1.2.1 (basis i) (basis j) (basis k) (basis k)
      have h2 := hB1.2.1 (basis i) (basis j) (basis k) (basis k)
      have hA0 : tensor04StandardAt (I := I) (M := M)
          (A : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis k) = 0 := by linarith
      have hB0 : tensor04StandardAt (I := I) (M := M)
          (B : Tensor04At (I := I) (M := M) x)
          (basis i) (basis j) (basis k) (basis k) = 0 := by linarith
      unfold X
      rw [hA0, hB0]
      ring)
  rw [hmain]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

open Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metricRm04StandardAt_eq_zero_of_not_linearIndependent
    (g : SmoothRiemannianMetric I M) (x : M)
    (W T : TangentSpace I x) (hdep : ¬ LinearIndependent ℝ ![W, T]) :
    metricRm04StandardAt (I := I) (M := M) g x W T T W = 0 := by
  let B : TangentSpace I x → TangentSpace I x → TangentSpace I x →
      TangentSpace I x → ℝ :=
    fun X Y Z U ↦ metricRm04StandardAt (I := I) (M := M) g x X Y Z U
  have hB : IsAlgCurvForm B := by
    change IsAlgCurvForm
      (tensor04StandardAt (I := I) (M := M)
        (metricRm04At (I := I) (M := M) g x))
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (M := M) g x)
  simpa [B] using IsAlgCurvForm.apply_eq_zero_of_linearDependent hB hdep

end DifferentialGeometry.Geometry
