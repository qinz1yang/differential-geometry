module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Curvature.Components.Lowering
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.CurvatureAction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

public section

open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section NormBound

variable {Idx : Type*} [Fintype Idx]

private theorem sq_le_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    (R a b c d) ^ 2 ≤ compNormSq4 R := by
  classical
  unfold compNormSq4
  have hd : (R a b c d) ^ 2 ≤ ∑ d' : Idx, (R a b c d') ^ 2 :=
    Finset.single_le_sum (f := fun d' : Idx => (R a b c d') ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ d)
  have hc : (∑ d' : Idx, (R a b c d') ^ 2) ≤
      ∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun c' : Idx => ∑ d' : Idx, (R a b c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have hb : (∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2) ≤
      ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun b' : Idx => ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have ha : (∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2) ≤
      ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun a' : Idx => ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact le_trans hd (le_trans hc (le_trans hb ha))

private theorem abs_le_sqrt_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |R a b c d| ≤ Real.sqrt (compNormSq4 R) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_compNormSq4 R a b c d)

end NormBound

section AbstractBound

variable {n : ℕ}

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
theorem riemannCurvature13_apply_eq_riemannCurvature04_raise
    (g : SmoothRiemannianMetric I M) {x : M}
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (β : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
    Rm13 β (vec3 (I := I) X Y Z) =
      Rm04 (vec4 (I := I) X Y Z (cotangentSharp (I := I) g x β)) := by
  have hL := hLower X Y Z (cotangentSharp (I := I) g x β)
  rw [hL]
  have hβ :
      dualToCotangent (I := I)
          ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (cotangentSharp (I := I) g x β)) = β := by
    refine cotangentToDualLinear_injective (I := I) (x := x) ?_
    rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply,
      cotangentToDual_dualToCotangent]
    ext X
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_apply, cotangentToDual_apply,
      cotangentSharp_inner_eval]
  rw [hβ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
private theorem tensor04_vec4_sum_last
    {x : M} (Rm04 : Tensor04At (I := I) (M := M) x)
    (A B C : TangentSpace I x)
    (coef : Fin n → Real) (vecs : Fin n → TangentSpace I x) :
    Rm04 (vec4 (I := I) A B C (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * Rm04 (vec4 (I := I) A B C (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec4 (I := I) A B C Z =
        Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 Z := by
    intro Z
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  rw [hupd]
  rw [show Rm04 (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) =
      Rm04.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [Rm04.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show Rm04.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef e • vecs e)) =
      Rm04 (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (coef e • vecs e)) from rfl]
  rw [Rm04.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
theorem cotangentSharp_orthoBasis_expand
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (β : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    cotangentSharp (I := I) g x β =
      ∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) • basis e := by
  classical
  set gInv : Fin n → Fin n → Real := fun i j => if i = j then 1 else 0 with hgInv
  have hdiag : ∀ i : Fin n, gInv i i = 1 := by intro i; simp [hgInv]
  have hoff : ∀ i k : Fin n, i ≠ k → gInv i k = 0 := by
    intro i k hk; simp [hgInv, hk]
  have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i]
      · rw [hdiag i, one_mul]; exact horth i j
      · intro k _ hk; rw [hoff i k (fun h => hk h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single j]
      · rw [hdiag j, mul_one]; exact horth i j
      · intro k _ hk; rw [hoff k j hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  rw [cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv β]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hdiag i, one_mul, cotangentToDual_apply]
  · intro j _ hj; rw [hoff i j (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
theorem curvatureAction0SAt_orthoBasis_eq_sum
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (alpha : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (a c : Fin n) (sidx : Fin s → Fin n) :
    curvatureAction0SAt (I := I) Rm13 alpha (basis a) (basis c)
        (fun p => basis (sidx p)) =
      -∑ q : Fin s, ∑ e : Fin n,
        alpha (fun p => basis (Function.update sidx q e p)) *
          Rm04 (vec4 (I := I) (basis a) (basis c) (basis (sidx q)) (basis e)) := by
  classical
  rw [curvatureAction0SAt]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [riemannCurvature13_apply_eq_riemannCurvature04_raise (I := I) g (Rm13 x) Rm04 hLower
    (oneFormAtSlot0S (I := I) alpha (fun p => basis (sidx p)) q) (basis a) (basis c)
    (basis (sidx q))]
  rw [cotangentSharp_orthoBasis_expand (I := I) g basis horth
    (oneFormAtSlot0S (I := I) alpha (fun p => basis (sidx p)) q)]
  rw [tensor04_vec4_sum_last (I := I) Rm04 (basis a) (basis c) (basis (sidx q))]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [oneFormAtSlot0S_apply]
  congr 1
  funext p
  by_cases hp : p = q
  · subst hp; simp [Function.update]
  · simp [Function.update, hp]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
theorem abs_curvatureAction0SAt_le
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (alpha : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (a c : Fin n) (sidx : Fin s → Fin n) :
    |curvatureAction0SAt (I := I) Rm13 alpha (basis a) (basis c)
        (fun p => basis (sidx p))| ≤
      (s : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            Rm04 (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (TensorField.Coordinates.compNormSqMulti (fun idx : Fin s → Fin n =>
            alpha (fun p => basis (idx p))))) := by
  classical
  set R : Fin n → Fin n → Fin n → Fin n → Real :=
    fun i j k l => Rm04 (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) with hR
  set A : (Fin s → Fin n) → Real :=
    fun idx => alpha (fun p => basis (idx p)) with hA
  set NR : Real := Real.sqrt (compNormSq4 R) with hNR
  set NA : Real := Real.sqrt (TensorField.Coordinates.compNormSqMulti A) with hNA
  have hNRnn : 0 ≤ NR := Real.sqrt_nonneg _
  have hNAnn : 0 ≤ NA := Real.sqrt_nonneg _
  rw [curvatureAction0SAt_orthoBasis_eq_sum (I := I) g Rm13 Rm04 hLower basis horth
    alpha a c sidx]
  rw [abs_neg]
  have hStep :
      |∑ q : Fin s, ∑ e : Fin n, A (Function.update sidx q e) * R a c (sidx q) e| ≤
        ∑ q : Fin s, ∑ e : Fin n, NR * NA := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun q _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    rw [abs_mul]
    have hAbnd : |A (Function.update sidx q e)| ≤ NA := by
      rw [hNA]; exact TensorField.Coordinates.abs_le_sqrt_compNormSqMulti A (Function.update sidx q e)
    have hRbnd : |R a c (sidx q) e| ≤ NR := by
      rw [hNR]; exact abs_le_sqrt_compNormSq4 R a c (sidx q) e
    calc
      |A (Function.update sidx q e)| * |R a c (sidx q) e|
          ≤ NA * NR := mul_le_mul hAbnd hRbnd (abs_nonneg _) hNAnn
      _ = NR * NA := by ring
  refine le_trans hStep ?_
  have hconst :
      (∑ q : Fin s, ∑ e : Fin n, NR * NA) =
        (s : Real) * (Fintype.card (Fin n) : Real) * (NR * NA) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    ring
  rw [hconst]


omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
theorem curvatureAction0SAt_eq_neg_sum_riemann04_raise
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (alpha : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    curvatureAction0SAt (I := I) Rm13 alpha X Y slots =
      -∑ q : Fin s,
        Rm04 (vec4 (I := I) X Y (slots q)
          (cotangentSharp (I := I) g x
            (oneFormAtSlot0S (I := I) alpha slots q))) := by
  change
    -∑ q : Fin s,
      Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
        (vec3 (I := I) X Y (slots q)) = _
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  exact riemannCurvature13_apply_eq_riemannCurvature04_raise (I := I) g (Rm13 x) Rm04 hLower
    (oneFormAtSlot0S (I := I) alpha slots q) X Y (slots q)

end AbstractBound

end DifferentialGeometry.Geometry.Curvature
