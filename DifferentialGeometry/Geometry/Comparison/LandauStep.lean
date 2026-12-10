module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
public import DifferentialGeometry.Analysis.Calculus.Interpolation.Interpolation

public section

section



open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Comparison


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_eval_parallel {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (γ : ℝ → M) (t : ℝ) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (V : Fin s → (r : ℝ) → TangentSpace I (γ r))
    (hV : ∀ a, DifferentiableAt ℝ (chartRepAt (I := I) γ (V a) t) t)
    (hpar : ∀ a, covDerivAlong (I := I) g γ (V a) t = 0) :
    HasDerivAt (fun r => A (γ r) (fun a => V a r))
      (totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (leviCivitaConnection (I := I) g) A
        (γ t) (Fin.cons ((mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ)) (fun a => V a t))) t := by
  have h := ParallelTransport.Derivative.tensor_eval_deriv (I := I) g A γ V t hγ hV
  have hz : ∀ a : Fin s, A (γ t) (Function.update (fun b => V b t) a
      (covDerivAlong (I := I) g γ (V a) t)) = 0 := by
    intro a
    rw [hpar a]
    exact (A (γ t)).map_update_zero _ a
  rw [Finset.sum_eq_zero (fun a _ => hz a), add_zero] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem landau_geodesic {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hB : ∀ x, B x = totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
      (leviCivitaConnection (I := I) g) A x)
    (γ : ℝ → M) {ℓ α β : ℝ} (hℓ : 0 < ℓ)
    (hγ : ∀ t ∈ Icc 0 ℓ, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : ∀ t ∈ Icc 0 ℓ, HasGeodesicEquationAt (I := I) g γ t)
    (V : Fin s → (r : ℝ) → TangentSpace I (γ r))
    (hV : ∀ a, ∀ t ∈ Icc 0 ℓ, DifferentiableAt ℝ (chartRepAt (I := I) γ (V a) t) t)
    (hpar : ∀ a, ∀ t ∈ Icc 0 ℓ, covDerivAlong (I := I) g γ (V a) t = 0)
    (h0 : ∀ t ∈ Icc 0 ℓ, |A (γ t) (fun a => V a t)| ≤ α)
    (h2 : ∀ t ∈ Icc 0 ℓ, |totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
      (leviCivitaConnection (I := I) g) B (γ t) (Fin.cons ((mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ))
        (Fin.cons ((mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ)) (fun a => V a t)))| ≤ β) :
    |totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (leviCivitaConnection (I := I) g) A
        (γ 0) (Fin.cons ((mfderiv 𝓘(ℝ, ℝ) I γ 0) (1 : ℝ)) (fun a => V a 0))| ≤
      4 * (√(α * β) + α / ℓ) := by
  classical
  let W : (r : ℝ) → TangentSpace I (γ r) := fun r => (mfderiv 𝓘(ℝ, ℝ) I γ r) (1 : ℝ)
  let X : Fin (s + 1) → (r : ℝ) → TangentSpace I (γ r) :=
    Fin.cons (α := fun _ => (r : ℝ) → TangentSpace I (γ r)) W V
  have hmd : ∀ t ∈ Icc 0 ℓ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ht =>
    ((hγ t ht).mdifferentiableAt (by norm_num))
  have hWpar : ∀ t ∈ Icc 0 ℓ, covDerivAlong (I := I) g γ W t = 0 := fun t ht =>
    ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t (hγ t ht) (hgeo t ht)
  have hX : ∀ a, ∀ t ∈ Icc 0 ℓ, DifferentiableAt ℝ (chartRepAt (I := I) γ (X a) t) t := by
    intro a t ht
    refine Fin.cases ?_ (fun b => ?_) a
    · exact ParallelTransport.Derivative.velocity_coord_diff (I := I) γ t (hγ t ht)
    · exact hV b t ht
  have hXpar : ∀ a, ∀ t ∈ Icc 0 ℓ, covDerivAlong (I := I) g γ (X a) t = 0 := by
    intro a t ht
    refine Fin.cases ?_ (fun b => ?_) a
    · exact hWpar t ht
    · exact hpar b t ht
  have hXt : ∀ t, (fun a => X a t) = Fin.cons (W t) (fun a => V a t) := by
    intro t
    funext a
    refine Fin.cases ?_ (fun b => ?_) a <;> simp [X]
  have hfeq : (fun r => totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
      (leviCivitaConnection (I := I) g) A (γ r) (Fin.cons (W r) (fun a => V a r))) =
      fun r => B (γ r) (fun a => X a r) := by
    funext r
    rw [hXt r, hB]
  have hf : ∀ t ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt (fun r => A (γ r) (fun a => V a r))
      (totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (leviCivitaConnection (I := I) g) A
        (γ t) (Fin.cons (W t) (fun a => V a t))) (Icc 0 ℓ) t := fun t ht =>
    (hasDerivAt_eval_parallel g A γ t (hmd t ht) V (fun a => hV a t ht)
      (fun a => hpar a t ht)).hasDerivWithinAt
  have hf' : ∀ t ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt
      (fun r => totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
        (leviCivitaConnection (I := I) g) A (γ r) (Fin.cons (W r) (fun a => V a r)))
      (totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
        (leviCivitaConnection (I := I) g) B (γ t) (Fin.cons (W t) (Fin.cons (W t) (fun a => V a t))))
      (Icc 0 ℓ) t := by
    intro t ht
    rw [hfeq]
    have h := ParallelTransport.Derivative.tensor_eval_deriv (I := I) g B γ X t (hmd t ht) (fun a => hX a t ht)
    have hz : ∀ a : Fin (s + 1), B (γ t) (Function.update (fun b => X b t) a
        (covDerivAlong (I := I) g γ (X a) t)) = 0 := by
      intro a
      rw [hXpar a t ht]
      exact (B (γ t)).map_update_zero _ a
    rw [Finset.sum_eq_zero (fun a _ => hz a), add_zero, hXt t] at h
    exact h.hasDerivWithinAt
  have key := landau_inequality (E := ℝ) hℓ hf hf' (M0 := α) (M2 := β)
    (fun t ht => by simpa [Real.norm_eq_abs] using h0 t ht)
    (fun t ht => by simpa [Real.norm_eq_abs] using h2 t ht) 0 ⟨le_rfl, hℓ.le⟩
  simpa [Real.norm_eq_abs] using key

end DifferentialGeometry.Geometry.Comparison
end
end


set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Comparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem linearIndependent_of_orthonormal (g : SmoothRiemannianMetric I M) (y : M)
    (P : Fin (Module.finrank ℝ E) → TangentSpace I y)
    (hP : ∀ i j, g.inner y (P i) (P j) = if i = j then 1 else 0) : LinearIndependent ℝ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun v => g.inner y v (P j)) hc
  simp [hP] at h
  simpa using h

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem abs_eval_orthonormal_le (g : SmoothRiemannianMetric I M) (y : M) {s : ℕ}
    (P : Fin (Module.finrank ℝ E) → TangentSpace I y)
    (hP : ∀ i j, g.inner y (P i) (P j) = if i = j then 1 else 0)
    (A : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s y)
    (slots : Fin s → Fin (Module.finrank ℝ E)) :
    |A (fun k => P (slots k))| ≤ Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s A) := by
  classical
  have hli := DifferentialGeometry.Geometry.Comparison.linearIndependent_of_orthonormal g y P hP
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin]; rfl)
  have hb : ∀ i, b i = P i := fun i => by simp [b]
  have hON : ∀ i j, g.inner y (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [hb, hb]; exact hP i j
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g b hON
  have := DifferentialGeometry.Geometry.Curvature.abs_component0S_le_sqrt_normSq0S (I := I) g b hinv A slots
  simpa [TensorField.Coordinates.component0S, hb] using this

omit [SigmaCompactSpace M] in
theorem norm_nabla_sq_le_of_norm_le_and_norm_nabla_sq_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (C : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hB : ∀ x, B x = totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
      (leviCivitaConnection (I := I) g) A x)
    (hC : ∀ x, C x = totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
      (leviCivitaConnection (I := I) g) B x)
    (K K' : Set M) {ℓ α β : ℝ} (hℓ : 0 < ℓ)
    (hgeo : ∀ x ∈ K, ∀ e : Fin (Module.finrank ℝ E) → TangentSpace I x,
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) →
      ∀ a : Fin (Module.finrank ℝ E), ∃ (γ : ℝ → M) (hγ0 : γ 0 = x)
        (P : Fin (Module.finrank ℝ E) → (r : ℝ) → TangentSpace I (γ r)),
        (∀ i, P i 0 = hγ0.symm ▸ e i) ∧
        (∀ t ∈ Icc 0 ℓ, γ t ∈ K' ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t ∧
          HasGeodesicEquationAt (I := I) g γ t ∧
          (∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (P i) t) t) ∧
          (∀ i, covDerivAlong (I := I) g γ (P i) t = 0) ∧
          (∀ i j, g.inner (γ t) (P i t) (P j t) = if i = j then 1 else 0) ∧
          (mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ) = P a t))
    (hα : ∀ y ∈ K', Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (A y)) ≤ α)
    (hβ : ∀ y ∈ K', Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y (s + 2) (C y)) ≤ β) :
    ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (B x) ≤
      (Module.finrank ℝ E : ℝ) ^ (s + 1) * (4 * (Real.sqrt (α * β) + α / ℓ)) ^ 2 := by
  classical
  intro x hx
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g b hb
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (s + 1) b hinv (B x)]
  have hentry : ∀ slots : Fin (s + 1) → Fin (Module.finrank ℝ E),
      (TensorField.Coordinates.component0S (I := I) b (B x) slots) ^ 2 ≤ (4 * (Real.sqrt (α * β) + α / ℓ)) ^ 2 := by
    intro slots
    have hM : |TensorField.Coordinates.component0S (I := I) b (B x) slots| ≤ 4 * (Real.sqrt (α * β) + α / ℓ) := by
      obtain ⟨γ, hγ0, P, hP0, hPd⟩ := hgeo x hx (fun i => b i) (fun i j => hb i j) (slots 0)
      subst hγ0
      have hmem : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
      set a : Fin (Module.finrank ℝ E) := slots 0 with ha
      let V : Fin s → (r : ℝ) → TangentSpace I (γ r) := fun k => P (slots k.succ)
      have hW : ∀ t ∈ Icc 0 ℓ, (mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ) = P a t := fun t ht =>
        (hPd t ht).2.2.2.2.2.2
      have hcomp : TensorField.Coordinates.component0S (I := I) b (B (γ 0)) slots =
          totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (leviCivitaConnection (I := I) g) A
            (γ 0) (Fin.cons ((mfderiv 𝓘(ℝ, ℝ) I γ 0) (1 : ℝ)) (fun k => V k 0)) := by
        rw [← hB]
        unfold TensorField.Coordinates.component0S
        congr 1
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [Fin.cons_zero]
          rw [hW 0 hmem, hP0 a]
        · simp only [Fin.cons_succ, V]
          rw [hP0 (slots j.succ)]
      rw [hcomp]
      refine landau_geodesic g A B hB γ hℓ (fun t ht => (hPd t ht).2.1)
        (fun t ht => (hPd t ht).2.2.1) V (fun i t ht => (hPd t ht).2.2.2.1 _)
        (fun i t ht => (hPd t ht).2.2.2.2.1 _) ?_ ?_
      · intro t ht
        exact (abs_eval_orthonormal_le g (γ t) (fun i => P i t) (hPd t ht).2.2.2.2.2.1
          (A (γ t)) (fun k => slots k.succ)).trans (hα (γ t) (hPd t ht).1)
      · intro t ht
        have hslots : (Fin.cons (P a t) (Fin.cons (P a t) (fun k => V k t)) :
            Fin (s + 2) → TangentSpace I (γ t)) =
            fun k => P ((Fin.cons a (Fin.cons a (fun k : Fin s => slots k.succ)) :
              Fin (s + 2) → Fin (Module.finrank ℝ E)) k) t := by
          funext k
          refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k <;> simp [V]
        rw [hW t ht, ← hC, hslots]
        exact (abs_eval_orthonormal_le g (γ t) (fun i => P i t) (hPd t ht).2.2.2.2.2.1
          (C (γ t)) _).trans (hβ (γ t) (hPd t ht).1)
    calc _ = |TensorField.Coordinates.component0S (I := I) b (B x) slots| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hM 2
  calc _ ≤ ∑ _slots : Fin (s + 1) → Fin (Module.finrank ℝ E),
        (4 * (Real.sqrt (α * β) + α / ℓ)) ^ 2 := Finset.sum_le_sum (fun slots _ => hentry slots)
    _ = _ := by simp

theorem sqrt_step_bound {X N α β ℓ : ℝ} (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hN : 1 ≤ N)
    (hX : X ≤ N * (4 * (Real.sqrt (α * β) + α / ℓ)) ^ 2) :
    Real.sqrt X ≤ (4 * N * (1 + 1 / ℓ)) * (Real.sqrt (α * β) + α) := by
  have hN0 : 0 ≤ N := by linarith
  have hs0 : 0 ≤ Real.sqrt (α * β) := Real.sqrt_nonneg _
  have hM0 : 0 ≤ 4 * (Real.sqrt (α * β) + α / ℓ) := by positivity
  have h1 : Real.sqrt X ≤ Real.sqrt N * (4 * (Real.sqrt (α * β) + α / ℓ)) := by
    calc Real.sqrt X ≤ Real.sqrt (N * (4 * (Real.sqrt (α * β) + α / ℓ)) ^ 2) :=
          Real.sqrt_le_sqrt hX
      _ = _ := by rw [Real.sqrt_mul hN0, Real.sqrt_sq hM0]
  have h2 : Real.sqrt N ≤ N := (Real.sqrt_le_iff).2 ⟨hN0, by nlinarith⟩
  have h3 : α / ℓ ≤ (1 / ℓ) * α := by rw [one_div, inv_mul_eq_div]
  have h4 : Real.sqrt (α * β) + α / ℓ ≤ (1 + 1 / ℓ) * (Real.sqrt (α * β) + α) := by
    have : 0 ≤ 1 / ℓ := by positivity
    nlinarith [mul_nonneg this hs0]
  calc Real.sqrt X ≤ Real.sqrt N * (4 * (Real.sqrt (α * β) + α / ℓ)) := h1
    _ ≤ N * (4 * ((1 + 1 / ℓ) * (Real.sqrt (α * β) + α))) :=
        mul_le_mul h2 (by linarith) hM0 hN0
    _ = _ := by ring

end DifferentialGeometry.Geometry.Comparison
