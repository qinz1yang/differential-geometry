module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Curve.ArcLengthBounds
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

@[expose] public section

open Bundle Manifold
open scoped ContDiff

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Curve.TensorJetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem ds_tensor_eval (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ℝ → M) {r : ℕ}
    (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (V : Fin r → (x t : ℝ) → TangentSpace I (γ x t))
    (x t : ℝ) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => γ y t) x)
    (hV : ∀ i, DifferentiableAt ℝ
      (chartRepAt (I := I) (fun y => γ y t) (fun y => V i y t) x) x) :
    ds (g t) (fun y => γ y t) (fun y => A t (γ y t) (fun i => V i y t)) x =
      TensorNabla.Iterated.totalNabla0SFun r (leviCivitaConnection (g t)) (A t) (γ x t)
        (Fin.cons (unitTangent (g t) (fun y => γ y t) x) (fun i => V i x t)) +
      ∑ i, A t (γ x t) (Function.update (fun j => V j x t) i
        (Ds (g t) (fun y => γ y t) (fun y => V i y t) x)) := by
  classical
  have hd := ParallelTransport.Derivative.tensor_eval_deriv (g t) (A t) (fun y => γ y t) (fun i y => V i y t) x hγ hV
  change HasDerivAt (fun y => A t (γ y t) (fun i => V i y t))
    (TensorNabla.Iterated.totalNabla0SFun r (leviCivitaConnection (g t)) (A t) (γ x t)
      (Fin.cons (Curvature.velocity (fun y => γ y t) x) (fun i => V i x t)) +
    ∑ i, A t (γ x t) (Function.update (fun j => V j x t) i
      (covDerivAlong (g t) (fun y => γ y t) (fun y => V i y t) x))) x at hd
  have hn : TensorNabla.Iterated.totalNabla0SFun r (leviCivitaConnection (g t)) (A t) (γ x t)
      (Fin.cons (unitTangent (g t) (fun y => γ y t) x) (fun i => V i x t)) =
      (Curvature.speed (g t) (fun y => γ y t) x)⁻¹ *
        TensorNabla.Iterated.totalNabla0SFun r (leviCivitaConnection (g t)) (A t) (γ x t)
          (Fin.cons (Curvature.velocity (fun y => γ y t) x) (fun i => V i x t)) := by
    let N : ContinuousMultilinearMap ℝ
        (fun _ : Fin (r + 1) => TangentSpace I (γ x t)) ℝ :=
      TensorNabla.Iterated.totalNabla0SFun r (leviCivitaConnection (g t)) (A t) (γ x t)
    change N.curryLeft
      ((Curvature.speed (g t) (fun y => γ y t) x)⁻¹ •
        Curvature.velocity (fun y => γ y t) x) (fun i => V i x t) =
      (Curvature.speed (g t) (fun y => γ y t) x)⁻¹ *
        N.curryLeft (Curvature.velocity (fun y => γ y t) x) (fun i => V i x t)
    exact congrArg (fun U : ContinuousMultilinearMap ℝ
        (fun _ : Fin r => TangentSpace I (γ x t)) ℝ => U (fun i => V i x t))
      (N.curryLeft.map_smul (Curvature.speed (g t) (fun y => γ y t) x)⁻¹
        (Curvature.velocity (fun y => γ y t) x))
  have hv (i : Fin r) : A t (γ x t) (Function.update (fun j => V j x t) i
      (Ds (g t) (fun y => γ y t) (fun y => V i y t) x)) =
      (Curvature.speed (g t) (fun y => γ y t) x)⁻¹ *
        A t (γ x t) (Function.update (fun j => V j x t) i
          (covDerivAlong (g t) (fun y => γ y t) (fun y => V i y t) x)) := by
    change A t (γ x t) (Function.update (fun j => V j x t) i
      ((Curvature.speed (g t) (fun y => γ y t) x)⁻¹ •
        covDerivAlong (g t) (fun y => γ y t) (fun y => V i y t) x)) = _
    exact (A t (γ x t)).map_update_smul (fun j => V j x t) i
      (Curvature.speed (g t) (fun y => γ y t) x)⁻¹
      (covDerivAlong (g t) (fun y => γ y t) (fun y => V i y t) x)
  rw [ds, hd.deriv, hn]
  simp_rw [hv]
  rw [mul_add, Finset.mul_sum]
  simp only [Curve.speed, Curvature.speed, Curvature.velocity]

omit [I.Boundaryless] [T2Space M] in
private theorem contDiffAt_tensor_eval (γ : ℝ → ℝ → M) {r : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) r)
    (V : Fin r → (x t : ℝ) → TangentSpace I (γ x t))
    (x t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun y => γ y t) x)
    (hV : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨γ y t, V i y t⟩ : TangentBundle I M)) x) :
    ContDiffAt ℝ ∞ (fun y => A (γ y t) (fun i => V i y t)) x := by
  have hh := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffWithinAt_section_apply_base r
    (fun y => γ y t) hγ.contMDiffWithinAt
    (fun y => A (γ y t))
    ((A.contMDiff.contMDiffAt.comp x hγ).contMDiffWithinAt (s := univ))
    (fun i y => V i y t) (fun i => (hV i).contMDiffWithinAt)
  apply contMDiffAt_iff_contDiffAt.mp
  apply contMDiffWithinAt_univ.mp
  exact hh

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_congr (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {f h : ℝ → ℝ} (heq : ∀ x, f x = h x) (m : ℕ) (x : ℝ) :
    (ds g γ)^[m] f x = (ds g γ)^[m] h x := by
  induction m generalizing x with
  | zero => exact heq x
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [funext ih]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_contDiff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, Curvature.velocity (I := I) γ x ≠ 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ ((ds g γ)^[m] f) := by
  have hs : ContDiff ℝ ∞ (fun x => (Curvature.speed g γ x)⁻¹) :=
    (contDiff_speed g hγ hi).inv (fun x => (Curvature.speed_pos (hi x)).ne')
  induction m with
  | zero => exact hf
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change ContDiff ℝ ∞ (fun x => (Curvature.speed g γ x)⁻¹ * deriv ((ds g γ)^[m] f) x)
    exact hs.mul ih.deriv'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_add (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, Curvature.velocity (I := I) γ x ≠ 0)
    (f h : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (m : ℕ) (x : ℝ) :
    (ds g γ)^[m] (fun y => f y + h y) x =
      (ds g γ)^[m] f x + (ds g γ)^[m] h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (Curvature.speed g γ x)⁻¹ *
      deriv (fun y => (ds g γ)^[m] (fun z => f z + h z) y) x = _
    rw [funext ih, deriv_fun_add
      ((iterated_ds_contDiff g γ hγ hi f hf m).differentiable (by simp) x)
      ((iterated_ds_contDiff g γ hγ hi h hh m).differentiable (by simp) x), mul_add]
    rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_sum (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x, Curvature.velocity (I := I) γ x ≠ 0)
    {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (m : ℕ) (x : ℝ) :
    (ds g γ)^[m] (fun y => ∑ i ∈ S, f i y) x =
      ∑ i ∈ S, (ds g γ)^[m] (f i) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (Curvature.speed g γ x)⁻¹ *
      deriv (fun y => (ds g γ)^[m] (fun z => ∑ i ∈ S, f i z) y) x = _
    rw [funext ih, deriv_fun_sum (fun i hiS =>
      (iterated_ds_contDiff g γ hγ hi (f i) (hf i hiS) m).differentiable (by simp) x),
      Finset.mul_sum]
    rfl

private def tensorTangentJet (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ℝ → M)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (x t : ℝ) : ℝ :=
  iterCov (g t) r (A t) j (γ x t)
    (fun i => iteratedDs (g t) (fun y => γ y t) (v i)
      (fun y => unitTangent (g t) (fun z => γ z t) y) x)

private theorem tensorTangentJet_contDiff (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ℝ → M) {r : ℕ}
    (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => γ x t))
    (hi : ∀ x, Curvature.velocity (I := I) (fun y => γ y t) x ≠ 0) :
    ContDiff ℝ ∞ (fun x => tensorTangentJet g γ A j v x t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact contDiffAt_tensor_eval γ (iterCov (g t) r (A t) j)
    (fun i y _ => iteratedDs (g t) (fun y => γ y t) (v i)
      (fun y => unitTangent (g t) (fun z => γ z t) y) y)
    x t (hγ x)
    (fun i => (iteratedDs_contMDiff (g t) (fun y => γ y t)
      (fun y => unitTangent (g t) (fun z => γ z t) y) hγ hi
      (contMDiff_unitTangent (g t) hγ hi) (v i)).contMDiffAt)

private theorem ds_tensorTangentJet (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ℝ → M) {r : ℕ}
    (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (x t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => γ x t))
    (hi : ∀ x, Curvature.velocity (I := I) (fun y => γ y t) x ≠ 0) :
    ds (g t) (fun y => γ y t) (fun y => tensorTangentJet g γ A j v y t) x =
      tensorTangentJet g γ A (j + 1) (Fin.cons 0 v) x t +
      ∑ i, tensorTangentJet g γ A j (Function.update v i (v i + 1)) x t := by
  classical
  let Z := fun d => iteratedDs (g t) (fun y => γ y t) d
    (fun y => unitTangent (g t) (fun z => γ z t) y)
  have hZ (d : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨γ y t, Z d y⟩ : TangentBundle I M)) :=
    iteratedDs_contMDiff (g t) (fun y => γ y t) _ hγ hi
      (contMDiff_unitTangent (g t) hγ hi) d
  have hh := ds_tensor_eval g γ (fun τ => iterCov (g τ) r (A τ) j)
    (fun i y _ => Z (v i) y) x t ((hγ x).mdifferentiableAt (by simp))
    (fun i => ParallelTransport.Derivative.chartRep_diff _ _ (hZ (v i)) x)
  have hsucc (d : ℕ) : Ds (g t) (fun y => γ y t) (fun y => Z d y) =
      fun y => Z (d + 1) y := by
    funext y
    simp only [Z, iteratedDs, Function.iterate_succ_apply']
  simp_rw [hsucc] at hh
  have hv (i : Fin (r + j)) : (fun l => Z (Function.update v i (v i + 1) l) x) =
      Function.update (fun l => Z (v l) x) i (Z (v i + 1) x) := by
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp only [Function.update_of_ne hl]
  have hhead : (fun i => Z (Fin.cons (α := fun _ : Fin (r + j + 1) => ℕ) 0 v i) x) =
      Fin.cons (unitTangent (g t) (fun y => γ y t) x)
        (fun i => Z (v i) x) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp_rw [← hv] at hh
  change ds (g t) (fun y => γ y t) (fun y => tensorTangentJet g γ A j v y t) x = _ at hh
  rw [hh]
  congr 1
  change _ = covStep (g t) (r + j) (iterCov (g t) r (A t) j) (γ x t)
    (fun i => Z (Fin.cons (α := fun _ : Fin (r + j + 1) => ℕ) 0 v i) x)
  rw [covStep_apply, hhead]


private theorem exists_iterated_ds_tensorTangentJet_bound
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ℝ → M) {J : Set ℝ}
    (hc : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => γ x t))
    (hi : ∀ t ∈ J, ∀ x, Curvature.velocity (I := I) (fun y => γ y t) x ≠ 0)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g t) (γ x t) (r + j)
        (iterCov (g t) r (A t) j (γ x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq (g t) (fun y => γ y t)
        (iteratedDs (g t) (fun y => γ y t) j
          (fun y => unitTangent (g t) (fun z => γ z t) y)) x) ≤ C)
    (m j : ℕ) (v : Fin (r + j) → ℕ) :
    ∃ C : ℝ, ∀ x t, t ∈ J →
      |(ds (g t) (fun y => γ y t))^[m]
        (fun y => tensorTangentJet g γ A j v y t) x| ≤ C := by
  classical
  induction m generalizing j with
  | zero =>
    obtain ⟨C, hC⟩ := hambient j
    choose B hB using hjets
    let P := fun k => max 0 (B k)
    have hP (k : ℕ) : 0 ≤ P k := le_max_left _ _
    refine ⟨max 0 C * ∏ i, P (v i), fun x t ht => ?_⟩
    change |iterCov (g t) r (A t) j (γ x t)
      (fun i => iteratedDs (g t) (fun y => γ y t) (v i)
        (fun y => unitTangent (g t) (fun z => γ z t) y) x)| ≤ _
    refine (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (g t) (γ x t) (r + j) _ _).trans ?_
    apply mul_le_mul ((hC x t ht).trans (le_max_right _ _))
    · exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
        (fun i _ => (hB (v i) x t ht).trans (le_max_right _ _))
    · exact Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
    · exact le_max_left _ _
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih (j + 1) (Fin.cons 0 v)
    have hterm := fun i : Fin (r + j) => ih j (Function.update v i (v i + 1))
    choose B hB using hterm
    refine ⟨C + ∑ i, B i, fun x t ht => ?_⟩
    have heq : ∀ y, ds (g t) (fun z => γ z t)
        (fun z => tensorTangentJet g γ A j v z t) y =
        tensorTangentJet g γ A (j + 1) (Fin.cons 0 v) y t +
          ∑ i, tensorTangentJet g γ A j (Function.update v i (v i + 1)) y t :=
      fun y => ds_tensorTangentJet g γ A j v y t (hc t ht) (hi t ht)
    rw [Function.iterate_succ_apply]
    rw [iterated_ds_congr (g t) (fun y => γ y t) heq m x]
    rw [iterated_ds_add (g t) (fun y => γ y t) (hc t ht) (hi t ht) _ _
      (tensorTangentJet_contDiff g γ A (j + 1) (Fin.cons 0 v) t (hc t ht) (hi t ht))
      (ContDiff.sum (fun i _ => tensorTangentJet_contDiff g γ A j
        (Function.update v i (v i + 1)) t (hc t ht) (hi t ht))) m x]
    rw [iterated_ds_sum (g t) (fun y => γ y t) (hc t ht) (hi t ht) Finset.univ
      (fun i y => tensorTangentJet g γ A j (Function.update v i (v i + 1)) y t)
      (fun i _ => tensorTangentJet_contDiff g γ A j (Function.update v i (v i + 1)) t
        (hc t ht) (hi t ht)) m x]
    exact (abs_add_le _ _).trans (add_le_add (hC x t ht)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hB i x t ht))))

theorem exists_iterated_ds_tensor_unitTangent_bound
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ℝ → M) {J : Set ℝ}
    (hc : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => γ x t))
    (hi : ∀ t ∈ J, ∀ x, Curvature.velocity (I := I) (fun y => γ y t) x ≠ 0)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g t) (γ x t) (r + j)
        (iterCov (g t) r (A t) j (γ x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq (g t) (fun y => γ y t)
        (iteratedDs (g t) (fun y => γ y t) j
          (fun y => unitTangent (g t) (fun z => γ z t) y)) x) ≤ C)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, t ∈ J →
      |(ds (g t) (fun y => γ y t))^[m]
        (fun y => A t (γ y t)
          (fun _ => unitTangent (g t) (fun z => γ z t) y)) x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_iterated_ds_tensorTangentJet_bound g γ hc hi A hambient hjets
    m 0 (fun _ => 0)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun x t ht => ?_⟩
  change |(ds (g t) (fun y => γ y t))^[m]
    (fun y => A t (γ y t) (fun _ => unitTangent (g t) (fun z => γ z t) y)) x| ≤ _
  exact (hC x t ht).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem curve_inner_contDiff (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (V W : ∀ x, TangentSpace I (gamma x))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (W x))) :
    ContDiff ℝ ∞ (fun x => g.inner (gamma x) (V x) (W x)) := by
  have htotal : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (gamma x) (g.inner (gamma x) (V x) (W x))) := by
    apply ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.comp hg
    · exact hV
    · exact hW
  apply contMDiff_iff_contDiff.mp
  intro x
  have hx := htotal x
  simp only [contMDiffAt_totalSpace_iff] at hx
  exact hx.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem curve_velocity_contMDiff (gamma : ℝ → M)
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (mfderiv 𝓘(ℝ, ℝ) I gamma x (1 : ℝ))) := by
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun x : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ)) := by
    intro x
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
    (tangentMap 𝓘(ℝ, ℝ) I gamma ∘ fun x : ℝ =>
      TotalSpace.mk' ℝ (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ))
  exact (hg.contMDiff_tangentMap (le_refl _)).comp hunit

end DifferentialGeometry.Geometry.Curve.TensorJetBounds

end
