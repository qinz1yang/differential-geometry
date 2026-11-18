module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Analysis.Calculus.Matrix.Inverse
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import DifferentialGeometry.Geometry.Curvature.OrthonormalFrameTrace

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem orthonormalFrame_bicontraction_contMDiff
    (g : SmoothRiemannianMetric I M)
    {K D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (K x)))
    (hD : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (D x)))
    {e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    (he_smooth : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (e i x)))
    (_he : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ∑ i, ∑ j,
        K x (e i x) (e j x) * D x (e i x) (e j x)) := by
  classical
  have hK_eval : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => K x (e i x) (e j x)) := by
    intro i j
    have h := ContMDiff.clm_bundle_apply₂ (𝕜 := ℝ) (n := ∞)
      (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (E₃ := fun _ : M => ℝ) (b := id) hK (he_smooth i) (he_smooth j)
    intro x
    exact (contMDiffAt_section (F := ℝ) (E := fun _ : M => ℝ) x).mp (h x)
  have hD_eval : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => D x (e i x) (e j x)) := by
    intro i j
    have h := ContMDiff.clm_bundle_apply₂ (𝕜 := ℝ) (n := ∞)
      (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (E₃ := fun _ : M => ℝ) (b := id) hD (he_smooth i) (he_smooth j)
    intro x
    exact (contMDiffAt_section (F := ℝ) (E := fun _ : M => ℝ) x).mp (h x)
  exact ContMDiff.sum fun i _ => ContMDiff.sum fun j _ =>
    (hK_eval i j).mul (hD_eval i j)

theorem sum_eval_update_mul_inner_eq_eval_ofCore
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [FiniteDimensional ℝ V]
    (C : InnerProductSpace.Core ℝ V) {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, C.inner (e i) (e j) = if i = j then 1 else 0)
    (base : Fin n → V) (i : Fin n) (w : V) :
    ∑ k, L (Function.update base i (e k)) * C.inner w (e k) =
      L (Function.update base i w) := by
  classical
  let T : V →ₗ[ℝ] V :=
    { toFun := fun w => ∑ k, C.inner w (e k) • e k
      map_add' := fun w w' => by
        simp only [C.add_left, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [C.smul_left, Finset.smul_sum, smul_smul,
          starRingEnd_apply, star_trivial, RingHom.id_apply] }
  have hT_e : ∀ j, T (e j) = e j := by
    intro j
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · rw [he j j, ite_eq_left rfl, one_smul]
    · intro k _ hkj
      rw [he j k, ite_eq_right (Ne.symm hkj), zero_smul]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let f : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => C.inner v (e j)
        map_add' := fun v v' => C.add_left v v' (e j)
        map_smul' := fun a v => by
          simp only [C.smul_left, starRingEnd_apply, star_trivial,
            RingHom.id_apply, smul_eq_mul] }
    have h := congrArg f hc
    simp only [map_sum, map_smul, f.map_zero, smul_eq_mul] at h
    have hsum : ∑ x, c x * C.inner (e x) (e j) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [he j j, ite_eq_left rfl, mul_one]
      · intro k _ hkj
        rw [he k j, ite_eq_right hkj, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, hsum] using h
  have hspan : Submodule.span ℝ (Set.range e) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hT : T = LinearMap.id := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨j, rfl⟩
    exact hT_e j
  have hwT : T w = w := by
    simpa only [LinearMap.id_coe, id_eq] using LinearMap.congr_fun hT w
  have hw : w = ∑ k, C.inner w (e k) • e k := by
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk] using hwT.symm
  conv_rhs => rw [hw]
  change ∑ k, L.toMultilinearMap (Function.update base i (e k)) * C.inner w (e k) =
    L.toMultilinearMap (Function.update base i (∑ k, C.inner w (e k) • e k))
  rw [L.toMultilinearMap.map_update_sum (t := Finset.univ) (i := i)
    (g := fun k => C.inner w (e k) • e k) (m := base)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [L.toMultilinearMap.map_update_smul, smul_eq_mul]
  ring

theorem sum_eval_update_mul_inner_eq_eval
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : Orthonormal ℝ e)
    (base : Fin n → V) (i : Fin n) (w : V) :
    ∑ k, L (Function.update base i (e k)) * inner ℝ w (e k) =
      L (Function.update base i w) := by
  refine sum_eval_update_mul_inner_eq_eval_ofCore (InnerProductSpace.toCore) L e ?_ base i w
  intro a b
  change inner ℝ (e a) (e b) = if a = b then 1 else 0
  exact (orthonormal_iff_ite.mp he) a b

end DifferentialGeometry.Geometry.Riemannian

end

namespace DifferentialGeometry.Geometry.Metric

open Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mvfderiv_basisInvMetric_eq_zero_of_parallel_frame {n : ℕ} {x : M} {w : TangentSpace I x}
    (g : SmoothRiemannianMetric I M)
    (V : Fin n → (y : M) → TangentSpace I y)
    (basisOf : (p : M) → Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = V a p)
    (hV : ∀ a b, MDiffAt (fun p => g.inner p (V a p) (V b p)) x)
    (h0 : ∀ a b, mvfderiv I (fun p => g.inner p (V a p) (V b p)) x w = 0)
    (i j : Fin n) :
    mvfderiv I (fun p => basisInvMetric (I := I) g p (basisOf p) i j) x w = 0 := by
  classical
  let Gram : M → Matrix (Fin n) (Fin n) ℝ :=
    fun p => Matrix.of (fun a b => g.inner p (V a p) (V b p))
  have hGram : ∀ a b, MDiffAt (fun p => Gram p a b) x := fun a b => hV a b
  have hGram0 : ∀ a b, mvfderiv I (fun p => Gram p a b) x w = 0 := fun a b => h0 a b
  have hbx : ∀ a, basisOf x a = V a x := hbasis.self_of_nhds
  have hprod : Matrix.of (basisInvMetric (I := I) g x (basisOf x)) * Gram x = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Gram, Matrix.of_apply, hbx] using
      (basisInvMetric_isInverse (I := I) g x (basisOf x) a b).1
  have hdet : (Gram x).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hprod
  have hmain := DifferentialGeometry.Analysis.mvfderiv_matrix_inv_eq_zero_of_entry_mvfderiv_eq_zero (I := I)
    (G := Gram) hGram hGram0 hdet i j
  have heq : (fun p => basisInvMetric (I := I) g p (basisOf p) i j)
      =ᶠ[𝓝 x] (fun p => (Gram p)⁻¹ i j) := by
    filter_upwards [hbasis] with p hp
    have hmat : Matrix.of (fun a b => g.inner p (basisOf p a) (basisOf p b)) = Gram p := by
      ext a b
      simp only [Gram, Matrix.of_apply]
      rw [hp a, hp b]
    rw [basisInvMetric_eq_matrix_inv (I := I) g (basisOf p), hmat]
  rw [DifferentialGeometry.Analysis.mvfderiv_congr_of_eventuallyEq heq]
  exact hmain

end DifferentialGeometry.Geometry.Metric
