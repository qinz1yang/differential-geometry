module

public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.Basic
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
public import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

namespace DifferentialGeometry

open Bundle Set IsManifold ContinuousLinearMap
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm
open DifferentialGeometry.Geometry.Operator
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [T2Space M]

private theorem update_comp_perm {s : ℕ} {V : Type*} (e : Equiv.Perm (Fin s))
    (slots : Fin s → V) (a : Fin s) (w : V) :
    Function.update (fun b : Fin s => slots (e b)) a w =
      (Function.update slots (e a) w) ∘ e := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [Function.update]
  · have hne : e b ≠ e a := fun h => hb (e.injective h)
    simp [Function.update, hb, hne]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem mvfderiv_zero_at {x : M} (v : TangentSpace I x) :
    mvfderiv (I := I) (fun _ : M => (0 : Real)) x v = 0 := by
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I) (fun _ : M => (0 : Real)) x v]
  simp

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem mdiffAt_const_mul {f : M → ℝ} {x : M} (c : ℝ)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    MDifferentiableAt I 𝓘(Real, Real) (fun p : M => c * f p) x := by
  have hfun : (fun p : M => c * f p) = f * (fun _ : M => c) := by
    funext p
    simp [Pi.mul_apply, mul_comm]
  rw [hfun]
  exact hf.mul (mdifferentiableAt_const (I := I) (I' := 𝓘(Real, Real)) (c := c) (x := x))

omit [T2Space M] in
private theorem Geometry.Curvature.Algebraic.deriv_linear_combination {s : ℕ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {α : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s}
    {nablaAlpha : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)}
    (h : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov α nablaAlpha)
    {ι : Type*} [Fintype ι]
    (perms : ι → Equiv.Perm (Fin s)) (c : ι → ℝ)
    (hid : ∀ p : M, ∀ slots : Fin s → TangentSpace I p,
      (∑ k : ι, c k * α p (fun a : Fin s => slots (perms k a))) = 0)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    (∑ k : ι, c k * nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x))) = 0 := by
  classical
  have hEV : ∀ k : ι,
      nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x) -
          ∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x))) := by
    intro k
    exact TotalNabla0SRealizes.eval_smooth_slots (I := I) h X (fun a : Fin s => V (perms k a)) x
  have hgdiff : ∀ k : ι, MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x := by
    intro k
    exact (DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (I := I) α
      (fun a : Fin s => V (perms k a)) x).mdifferentiableAt (by simp)
  have hgzero : (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) =ᶠ[𝓝 x]
      fun _ : M => (0 : Real) := by
    filter_upwards with p
    exact hid p (fun a : Fin s => V a p)
  have hExt : (∑ k : ι, c k * mvfderiv (I := I)
      (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x)) = 0 := by
    calc
      (∑ k : ι, c k * mvfderiv (I := I)
          (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x))
          = ∑ k : ι, mvfderiv (I := I)
              (fun p : M => c k * α p (fun a : Fin s => V (perms k a) p)) x (X x) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [mvfderiv_const_mul_apply (I := I) (c k) (X x) (hgdiff k)]
      _ = mvfderiv (I := I)
            (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) x (X x) := by
          have hfun : (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) =
              Finset.univ.sum (fun k : ι => fun p : M => c k * α p (fun a : Fin s => V (perms k a) p)) := by
            funext p
            simp [Finset.sum_apply]
          rw [hfun]
          rw [oneForm_mvfderiv_finset_sum (I := I) (t := Finset.univ)
            (f := fun k : ι => fun p : M => c k * α p (fun a : Fin s => V (perms k a) p))
            (x := x) (v := X x) (by
              intro k _
              exact mdiffAt_const_mul (c k) (hgdiff k))]
      _ = 0 := by
          rw [oneForm_mvfderiv_congr_eventually (I := I) (v := X x) hgzero]
          exact mvfderiv_zero_at (I := I) (X x)
  have hreindex : ∀ k : ι,
      (∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
          ((cov (fun p : M => V (perms k a) p) x) (X x)))) =
        ∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
    intro k
    calc
      (∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
          ((cov (fun p : M => V (perms k a) p) x) (X x))))
          = ∑ a' : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) ((perms k).symm a')
              ((cov (fun p : M => V a' p) x (X x)))) := by
            rw [← Equiv.sum_comp (perms k).symm (fun a : Fin s =>
              α x (Function.update (fun b : Fin s => V (perms k b) x) a
                ((cov (fun p : M => V (perms k a) p) x (X x)))))]
            refine Finset.sum_congr rfl ?_
            intro a' _
            congr 1
            simp [Equiv.apply_symm_apply]
      _ = ∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
            refine Finset.sum_congr rfl ?_
            intro a' _
            rw [update_comp_perm (perms k) (fun b : Fin s => V b x) ((perms k).symm a')
              (cov (fun p : M => V a' p) x (X x))]
            simp [Equiv.apply_symm_apply, Function.comp_def]
  have hCorrection : (∑ k : ι, c k * (∑ a : Fin s, α x
      (Function.update (fun b : Fin s => V (perms k b) x) a
        ((cov (fun p : M => V (perms k a) p) x) (X x))))) = 0 := by
    calc
      (∑ k : ι, c k * (∑ a : Fin s, α x
          (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x)))))
          = ∑ k : ι, c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [hreindex k]
      _ = ∑ a' : Fin s, ∑ k : ι, c k * α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
            have hmul : (∑ k : ι, c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                  ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)))) =
                ∑ k : ι, ∑ a' : Fin s, c k * α x ((Function.update (fun b : Fin s => V b x) a'
                  ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
              refine Finset.sum_congr rfl ?_
              intro k _
              calc
                c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                      ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)))
                    = (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) * c k := by
                        rw [mul_comm]
                _ = ∑ a' : Fin s, (α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) * c k := by
                        rw [Finset.sum_mul]
                _ = ∑ a' : Fin s, c k * α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
                        refine Finset.sum_congr rfl ?_
                        intro a' _
                        rw [mul_comm]
            rw [hmul]
            rw [Finset.sum_comm]
      _ = 0 := by
            refine Finset.sum_eq_zero ?_
            intro a' _
            simpa [Function.comp_def] using
              (hid x (Function.update (fun b : Fin s => V b x) a'
                ((cov (fun p : M => V a' p) x) (X x))))
  calc
    (∑ k : ι, c k * nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x)))
        = ∑ k : ι, c k * (mvfderiv (I := I)
            (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x) -
          ∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x)))) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hEV k]
    _ = (∑ k : ι, c k * mvfderiv (I := I)
          (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x)) -
        (∑ k : ι, c k * (∑ a : Fin s, α x
          (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x))))) := by
          simp [Finset.sum_sub_distrib, mul_sub]
    _ = 0 := by
          rw [hExt, hCorrection]
          ring

end DifferentialGeometry

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [T2Space M]

theorem isAlgCurvForm_nabla
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (nablaα : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 5)
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 cov α nablaα)
    (hAlg : ∀ y : M, IsAlgCurvForm
      (fun X Y Z W : TangentSpace I y => tensor04StandardAt (I := I) (M := M) (α y) X Y Z W))
    (x : M) :
    ∀ u X Y Z W : TangentSpace I x,
      nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 Y X Z W)) ∧
      nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 X Y W Z)) ∧
      nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
        nablaα x (Fin.cons u (vec4 Z X Y W)) = 0 := by
  classical
  intro u X Y Z W
  let U : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u).choose
  have hU : U x = u :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose
  have hV : ∀ a : Fin 4, V a x = vec4 X Y Z W a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose_spec
  let s : Fin 4 → TangentSpace I x := fun b => V b x
  let d : Fin 4 → TangentSpace I x := fun a => (cov (fun p : M => V a p) x) (U x)
  let f : M → ℝ := fun p => α p (fun a : Fin 4 => V a p)
  have hslots : (fun a : Fin 4 => V a x) = vec4 X Y Z W := by
    funext a
    exact hV a
  have hderiv : nablaα x (Fin.cons u (vec4 X Y Z W)) =
      mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := by
    have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V x
    simpa [hU, s, d, f, hslots] using h
  have hmdiff_f : MDifferentiableAt I 𝓘(Real, Real) f x :=
    ContMDiffAt.mdifferentiableAt
      (Connection.TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V x)
      (by simp)
  have hderiv_perm : ∀ (Wp : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
      (hW : (fun a : Fin 4 => Wp a x) = vec4 Y X Z W),
      nablaα x (Fin.cons u (vec4 Y X Z W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => Wp a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => Wp b x) a
            ((cov (fun p : M => Wp a p) x) (U x))) := by
    intro Wp hW
    have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U Wp x
    simpa [hU, hW] using h
  have hanti1 : nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 Y X Z W)) := by
    let σ01 : Fin 4 → Fin 4 := fun a => if a = 0 then 1 else if a = 1 then 0 else a
    let V01 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (σ01 a)
    have hV01 : (fun a : Fin 4 => V01 a x) = vec4 Y X Z W := by
      funext a
      fin_cases a <;> simp [V01, σ01, hV, vec4]
    have hderiv01 : nablaα x (Fin.cons u (vec4 Y X Z W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V01 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
            ((cov (fun p : M => V01 a p) x) (U x))) := hderiv_perm V01 hV01
    have hfun01 : (fun p : M => α p (fun a : Fin 4 => V01 a p)) =
        fun p : M => -α p (fun a : Fin 4 => V a p) := by
      funext p
      have hrec1 : (fun a : Fin 4 => V01 a p) = vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [V01, σ01, vec4]
      have hrec2 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      calc
        α p (fun a : Fin 4 => V01 a p)
            = tensor04StandardAt (I := I) (M := M) (α p) (V 1 p) (V 0 p) (V 2 p) (V 3 p) := by
              rw [hrec1]
              rfl
        _ = -tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
              exact (hAlg p).anti_first (V 1 p) (V 0 p) (V 2 p) (V 3 p)
        _ = -α p (fun a : Fin 4 => V a p) := by
              rw [hrec2]
              rfl
    have hext01 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V01 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -α p (fun a : Fin 4 => V a p)) x (U x) =
          -mvfderiv (I := I) f x (U x) :=
        DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.mvfderiv_neg_at (I := I) (f := f) (x := x) (U x)
      rw [← hfun01] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ σ01) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ σ01) = tensor04StandardAt (I := I) (M := M) (α x) (v 1) (v 0) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [σ01, vec4]
      have hanti := (hAlg x).anti_first (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, hanti]
      ring
    have hsum01 : (∑ a : Fin 4, α x (Function.update s a (d a))) =
        -(∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
          ((cov (fun p : M => V01 a p) x) (U x)))) := by
      have hpair := DifferentialGeometry.Analysis.Multilinear.sum_update_add_sum_update_comp_of_antisymm (α x) s d σ01
        (by intro a; fin_cases a <;> simp [σ01]) hβ
      have hsimpa : (∑ a : Fin 4, α x (Function.update (s ∘ σ01) a (d (σ01 a)))) =
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
            ((cov (fun p : M => V01 a p) x) (U x))) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
      linarith [hpair, hsimpa]
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W))
          = mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := hderiv
      _ = -nablaα x (Fin.cons u (vec4 Y X Z W)) := by
            rw [hderiv01]
            rw [hext01, hsum01]
            ring
  have hanti2 : nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 X Y W Z)) := by
    let σ23 : Fin 4 → Fin 4 := fun a => if a = 2 then 3 else if a = 3 then 2 else a
    let V23 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (σ23 a)
    have hV23 : (fun a : Fin 4 => V23 a x) = vec4 X Y W Z := by
      funext a
      fin_cases a <;> simp [V23, σ23, hV, vec4]
    have hderiv23 : nablaα x (Fin.cons u (vec4 X Y W Z)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V23 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
            ((cov (fun p : M => V23 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V23 x
      simpa [hU, hV23] using h
    have hfun23 : (fun p : M => α p (fun a : Fin 4 => V23 a p)) =
        fun p : M => -α p (fun a : Fin 4 => V a p) := by
      funext p
      have hrec1 : (fun a : Fin 4 => V23 a p) = vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p) := by
        funext a
        fin_cases a <;> simp [V23, σ23, vec4]
      have hrec2 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      calc
        α p (fun a : Fin 4 => V23 a p)
            = tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 3 p) (V 2 p) := by
              rw [hrec1]
              rfl
        _ = -tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
              exact (hAlg p).anti_last (V 0 p) (V 1 p) (V 3 p) (V 2 p)
        _ = -α p (fun a : Fin 4 => V a p) := by
              rw [hrec2]
              rfl
    have hext23 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V23 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -α p (fun a : Fin 4 => V a p)) x (U x) =
          -mvfderiv (I := I) f x (U x) :=
        DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.mvfderiv_neg_at (I := I) (f := f) (x := x) (U x)
      rw [← hfun23] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ σ23) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ σ23) = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 3) (v 2) := by
        congr 1
        funext b
        fin_cases b <;> simp [σ23, vec4]
      have hanti := (hAlg x).anti_last (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, hanti]
      ring
    have hsum23 : (∑ a : Fin 4, α x (Function.update s a (d a))) =
        -(∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
          ((cov (fun p : M => V23 a p) x) (U x)))) := by
      have hpair := DifferentialGeometry.Analysis.Multilinear.sum_update_add_sum_update_comp_of_antisymm (α x) s d σ23
        (by intro a; fin_cases a <;> simp [σ23]) hβ
      have hsimpa : (∑ a : Fin 4, α x (Function.update (s ∘ σ23) a (d (σ23 a)))) =
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
            ((cov (fun p : M => V23 a p) x) (U x))) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
      linarith [hpair, hsimpa]
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W))
          = mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := hderiv
      _ = -nablaα x (Fin.cons u (vec4 X Y W Z)) := by
            rw [hderiv23]
            rw [hext23, hsum23]
            ring
  have hbianchi : nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
      nablaα x (Fin.cons u (vec4 Z X Y W)) = 0 := by
    let τ : Fin 4 → Fin 4 := fun a => if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 0 else a
    let V2 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (τ a)
    let V3 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (τ (τ a))
    have hV2 : (fun a : Fin 4 => V2 a x) = vec4 Y Z X W := by
      funext a
      fin_cases a <;> simp [V2, τ, hV, vec4]
    have hV3 : (fun a : Fin 4 => V3 a x) = vec4 Z X Y W := by
      funext a
      fin_cases a <;> simp [V3, τ, hV, vec4]
    have hderiv2 : nablaα x (Fin.cons u (vec4 Y Z X W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V2 x
      simpa [hU, hV2] using h
    have hderiv3 : nablaα x (Fin.cons u (vec4 Z X Y W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
            ((cov (fun p : M => V3 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V3 x
      simpa [hU, hV3] using h
    have hfun2 : (fun p : M => α p (fun a : Fin 4 => V2 a p)) =
        fun p : M => α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) := by
      funext p
      congr 1
      funext a
      fin_cases a <;> simp [V2, τ, vec4]
    have hfun3 : (fun p : M => α p (fun a : Fin 4 => V3 a p)) =
        fun p : M => α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
      funext p
      congr 1
      funext a
      fin_cases a <;> simp [V3, τ, vec4]
    have hfun : (fun p : M => α p (fun a : Fin 4 => V a p)) +
        (fun p : M => α p (fun a : Fin 4 => V2 a p)) +
        (fun p : M => α p (fun a : Fin 4 => V3 a p)) = 0 := by
      funext p
      have hrec1 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      have hb := (hAlg p).bianchi (V 0 p) (V 1 p) (V 2 p) (V 3 p)
      have h2p : α p (fun a : Fin 4 => V2 a p) = α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) := by
        congr 1
        funext a
        fin_cases a <;> simp [V2, τ, vec4]
      have h3p : α p (fun a : Fin 4 => V3 a p) = α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
        congr 1
        funext a
        fin_cases a <;> simp [V3, τ, vec4]
      calc
        α p (fun a : Fin 4 => V a p) + α p (fun a : Fin 4 => V2 a p) + α p (fun a : Fin 4 => V3 a p)
            = α p (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) +
                α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) +
                α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
              rw [hrec1, h2p, h3p]
        _ = 0 := hb
    have hext2 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) - mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) := by
      let f2 : M → ℝ := fun p => α p (fun a : Fin 4 => V2 a p)
      let f3 : M → ℝ := fun p => α p (fun a : Fin 4 => V3 a p)
      have h1 : mvfderiv (I := I) (f + f2 + f3) x (U x) = 0 := by
        have hzero : f + f2 + f3 = 0 := hfun
        simp [hzero]
      have hmd1 : MDifferentiableAt I 𝓘(Real, Real) f x := hmdiff_f
      have hmd2 : MDifferentiableAt I 𝓘(Real, Real) f2 x :=
        ContMDiffAt.mdifferentiableAt
          (Connection.TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V2 x)
          (by simp)
      have hmd3 : MDifferentiableAt I 𝓘(Real, Real) f3 x :=
        ContMDiffAt.mdifferentiableAt
          (Connection.TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V3 x)
          (by simp)
      have h12 := mvfderiv_add (I := I) (g := f) (g' := f2) (x := x) hmd1 hmd2
      have h123 := mvfderiv_add (I := I) (g := f + f2) (g' := f3) (x := x) (hmd1.add hmd2) hmd3
      have hsum_deriv : mvfderiv (I := I) (f + f2 + f3) x (U x) =
          mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
            mvfderiv (I := I) f3 x (U x) := by
        calc
          mvfderiv (I := I) (f + f2 + f3) x (U x)
              = mvfderiv (I := I) (f + f2) x (U x) + mvfderiv (I := I) f3 x (U x) := by
                simpa [add_apply] using congr(($(h123) : _) (U x))
          _ = (mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x)) +
                mvfderiv (I := I) f3 x (U x) := by
                have happ : mvfderiv (I := I) (f + f2) x (U x) =
                    mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) := by
                  simpa [add_apply] using congr(($(h12) : _) (U x))
                rw [happ]
          _ = mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
                mvfderiv (I := I) f3 x (U x) := by
                simp [add_assoc]
      have htotal : mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
            mvfderiv (I := I) f3 x (U x) = 0 := by
        rwa [hsum_deriv] at h1
      linarith
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ τ) + α x (v ∘ τ ∘ τ) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ τ) = tensor04StandardAt (I := I) (M := M) (α x) (v 1) (v 2) (v 0) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [τ, vec4]
      have h3 : α x (v ∘ τ ∘ τ) = tensor04StandardAt (I := I) (M := M) (α x) (v 2) (v 0) (v 1) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [τ, vec4]
      have hb := (hAlg x).bianchi (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, h3]
      exact hb
    have hsum2 : (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
          ((cov (fun p : M => V2 a p) x) (U x)))) =
        ∑ a : Fin 4, α x (Function.update (s ∘ τ) a (d (τ a))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
    have hsum3 : (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
          ((cov (fun p : M => V3 a p) x) (U x)))) =
        ∑ a : Fin 4, α x (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a)))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
    have hpair := DifferentialGeometry.Analysis.Multilinear.sum_update_add_sum_update_comp_of_antisymm_three_cycle (α x) s d τ
      (by intro a; fin_cases a <;> simp [τ]) hβ
    have hS : (∑ a : Fin 4, α x (Function.update s a (d a))) +
        (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
          ((cov (fun p : M => V2 a p) x) (U x)))) +
        (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
          ((cov (fun p : M => V3 a p) x) (U x)))) = 0 := by
      simpa [hsum2, hsum3] using hpair
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
          nablaα x (Fin.cons u (vec4 Z X Y W))
          = (mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a))) +
              (mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) -
                ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
                  ((cov (fun p : M => V2 a p) x) (U x)))) +
              (mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) -
                ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
                  ((cov (fun p : M => V3 a p) x) (U x)))) := by
            rw [hderiv, hderiv2, hderiv3]
      _ = 0 := by
            rw [hext2]
            linarith [hS]
  exact ⟨hanti1, hanti2, hbianchi⟩


private def succPerm {s : ℕ} (e : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + 1)) where
  toFun := fun i => Fin.cases (0 : Fin (s + 1)) (fun i' : Fin s => Fin.succ (e i')) i
  invFun := fun i => Fin.cases (0 : Fin (s + 1)) (fun i' : Fin s => Fin.succ (e.symm i')) i
  left_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => simp

private theorem fin_cons_comp_succPerm {s : ℕ} {V : Type*} (u : V) (f : Fin s → V)
    (e : Equiv.Perm (Fin s)) :
    (Fin.cons u f) ∘ succPerm e = Fin.cons u (f ∘ e) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [succPerm]
  | succ i' => simp [succPerm, Function.comp_def]

private theorem fin_cons_tail {s : ℕ} {V : Type*} (f : Fin (s + 1) → V) :
    Fin.cons (f 0) (fun i : Fin s => f (i.succ)) = f := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i' => simp

private theorem update_comp_perm {s : ℕ} {V : Type*} (e : Equiv.Perm (Fin s))
    (slots : Fin s → V) (a : Fin s) (w : V) :
    Function.update (fun b : Fin s => slots (e b)) a w =
      (Function.update slots (e a) w) ∘ e := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [Function.update]
  · have hne : e b ≠ e a := fun h => hb (e.injective h)
    simp [Function.update, hb, hne]

private def finCycle012 : Equiv.Perm (Fin 4) where
  toFun := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else 3
  invFun := fun i => if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 1 else 3
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_comp_swap01 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (Equiv.swap (0 : Fin 4) (1 : Fin 4) a)) =
      vec4 (slots 1) (slots 0) (slots 2) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, Equiv.swap_apply_def]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, Equiv.swap_apply_def]
              | succ a3 => exact Fin.elim0 a3

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_comp_swap23 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (Equiv.swap (2 : Fin 4) (3 : Fin 4) a)) =
      vec4 (slots 0) (slots 1) (slots 3) (slots 2) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, Equiv.swap_apply_def]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, Equiv.swap_apply_def]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_comp_cycle012 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (finCycle012 a)) =
      vec4 (slots 1) (slots 2) (slots 0) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, finCycle012]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, finCycle012]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, finCycle012]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, finCycle012]
              | succ a3 => exact Fin.elim0 a3

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_comp_cycle012_sq {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots ((finCycle012.trans finCycle012) a)) =
      vec4 (slots 2) (slots 0) (slots 1) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, finCycle012]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, finCycle012]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, finCycle012]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, finCycle012]
              | succ a3 => exact Fin.elim0 a3


omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_self {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots a) = vec4 (slots 0) (slots 1) (slots 2) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
private theorem vec4_self_refl {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots ((Equiv.refl (Fin 4)) a)) = vec4 (slots 0) (slots 1) (slots 2) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

theorem isAlgCurvForm_nabla2
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (nablaα : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 5)
    (nabla2α : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 6)
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 cov α nablaα)
    (h2A : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 cov nablaα nabla2α)
    (hAlg : ∀ y : M, IsAlgCurvForm
      (fun X Y Z W : TangentSpace I y => tensor04StandardAt (I := I) (M := M) (α y) X Y Z W))
    (x : M) :
    ∀ u1 u2 X Y Z W : TangentSpace I x,
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
          -nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Y X Z W))) ∧
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
          -nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y W Z))) ∧
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) +
          nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Y Z X W))) +
          nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Z X Y W))) = 0 := by
  classical
  have hSym5 : ∀ y : M, ∀ u X Y Z W : TangentSpace I y,
      nablaα y (Fin.cons u (vec4 X Y Z W)) = -nablaα y (Fin.cons u (vec4 Y X Z W)) ∧
      nablaα y (Fin.cons u (vec4 X Y Z W)) = -nablaα y (Fin.cons u (vec4 X Y W Z)) ∧
      nablaα y (Fin.cons u (vec4 X Y Z W)) + nablaα y (Fin.cons u (vec4 Y Z X W)) +
        nablaα y (Fin.cons u (vec4 Z X Y W)) = 0 :=
    fun y => isAlgCurvForm_nabla (I := I) cov α nablaα hA hAlg y
  intro u1 u2 X Y Z W
  let U1 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u1).choose
  have hU1 : U1 x = u1 :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u1).choose_spec
  let U2 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u2).choose
  have hU2 : U2 x = u2 :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u2).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose
  have hV : ∀ a : Fin 4, V a x = vec4 X Y Z W a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose_spec
  let W2 : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    Fin.cons U2 V
  have htransfer :
      ∀ {ι : Type} [Fintype ι] (perms : ι → Equiv.Perm (Fin 4)),
        (∀ y : M, ∀ u : TangentSpace I y, ∀ slots : Fin 4 → TangentSpace I y,
          (∑ k : ι, nablaα y (Fin.cons u (fun a => slots (perms k a)))) = 0) →
        (∑ k : ι, nabla2α x (Fin.cons u1
          (Fin.cons u2 (fun a => vec4 X Y Z W (perms k a))))) = 0 := by
    intro ι _ perms hid
    have hid5 : ∀ y : M, ∀ slots : Fin 5 → TangentSpace I y,
        (∑ k : ι, (1 : Real) *
          nablaα y (fun a => slots (succPerm (perms k) a))) = 0 := by
      intro y slots
      have hslotsPerm (k : ι) :
          (fun a : Fin 5 => slots (succPerm (perms k) a)) =
            Fin.cons (slots 0) (fun a : Fin 4 => slots ((perms k a).succ)) := by
        funext a
        cases a using Fin.cases with
        | zero => rfl
        | succ a => rfl
      simp only [one_mul, hslotsPerm]
      exact hid y (slots 0) (fun a => slots a.succ)
    have h := Algebraic.deriv_linear_combination
      (I := I) h2A (fun k => succPerm (perms k)) (fun _ => (1 : Real)) hid5 U1 W2 x
    have hslotsLift (k : ι) :
        (fun a : Fin 5 => W2 (succPerm (perms k) a) x) =
          (Fin.cons u2 (fun a : Fin 4 =>
            vec4 (I := I) (M := M) (x := x) X Y Z W (perms k a)) :
              Fin 5 → TangentSpace I x) := by
      funext a
      cases a using Fin.cases with
      | zero =>
          change U2 x = u2
          exact hU2
      | succ a =>
          change V (perms k a) x = vec4 X Y Z W (perms k a)
          exact hV (perms k a)
    simpa only [one_mul, hU1, hslotsLift] using h
  have hanti1 :
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
        -nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Y X Z W))) := by
    let perms : Bool → Equiv.Perm (Fin 4) :=
      fun k => if k then Equiv.swap (0 : Fin 4) (1 : Fin 4) else Equiv.refl (Fin 4)
    have hid : ∀ y : M, ∀ u : TangentSpace I y, ∀ slots : Fin 4 → TangentSpace I y,
        (∑ k : Bool, nablaα y (Fin.cons u (fun a => slots (perms k a)))) = 0 := by
      intro y u slots
      rw [Fintype.sum_bool]
      change nablaα y (Fin.cons u (fun a =>
          slots (Equiv.swap (0 : Fin 4) (1 : Fin 4) a))) +
        nablaα y (Fin.cons u (fun a => slots a)) = 0
      rw [vec4_comp_swap01 slots, vec4_self slots]
      rw [(hSym5 y u (slots 0) (slots 1) (slots 2) (slots 3)).1]
      exact add_neg_cancel _
    have h := htransfer perms hid
    rw [Fintype.sum_bool] at h
    change nabla2α x (Fin.cons u1 (Fin.cons u2 (fun a =>
        vec4 X Y Z W (Equiv.swap (0 : Fin 4) (1 : Fin 4) a)))) +
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) = 0 at h
    rw [vec4_comp_swap01 (vec4 X Y Z W)] at h
    exact (eq_neg_iff_add_eq_zero).2 ((add_comm _ _).trans h)
  have hanti2 :
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
        -nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y W Z))) := by
    let perms : Bool → Equiv.Perm (Fin 4) :=
      fun k => if k then Equiv.swap (2 : Fin 4) (3 : Fin 4) else Equiv.refl (Fin 4)
    have hid : ∀ y : M, ∀ u : TangentSpace I y, ∀ slots : Fin 4 → TangentSpace I y,
        (∑ k : Bool, nablaα y (Fin.cons u (fun a => slots (perms k a)))) = 0 := by
      intro y u slots
      rw [Fintype.sum_bool]
      change nablaα y (Fin.cons u (fun a =>
          slots (Equiv.swap (2 : Fin 4) (3 : Fin 4) a))) +
        nablaα y (Fin.cons u (fun a => slots a)) = 0
      rw [vec4_comp_swap23 slots, vec4_self slots]
      rw [(hSym5 y u (slots 0) (slots 1) (slots 2) (slots 3)).2.1]
      exact add_neg_cancel _
    have h := htransfer perms hid
    rw [Fintype.sum_bool] at h
    change nabla2α x (Fin.cons u1 (Fin.cons u2 (fun a =>
        vec4 X Y Z W (Equiv.swap (2 : Fin 4) (3 : Fin 4) a)))) +
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) = 0 at h
    rw [vec4_comp_swap23 (vec4 X Y Z W)] at h
    exact (eq_neg_iff_add_eq_zero).2 ((add_comm _ _).trans h)
  have hbianchi :
      nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) +
        nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Y Z X W))) +
        nabla2α x (Fin.cons u1 (Fin.cons u2 (vec4 Z X Y W))) = 0 := by
    let perms : Fin 3 → Equiv.Perm (Fin 4) :=
      ![Equiv.refl (Fin 4), finCycle012, finCycle012.trans finCycle012]
    have hid : ∀ y : M, ∀ u : TangentSpace I y, ∀ slots : Fin 4 → TangentSpace I y,
        (∑ k : Fin 3, nablaα y (Fin.cons u (fun a => slots (perms k a)))) = 0 := by
      intro y u slots
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change nablaα y (Fin.cons u (fun a => slots (Equiv.refl (Fin 4) a))) +
        (nablaα y (Fin.cons u (fun a => slots (finCycle012 a))) +
          nablaα y (Fin.cons u (fun a => slots ((finCycle012.trans finCycle012) a)))) = 0
      rw [vec4_self_refl slots, vec4_comp_cycle012 slots, vec4_comp_cycle012_sq slots]
      simpa only [add_assoc] using
        (hSym5 y u (slots 0) (slots 1) (slots 2) (slots 3)).2.2
    have h := htransfer perms hid
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change nabla2α x (Fin.cons u1 (Fin.cons u2 (fun a =>
        vec4 X Y Z W (Equiv.refl (Fin 4) a)))) +
      (nabla2α x (Fin.cons u1 (Fin.cons u2 (fun a => vec4 X Y Z W (finCycle012 a)))) +
        nabla2α x (Fin.cons u1 (Fin.cons u2 (fun a =>
          vec4 X Y Z W ((finCycle012.trans finCycle012) a))))) = 0 at h
    rw [vec4_self_refl (vec4 X Y Z W), vec4_comp_cycle012 (vec4 X Y Z W),
      vec4_comp_cycle012_sq (vec4 X Y Z W)] at h
    simpa [vec4, add_assoc] using h
  exact ⟨hanti1, hanti2, hbianchi⟩



end DifferentialGeometry.Geometry.Curvature

end
