module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Basic
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.Tensor0SPartialEval
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def SectionSmooth (s : ℕ) (T : Π b : M, Tensor0SSpace s I b) : Prop :=
  letI _h_top : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x)) :=
    tensor0SBundleTopology s
  ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
    (fun b : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
      (E := fun x : M => Tensor0SSpace s I x) b (T b))

def VecSmooth (Y : Π b : M, TangentSpace I b) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
    (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Y b))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma curry_symm_cons (s : ℕ) {b : M}
    (Φ : TangentSpace I b →L[ℝ] Tensor0SSpace s I b)
    (v : TangentSpace I b) (m : Fin s → TangentSpace I b) :
    (show ContinuousMultilinearMap ℝ
        (fun _ : Fin (s + 1) => TangentSpace I b) ℝ from
      (tensor0SCurry (I := I) (M := M) s b).symm Φ)
        (Fin.cons v m) =
      (show ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ from Φ v) m := by
  classical
  set P : Tensor0SSpace (s + 1) I b :=
    (tensor0SCurry (I := I) (M := M) s b).symm Φ
  have hroundtrip : tensor0SCurry (I := I) (M := M) s b P = Φ :=
    (tensor0SCurry (I := I) (M := M) s b).apply_symm_apply Φ
  have hev := TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := P) (v0 := v) (vs := m)
  have hcur : (show ContinuousMultilinearMap ℝ
        (fun _ : Fin s => TangentSpace I b) ℝ from
      tensor0SCurry (I := I) (M := M) s b P v) m =
      (show ContinuousMultilinearMap ℝ
          (fun _ : Fin (s + 1) => TangentSpace I b) ℝ from P)
        (Fin.cons v m) := hev.symm
  rw [hroundtrip] at hcur
  exact hcur.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma cmlm_cons_eq_curry (s : ℕ) {x : M}
    (T : Π b : M, Tensor0SSpace (s + 1) I b) (v0 : TangentSpace I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (T x) (Fin.cons v0 m) =
      Tensor0SSpace.eval (curriedSection I M T x v0) m := by
  calc
    Tensor0SSpace.eval (T x) (Fin.cons v0 m) = (T x) (Fin.cons v0 m) :=
      Tensor0SSpace.eval_eq _ _
    _ = (tensor0SCurry (I := I) (M := M) s x (T x) v0) m :=
      (TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := T x) (v0 := v0) (vs := m)).symm
    _ = Tensor0SSpace.eval (curriedSection I M T x v0) m :=
      (Tensor0SSpace.eval_eq _ _).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_eval
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    ∀ (s : ℕ) (T : Π b : M, Tensor0SSpace s I b)
      (V : Fin s → Π b : M, TangentSpace I b)
      (X : Π b : M, TangentSpace I b)
      (_hT : SectionSmooth (I := I) s T)
      (_hV : ∀ a : Fin s, VecSmooth (I := I) (V a))
      (_hX : VecSmooth (I := I) X)
      (x : M),
      Tensor0SSpace.eval (tensor0SCovariantDerivative I M s cov T x (X x))
        (fun a : Fin s => V a x) =
      mvfderiv (I := I)
          (fun p : M => Tensor0SSpace.eval (T p) (fun a : Fin s => V a p)) x (X x) -
        ∑ a : Fin s,
          Tensor0SSpace.eval (T x)
            (Function.update (fun b : Fin s => V b x) a
              ((cov (V a) x) (X x))) := by
  intro s T V X hT hV hX x
  rw [tensor0SCovariantDerivative_eq_multilinear]
  exact CovariantDerivative.multilinear_apply (I := I) (M := M) (F := E)
    (V := TangentSpace I) cov s (T := T) (Y := V) (x := x)
    (hT := hT.contMDiffAt.mdifferentiableAt (by simp))
    (hY := fun i : Fin s => (hV i).contMDiffAt.mdifferentiableAt (by simp))
    (X := X x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem nabla0SFun_eq_tensor0SCovariantDerivative
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
        (leviCivitaConnection (I := I) g) X α x =
      Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
        (fun y : M => α y) x (X x) := by
  classical
  apply ContinuousMultilinearMap.ext
  intro m
  choose V hVx using fun a : Fin s =>
    ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞)) (F := E)
      (V := (TangentSpace I : M → Type _)) x (m a)
  have hmV : (fun a : Fin s => V a x) = m := funext hVx
  rw [← hmV]
  have hn := nabla0SFun_eval_smooth_slots
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (s := s) (leviCivitaConnection (I := I) g) X V α x
  have hn_eval :
      Tensor0SSpace.eval (nabla0SFun (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) s (leviCivitaConnection (I := I) g) X α x)
          (fun a : Fin s => V a x) =
        (mvfderiv (I := I)
            (fun p : M => Tensor0SSpace.eval (α p)
              (fun a : Fin s => V a p)) x) (X x) -
          ∑ a : Fin s, Tensor0SSpace.eval (α x)
            (Function.update (fun b : Fin s => V b x) a
              ((leviCivitaConnection (I := I) g (fun p : M => V a p) x) (X x))) := by
    calc
      Tensor0SSpace.eval (nabla0SFun (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) s (leviCivitaConnection (I := I) g) X α x)
          (fun a : Fin s => V a x) =
        (nabla0SFun (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) s (leviCivitaConnection (I := I) g) X α x)
            (fun a : Fin s => V a x) := Tensor0SSpace.eval_eq _ _
      _ = (mvfderiv (I := I)
            (fun p : M => (α p) (fun a : Fin s => V a p)) x) (X x) -
          ∑ a : Fin s, (α x)
            (Function.update (fun b : Fin s => V b x) a
              ((leviCivitaConnection (I := I) g (fun p : M => V a p) x) (X x))) := hn
      _ = _ := by
        rw [show (fun p : M => (α p) (fun a : Fin s => V a p)) =
            (fun p : M => Tensor0SSpace.eval (α p)
              (fun a : Fin s => V a p)) from by
          funext p
          exact (Tensor0SSpace.eval_eq _ _).symm]
        congr 1
  have ha := tensor0SCovariantDerivative_eval
    (I := I) (M := M) (leviCivitaConnection (I := I) g) s
    (fun y : M => α y) (fun a => (V a : Π b : M, TangentSpace I b)) X
    α.contMDiff (fun a => (V a).contMDiff) X.contMDiff x
  calc
    (nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
        (leviCivitaConnection (I := I) g) X α x) (fun a : Fin s => V a x) =
      Tensor0SSpace.eval (nabla0SFun (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) s (leviCivitaConnection (I := I) g) X α x)
          (fun a : Fin s => V a x) := (Tensor0SSpace.eval_eq _ _).symm
    _ = _ := hn_eval
    _ = Tensor0SSpace.eval
        (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
          (fun y : M => α y) x (X x)) (fun a : Fin s => V a x) := ha.symm
    _ = _ := Tensor0SSpace.eval_eq _ _

end Connection
end Geometry
end DifferentialGeometry

end
