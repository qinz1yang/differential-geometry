module

public import DifferentialGeometry.Geometry.Connection.Product
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Nullity
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Geometry.Curvature.ScalarTrace
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section
open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace DifferentialGeometry.Geometry.Curvature

private def covariantField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffSection I E ∞ (TangentSpace I : M → Type _) where
  toFun := covApply (leviCivitaConnection g) X Y
  contMDiff_toFun := contMDiffOn_univ.mp (covApply_contMDiffOn
    (cov := leviCivitaConnection g) X.contMDiff (by simpa using Y.contMDiff))

variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N] in
private theorem mvfderiv_prod_fst
    (f : M → ℝ) (p : M × N) (v : TangentSpace (I.prod J) p)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p.1) :
    mvfderiv (I.prod J) (fun z : M × N => f z.1) p v = mvfderiv I f p.1 v.1 := by
  have h := mvfderiv_comp (I := I) (I' := I.prod J) (M := M) (M' := M × N)
    (f := Prod.fst) (g := f) p hf (mdifferentiableAt_fst (I := I) (I' := J))
  simp only [mfderiv_fst] at h
  exact congrArg (fun L : TangentSpace (I.prod J) p →L[ℝ] ℝ => L v) h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N] in
private theorem mvfderiv_prod_snd
    (f : N → ℝ) (p : M × N) (v : TangentSpace (I.prod J) p)
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f p.2) :
    mvfderiv (I.prod J) (fun z : M × N => f z.2) p v = mvfderiv J f p.2 v.2 := by
  have h := mvfderiv_comp (I := J) (I' := I.prod J) (M := N) (M' := M × N)
    (f := Prod.snd) (g := f) p hf (mdifferentiableAt_snd (I := I) (I' := J))
  simp only [mfderiv_snd] at h
  exact congrArg (fun L : TangentSpace (I.prod J) p →L[ℝ] ℝ => L v) h

omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
private theorem riemannSec_product
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (X Y Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (X' Y' Z' : ContMDiffSection J F ∞ (TangentSpace J : N → Type _)) (x : M × N) :
    riemannSec (leviCivitaConnection (g.prod h)) (productVectorField X X')
      (productVectorField Y Y') (productVectorField Z Z') x =
        (riemannSec (leviCivitaConnection g) X Y Z x.1, riemannSec (leviCivitaConnection h) X' Y' Z' x.2) := by
  have hc (A B : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
      (A' B' : ContMDiffSection J F ∞ (TangentSpace J : N → Type _)) :
      covApply (leviCivitaConnection (g.prod h)) (productVectorField A A')
          (productVectorField B B') =
        (productVectorField (covariantField g A B) (covariantField h A' B') :
          ∀ y, TangentSpace (I.prod J) y) := by
    funext y
    exact leviCivita_productVectorField g h A B A' B' y
  unfold riemannSec
  rw [hc Y Z Y' Z', hc X Z X' Z']
  change
    leviCivitaConnection (g.prod h)
        (productVectorField (covariantField g Y Z) (covariantField h Y' Z')) x
        (productVectorField X X' x) -
      leviCivitaConnection (g.prod h)
        (productVectorField (covariantField g X Z) (covariantField h X' Z')) x
        (productVectorField Y Y' x) -
      leviCivitaConnection (g.prod h) (productVectorField Z Z') x
        (_root_.VectorField.mlieBracket (I.prod J) (productVectorField X X')
          (productVectorField Y Y') x) = _
  rw [leviCivita_productVectorField, leviCivita_productVectorField,
    leviCivita_productVectorField_apply]
  rw [mlieBracket_productVectorField]
  rfl

theorem riemannOp_productMetric
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) (v w z : TangentSpace (I.prod J) x) :
    riemannOp (leviCivitaConnection (g.prod h)) x v w z =
      (riemannOp (leviCivitaConnection g) x.1 v.1 w.1 z.1,
        riemannOp (leviCivitaConnection h) x.2 v.2 w.2 z.2) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x.1 v.1
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x.1 w.1
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x.1 z.1
  obtain ⟨X', hX'⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) x.2 v.2
  obtain ⟨Y', hY'⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) x.2 w.2
  obtain ⟨Z', hZ'⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) x.2 z.2
  have hv : productVectorField X X' x = v := Prod.ext hX hX'
  have hw : productVectorField Y Y' x = w := Prod.ext hY hY'
  have hz : productVectorField Z Z' x = z := Prod.ext hZ hZ'
  have hp := riemannOp_apply_smooth (leviCivitaConnection (g.prod h))
    (x := x) (productVectorField X X').contMDiff
    (productVectorField Y Y').contMDiff (productVectorField Z Z').contMDiff
  rw [hv, hw, hz, riemannSec_product] at hp
  have hg := riemannOp_apply_smooth (leviCivitaConnection g) (x := x.1)
    X.contMDiff Y.contMDiff Z.contMDiff
  have hh := riemannOp_apply_smooth (leviCivitaConnection h) (x := x.2)
    X'.contMDiff Y'.contMDiff Z'.contMDiff
  rw [hX, hY, hZ] at hg
  rw [hX', hY', hZ'] at hh
  exact hp.trans (congrArg₂ Prod.mk hg.symm hh.symm)


omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
private theorem covStep_prod_add
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {r : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := F) (H := K) (I := J) (M := N)
      (n := (∞ : WithTop ℕ∞)) r)
    (C : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E × F)
      (I := I.prod J) (M := M × N) (n := (∞ : WithTop ℕ∞)) r)
    (hC : ∀ (p : M) (q : N)
      (u : Fin r → TangentSpace (I.prod J) (p, q)),
      C (p, q) u = A p (fun i => (u i).1) + B q (fun i => (u i).2))
    (x : M) (y : N)
    (u : Fin (r + 1) → TangentSpace (I.prod J) (x, y)) :
    covStep (I := I) g r A x (fun i => (u i).1) +
        covStep (I := J) h r B y (fun i => (u i).2) =
      covStep (I := I.prod J) (g.prod h) r C (x, y) u := by
  classical
  obtain ⟨X0, hX0⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (u 0).1
  choose W hW using fun q : Fin r => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (u q.succ).1
  obtain ⟨cX, hcX⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) y (u 0).2
  choose cW hcW using fun q : Fin r => ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) y (u q.succ).2
  let Xl : ContMDiffSection (I.prod J) (E × F) ∞
      (TangentSpace (I.prod J) : M × N → Type _) := productVectorField X0 cX
  let Wl : Fin r → ContMDiffSection (I.prod J) (E × F) ∞
      (TangentSpace (I.prod J) : M × N → Type _) :=
    fun q => productVectorField (W q) (cW q)
  have hXlpoint : Xl (x, y) = u 0 := by
    change (X0 x, cX y) = ((u 0).1, (u 0).2)
    rw [hX0, hcX]
    rfl
  have hWlpoint : ∀ q : Fin r, Wl q (x, y) = u q.succ := by
    intro q
    change ((W q) x, (cW q) y) = ((u q.succ).1, (u q.succ).2)
    rw [hW q, hcW q]
    rfl
  have hconsL : Fin.cons (X0 x) (fun q : Fin r => W q x) = fun i => (u i).1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hX0
    · exact hW j
  have hconsR : Fin.cons (Xl (x, y)) (fun q : Fin r => Wl q (x, y)) = u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hXlpoint
    · exact hWlpoint j
  have hconsS : Fin.cons (cX y) (fun q : Fin r => cW q y) = fun i => (u i).2 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hcX
    · exact hcW j
  have hL := covStep_eval_smooth_slots (I := I) g r A X0 W x
  have hR := covStep_eval_smooth_slots (I := J) h r B cX cW y
  have hProd := covStep_eval_smooth_slots (I := I.prod J) (g.prod h) r C Xl Wl (x, y)
  have hgoalL := congrArg (fun w => covStep (I := I) g r A x w) hconsL
  have hgoalR := congrArg (fun w => covStep (I := J) h r B y w) hconsS
  have hgoalP := congrArg
    (fun w => covStep (I := I.prod J) (g.prod h) r C (x, y) w) hconsR
  have hL' := hgoalL.symm.trans hL
  have hR' := hgoalR.symm.trans hR
  have hP' := hgoalP.symm.trans hProd
  have hFA : MDifferentiableAt (I.prod J) 𝓘(ℝ, ℝ)
      (fun p : M × N => A p.1 (fun q => W q p.1)) (x, y) :=
    ((TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (I := I) A W x).comp (x, y)
      contMDiffAt_fst).mdifferentiableAt (by simp)
  have hFB : MDifferentiableAt (I.prod J) 𝓘(ℝ, ℝ)
      (fun p : M × N => B p.2 (fun q => cW q p.2)) (x, y) :=
    ((TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (I := J) B cW y).comp (x, y)
      contMDiffAt_snd).mdifferentiableAt (by simp)
  have hderiv :
      mvfderiv (I := I.prod J) (fun p : M × N => C p (fun q => Wl q p))
          (x, y) (Xl (x, y)) =
        mvfderiv (I := I) (fun x' : M => A x' (fun q => W q x')) x (X0 x) +
          mvfderiv (I := J) (fun y' : N => B y' (fun q => cW q y')) y (cX y) := by
    have hfun : (fun p : M × N => C p (fun q => Wl q p)) =
        fun p : M × N =>
          A p.1 (fun q => W q p.1) + B p.2 (fun q => cW q p.2) := by
      funext p
      obtain ⟨x', y'⟩ := p
      rw [hC x' y' (fun q => Wl q (x', y'))]
      rfl
    rw [hfun]
    change mvfderiv (I := I.prod J)
        ((fun p : M × N => A p.1 (fun q => W q p.1)) +
          (fun p : M × N => B p.2 (fun q => cW q p.2))) (x, y) (Xl (x, y)) = _
    rw [mvfderiv_add hFA hFB]
    change (mvfderiv (I := I.prod J)
        (fun p : M × N => A p.1 (fun q => W q p.1)) (x, y)) (Xl (x, y)) +
        (mvfderiv (I := I.prod J)
          (fun p : M × N => B p.2 (fun q => cW q p.2)) (x, y)) (Xl (x, y)) = _
    rw [mvfderiv_prod_fst (I := I) (J := J) (N := N)
      (f := fun x' : M => A x' (fun q => W q x')) (p := (x, y))
      (v := Xl (x, y)) (hf := (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
        (I := I) A W x).mdifferentiableAt (by simp))]
    rw [mvfderiv_prod_snd (I := I) (J := J) (M := M)
      (f := fun y' : N => B y' (fun q => cW q y')) (p := (x, y))
      (v := Xl (x, y)) (hf := (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
        (I := J) B cW y).mdifferentiableAt (by simp))]
    rfl
  have hcorr :
      (∑ q : Fin r, A x (Function.update (fun b : Fin r => W b x) q
          (((leviCivitaConnection (I := I) g) (fun x' : M => W q x') x)
            (X0 x)))) +
        (∑ q : Fin r, B y (Function.update (fun b : Fin r => cW b y) q
          (((leviCivitaConnection (I := J) h) (fun y' : N => cW q y') y)
            (cX y)))) =
        ∑ q : Fin r, C (x, y) (Function.update (fun b : Fin r => Wl b (x, y)) q
          (((leviCivitaConnection (I := I.prod J) (g.prod h))
            (fun p : M × N => Wl q p) (x, y)) (Xl (x, y)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [hC x y (Function.update (fun b : Fin r => Wl b (x, y)) q
      (((leviCivitaConnection (I := I.prod J) (g.prod h))
        (fun p : M × N => Wl q p) (x, y)) (Xl (x, y))))]
    have hconn :
        ((leviCivitaConnection (I := I.prod J) (g.prod h))
            (fun p : M × N => Wl q p) (x, y)) (Xl (x, y)) =
          (((leviCivitaConnection (I := I) g) (fun x' : M => W q x') x)
              (X0 x),
            ((leviCivitaConnection (I := J) h) (fun y' : N => cW q y') y)
              (cX y)) := by
      change ((leviCivitaConnection (I := I.prod J) (g.prod h))
          (productVectorField (W q) (cW q)) (x, y))
          (productVectorField X0 cX (x, y)) = _
      rw [leviCivita_productVectorField_apply (I := I) (J := J) g h
        (W q) (cW q) (x, y) (productVectorField X0 cX (x, y))]
      rfl
    congr 1
    · refine congrArg (A x) (funext fun b => ?_)
      by_cases hb : b = q
      · rw [hb, Function.update_self, Function.update_self]
        exact (congrArg Prod.fst hconn).symm
      · rw [Function.update_of_ne hb, Function.update_of_ne hb]
        rfl
    · refine congrArg (B y) (funext fun b => ?_)
      by_cases hb : b = q
      · rw [hb, Function.update_self, Function.update_self]
        exact (congrArg Prod.snd hconn).symm
      · rw [Function.update_of_ne hb, Function.update_of_ne hb]
        rfl
  calc
    covStep (I := I) g r A x (fun i => (u i).1) +
        covStep (I := J) h r B y (fun i => (u i).2) =
        (mvfderiv (I := I) (fun x' : M => A x' (fun q => W q x')) x (X0 x) -
            ∑ q : Fin r, A x (Function.update (fun b : Fin r => W b x) q
              (((leviCivitaConnection (I := I) g)
                (fun x' : M => W q x') x) (X0 x)))) +
          (mvfderiv (I := J) (fun y' : N => B y' (fun q => cW q y')) y (cX y) -
            ∑ q : Fin r, B y (Function.update (fun b : Fin r => cW b y) q
              (((leviCivitaConnection (I := J) h)
                (fun y' : N => cW q y') y) (cX y)))) := by
      rw [hL', hR']
    _ = (mvfderiv (I := I) (fun x' : M => A x' (fun q => W q x')) x (X0 x) +
          mvfderiv (I := J) (fun y' : N => B y' (fun q => cW q y')) y (cX y)) -
          ((∑ q : Fin r, A x (Function.update (fun b : Fin r => W b x) q
              (((leviCivitaConnection (I := I) g)
                (fun x' : M => W q x') x) (X0 x)))) +
            ∑ q : Fin r, B y (Function.update (fun b : Fin r => cW b y) q
              (((leviCivitaConnection (I := J) h)
                (fun y' : N => cW q y') y) (cX y)))) := by
      ring
    _ = mvfderiv (I := I.prod J) (fun p : M × N => C p (fun q => Wl q p))
          (x, y) (Xl (x, y)) -
          ∑ q : Fin r, C (x, y) (Function.update (fun b : Fin r => Wl b (x, y)) q
            (((leviCivitaConnection (I := I.prod J) (g.prod h))
              (fun p : M × N => Wl q p) (x, y)) (Xl (x, y)))) := by
      rw [hderiv, hcorr]
    _ = covStep (I := I.prod J) (g.prod h) r C (x, y) u := hP'.symm


omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
theorem covStep_prod_fst
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {r : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E × F)
      (I := I.prod J) (M := M × N) (n := (∞ : WithTop ℕ∞)) r)
    (hAB : ∀ (p : M) (q : N)
      (u : Fin r → TangentSpace (I.prod J) (p, q)),
      B (p, q) u = A p (fun i => (u i).1))
    (x : M) (y : N)
    (u : Fin (r + 1) → TangentSpace (I.prod J) (x, y)) :
    covStep (I := I) g r A x (fun i => (u i).1) =
      covStep (I := I.prod J) (g.prod h) r B (x, y) u := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hh := covStep_prod_add (I := I) (J := J) (M := M) (N := N)
    (g := g) (h := h) (A := A)
    (B := (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := F) (H := K) (I := J) (M := N)
      (n := (∞ : WithTop ℕ∞)) r)) (C := B)
    (fun p q w => by
      rw [hAB p q w]
      change A p (fun i => (w i).1) = A p (fun i => (w i).1) + 0
      rw [add_zero]) x y u
  rw [covStep_zero] at hh
  change covStep (I := I) g r A x (fun i => (u i).1) + 0 =
    covStep (I := I.prod J) (g.prod h) r B (x, y) u at hh
  rw [add_zero] at hh
  exact hh

theorem ricciTensor_productMetric
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) (v w : TangentSpace (I.prod J) x) :
    ricciTensor (g.prod h) x v w =
      ricciTensor g x.1 v.1 w.1 + ricciTensor h x.2 v.2 w.2 := by
  have he : (ricciEndo (g.prod h) x v w : (E × F) →ₗ[ℝ] (E × F)) =
      LinearMap.prodMap (ricciEndo g x.1 v.1 w.1) (ricciEndo h x.2 v.2 w.2) := by
    apply LinearMap.ext
    intro u
    exact riemannOp_productMetric g h x u v w
  have ht := congrArg (LinearMap.trace ℝ (E × F)) he
  exact ht.trans (LinearMap.trace_prodMap' (ricciEndo g x.1 v.1 w.1)
    (ricciEndo h x.2 v.2 w.2))

set_option backward.isDefEq.respectTransparency false in
theorem metricRm04At_productMetric_apply
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) (v : Fin 4 → TangentSpace (I.prod J) x) :
    metricRm04At (g.prod h) x v =
      metricRm04At g x.1 (fun k => (v k).1) +
        metricRm04At h x.2 (fun k => (v k).2) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hv : v = vec4 (I := I.prod J) (x := x) (v 0) (v 1) (v 2) (v 3) := by
    ext k
    fin_cases k <;> rfl
  have hv₁ : (fun k => (v k).1) =
      vec4 (I := I) (x := x.1) (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
    ext k
    fin_cases k <;> rfl
  have hv₂ : (fun k => (v k).2) =
      vec4 (I := J) (x := x.2) (v 0).2 (v 1).2 (v 2).2 (v 3).2 := by
    ext k
    fin_cases k <;> rfl
  rw [hv₁, hv₂, hv]
  change metricRm04StandardAt (g.prod h) x (v 0) (v 1) (v 2) (v 3) =
    metricRm04StandardAt g x.1 (v 0).1 (v 1).1 (v 2).1 (v 3).1 +
      metricRm04StandardAt h x.2 (v 0).2 (v 1).2 (v 2).2 (v 3).2
  rw [eq_inner_riem, eq_inner_riem, eq_inner_riem]
  rw [riemannOp_productMetric, SmoothRiemannianMetric.prod_inner]


theorem curvCovDeriv_prod_apply
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (k : ℕ) :
    ∀ (x : M) (y : N) (u : Fin (k + 4) → TangentSpace (I.prod J) (x, y)),
      CurvatureOperator.Derivatives.curvCovDeriv (I := I.prod J) (M := M × N) (g.prod h) k (x, y) u =
        CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g k x (fun i => (u i).1) +
          CurvatureOperator.Derivatives.curvCovDeriv (I := J) (M := N) h k y (fun i => (u i).2) := by
  induction k with
  | zero =>
      intro x y u
      change metricRm04At (I := I.prod J) (g.prod h) (x, y) u =
        metricRm04At (I := I) g x (fun i => (u i).1) +
          metricRm04At (I := J) h y (fun i => (u i).2)
      exact metricRm04At_productMetric_apply (I := I) (J := J) g h (x, y) u
  | succ k ih =>
      intro x y u
      have hstep := covStep_prod_add (I := I) (J := J) (M := M) (N := N)
        (g := g) (h := h) (A := CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g k)
        (B := CurvatureOperator.Derivatives.curvCovDeriv (I := J) (M := N) h k)
        (C := CurvatureOperator.Derivatives.curvCovDeriv (I := I.prod J) (M := M × N) (g.prod h) k)
        (fun p q w => ih p q w) x y u
      rw [CurvatureOperator.Derivatives.curvCovDeriv_succ (I := I.prod J) (M := M × N) (g.prod h) k,
        CurvatureOperator.Derivatives.curvCovDeriv_succ (I := I) (M := M) g k,
        CurvatureOperator.Derivatives.curvCovDeriv_succ (I := J) (M := N) h k,
        CurvatureOperator.Derivatives.curvStep_eq_covStep (I := I.prod J) (M := M × N) (g.prod h) k,
        CurvatureOperator.Derivatives.curvStep_eq_covStep (I := I) (M := M) g k,
        CurvatureOperator.Derivatives.curvStep_eq_covStep (I := J) (M := N) h k]
      exact hstep.symm


omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
private theorem normSq0S_prod_add_ge
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (p : M × N) (s : ℕ) (hs : 0 < s)
    (T : TensorField.Tensor0SSpace s I p.1) (U : TensorField.Tensor0SSpace s J p.2)
    (T' : TensorField.Tensor0SSpace s (I.prod J) p)
    (hT : ∀ slots : Fin s → TangentSpace (I.prod J) p,
      T' slots = T (fun i => (slots i).1) + U (fun i => (slots i).2)) :
    TensorInner.FiberMetric.normSq0S g p.1 s T ≤ TensorInner.FiberMetric.normSq0S (g.prod h) p s T' := by
  classical
  obtain ⟨b₁, hb₁⟩ := exists_orthonormal_basis g p.1
  obtain ⟨b₂, hb₂⟩ := exists_orthonormal_basis h p.2
  let b : Module.Basis
      (Fin (Module.finrank ℝ (TangentSpace I p.1)) ⊕
        Fin (Module.finrank ℝ (TangentSpace J p.2))) ℝ
      (TangentSpace (I.prod J) p) := b₁.prod b₂
  have b_inl (i : Fin (Module.finrank ℝ (TangentSpace I p.1))) :
      b (Sum.inl i) = (show TangentSpace (I.prod J) p from (b₁ i, 0)) := by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inl_fst b₁ b₂ i
    · exact Module.Basis.prod_apply_inl_snd b₁ b₂ i
  have b_inr (i : Fin (Module.finrank ℝ (TangentSpace J p.2))) :
      b (Sum.inr i) = (show TangentSpace (I.prod J) p from (0, b₂ i)) := by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inr_fst b₁ b₂ i
    · exact Module.Basis.prod_apply_inr_snd b₁ b₂ i
  have hb : ∀ i j, (g.prod h).inner p (b i) (b j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rcases i with i | i
    · rcases j with j | j
      · rw [b_inl, b_inl, SmoothRiemannianMetric.prod_inner]
        change g.inner p.1 (b₁ i) (b₁ j) + h.inner p.2 0 0 = _
        rw [hb₁]
        simp
      · rw [b_inl, b_inr, SmoothRiemannianMetric.prod_inner]
        change g.inner p.1 (b₁ i) 0 + h.inner p.2 0 (b₂ j) = _
        simp
    · rcases j with j | j
      · rw [b_inr, b_inl, SmoothRiemannianMetric.prod_inner]
        change g.inner p.1 0 (b₁ j) + h.inner p.2 (b₂ i) 0 = _
        simp
      · rw [b_inr, b_inr, SmoothRiemannianMetric.prod_inner]
        change g.inner p.1 0 0 + h.inner p.2 (b₂ i) (b₂ j) = _
        rw [hb₂]
        simp
  rw [normSq0S_identity_eq_sum_sq g p.1 s b₁
      (metricInverseInBasis_identity_of_orthonormal g b₁ hb₁),
    normSq0S_identity_eq_sum_sq (g.prod h) p s b
      (metricInverseInBasis_identity_of_orthonormal (g.prod h) b hb)]
  simp only [TensorField.Coordinates.component0S_apply]
  let e : (Fin s → Fin (Module.finrank ℝ (TangentSpace I p.1))) →
      (Fin s → Fin (Module.finrank ℝ (TangentSpace I p.1)) ⊕
        Fin (Module.finrank ℝ (TangentSpace J p.2))) :=
    fun t k => Sum.inl (t k)
  have he : Function.Injective e := by
    intro a c hac
    funext k
    exact Sum.inl.inj (congrFun hac k)
  have hU0 (t : Fin s → Fin (Module.finrank ℝ (TangentSpace I p.1))) :
      U (fun k => (b (e t k)).2) = 0 := by
    have hz : (fun k => (b (e t k)).2) =
        (fun _ => (0 : TangentSpace J p.2)) := by
      funext k
      change (b (Sum.inl (t k))).2 = (0 : F)
      exact congrArg Prod.snd (b_inl (t k))
    rw [hz]
    exact U.map_coord_zero ⟨0, hs⟩ (by simp)
  have himage :
      Finset.sum (Finset.univ.image e) (fun t => (T' (fun k => b (t k))) ^ 2) =
        Finset.sum Finset.univ
          (fun t : Fin s → Fin (Module.finrank ℝ (TangentSpace I p.1)) =>
            (T (fun k => b₁ (t k))) ^ 2) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1
      rw [hT, hU0, add_zero]
      congr 1
      funext k
      exact congrArg Prod.fst (b_inl (t k))
    · intro a _ c _ hac
      exact he hac
  rw [← himage]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.subset_univ _
  · intro t _ ht
    exact sq_nonneg _

theorem curvDerivNorm_le_prod
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (k : ℕ) (x : M) (y : N) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) (M := M) k g x ≤
      CurvatureOperator.Derivatives.curvDerivNorm (I := I.prod J) (M := M × N) k (g.prod h) (x, y) := by
  unfold CurvatureOperator.Derivatives.curvDerivNorm
  apply Real.sqrt_le_sqrt
  unfold CurvatureOperator.Derivatives.curvDerivNormSq
  exact normSq0S_prod_add_ge (g := g) (h := h) (p := (x, y))
    (s := k + 4)
    (T := CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g k x)
    (U := CurvatureOperator.Derivatives.curvCovDeriv (I := J) (M := N) h k y)
    (T' := CurvatureOperator.Derivatives.curvCovDeriv (I := I.prod J) (M := M × N) (g.prod h) k (x, y))
    (by omega)
    (fun slots => curvCovDeriv_prod_apply (I := I) (J := J) g h k x y slots)


omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
theorem iterCov_prod_fst
    [CompleteSpace E] [CompleteSpace F]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {r : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E × F)
      (I := I.prod J) (M := M × N) (n := (∞ : WithTop ℕ∞)) r)
    (hAB : ∀ (p : M) (q : N)
      (u : Fin r → TangentSpace (I.prod J) (p, q)),
      B (p, q) u = A p (fun i => (u i).1)) :
    ∀ (m : ℕ) (x : M) (y : N)
      (u : Fin (r + m) → TangentSpace (I.prod J) (x, y)),
      iterCov (I := I.prod J) (M := M × N) (g.prod h) r B m (x, y) u =
        iterCov (I := I) (M := M) g r A m x (fun i => (u i).1) := by
  intro m
  induction m with
  | zero =>
      intro x y u
      exact hAB x y u
  | succ m ih =>
      intro x y u
      rw [iterCov_succ (I := I.prod J) (M := M × N) (g.prod h) r B m,
        iterCov_succ (I := I) (M := M) g r A m]
      exact (covStep_prod_fst (I := I) (J := J) (g := g) (h := h)
        (A := iterCov (I := I) (M := M) g r A m)
        (B := iterCov (I := I.prod J) (M := M × N) (g.prod h) r B m)
        (fun p q w => ih p q w) x y u).symm

omit [BoundarylessManifold J N] in
private theorem curvCovDeriv_eq_zero_of_metricRm04At_eq_zero
    (h : SmoothRiemannianMetric J N)
    (hflat : ∀ (y : N) (w : Fin 4 → TangentSpace J y), metricRm04At h y w = 0)
    (k : ℕ) :
    CurvatureOperator.Derivatives.curvCovDeriv (I := J) (M := N) h k = 0 := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  induction k with
  | zero =>
      refine DFunLike.ext _ _ (fun y => ?_)
      apply TensorField.tensor0SSpace_ext
      intro w
      exact hflat y w
  | succ k ih =>
      rw [CurvatureOperator.Derivatives.curvCovDeriv_succ (I := J) (M := N) h k, ih,
        CurvatureOperator.Derivatives.curvStep_eq_covStep (I := J) (M := N) h k, covStep_zero]

theorem curvCovDeriv_prod_fst
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hflat : ∀ (y : N) (w : Fin 4 → TangentSpace J y), metricRm04At h y w = 0)
    (k : ℕ) (x : M) (y : N)
    (u : Fin (k + 4) → TangentSpace (I.prod J) (x, y)) :
    CurvatureOperator.Derivatives.curvCovDeriv (I := I.prod J) (M := M × N) (g.prod h) k (x, y) u =
      CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g k x (fun i => (u i).1) := by
  rw [curvCovDeriv_prod_apply (I := I) (J := J) g h k x y u,
    curvCovDeriv_eq_zero_of_metricRm04At_eq_zero h hflat k]
  have hz : (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := F) (H := K) (I := J) (M := N)
      (n := (∞ : WithTop ℕ∞)) (k + 4)) y (fun i => (u i).2) = 0 := rfl
  rw [hz, add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem normSq0S_metricRm04At_productMetric_of_eq_zero
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) (hflat : metricRm04At h x.2 = 0) :
    TensorInner.FiberMetric.normSq0S (g.prod h) x 4 (metricRm04At (g.prod h) x) =
      TensorInner.FiberMetric.normSq0S g x.1 4 (metricRm04At g x.1) := by
  classical
  obtain ⟨b₁, hb₁⟩ := exists_orthonormal_basis g x.1
  obtain ⟨b₂, hb₂⟩ := exists_orthonormal_basis h x.2
  let b : Module.Basis
      (Fin (Module.finrank ℝ (TangentSpace I x.1)) ⊕
        Fin (Module.finrank ℝ (TangentSpace J x.2))) ℝ
      (TangentSpace (I.prod J) x) := b₁.prod b₂
  have b_inl (i : Fin (Module.finrank ℝ (TangentSpace I x.1))) :
      b (Sum.inl i) = (b₁ i, 0) := by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inl_fst b₁ b₂ i
    · exact Module.Basis.prod_apply_inl_snd b₁ b₂ i
  have b_inr (i : Fin (Module.finrank ℝ (TangentSpace J x.2))) :
      b (Sum.inr i) = (0, b₂ i) := by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inr_fst b₁ b₂ i
    · exact Module.Basis.prod_apply_inr_snd b₁ b₂ i
  have hb : ∀ i j, (g.prod h).inner x (b i) (b j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rcases i with i | i
    · rcases j with j | j
      · rw [b_inl, b_inl, SmoothRiemannianMetric.prod_inner]
        change g.inner x.1 (b₁ i) (b₁ j) + h.inner x.2 0 0 = _
        rw [hb₁]
        simp
      · rw [b_inl, b_inr, SmoothRiemannianMetric.prod_inner]
        change g.inner x.1 (b₁ i) 0 + h.inner x.2 0 (b₂ j) = _
        simp
    · rcases j with j | j
      · rw [b_inr, b_inl, SmoothRiemannianMetric.prod_inner]
        change g.inner x.1 0 (b₁ j) + h.inner x.2 (b₂ i) 0 = _
        simp
      · rw [b_inr, b_inr, SmoothRiemannianMetric.prod_inner]
        change g.inner x.1 0 0 + h.inner x.2 (b₂ i) (b₂ j) = _
        rw [hb₂]
        simp
  have hflat_eval (v : Fin 4 → TangentSpace J x.2) : metricRm04At h x.2 v = 0 := by
    rw [hflat]
    rfl
  rw [normSq0S_identity_eq_sum_sq (g.prod h) x 4 b
      (metricInverseInBasis_identity_of_orthonormal (g.prod h) b hb),
    normSq0S_identity_eq_sum_sq g x.1 4 b₁
      (metricInverseInBasis_identity_of_orthonormal g b₁ hb₁)]
  simp only [TensorField.Coordinates.component0S_apply, metricRm04At_productMetric_apply, hflat_eval, add_zero]
  let e : (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x.1))) →
      (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x.1)) ⊕
        Fin (Module.finrank ℝ (TangentSpace J x.2))) :=
    fun s k => Sum.inl (s k)
  have he : Function.Injective e := by
    intro s t hst
    funext k
    exact Sum.inl.inj (congrFun hst k)
  symm
  apply Fintype.sum_of_injective e he
  · intro s hs
    have hz : ∃ k j, s k = Sum.inr j := by
      by_contra hz
      have hl : ∀ k, ∃ i, s k = Sum.inl i := by
        intro k
        cases hsk : s k with
        | inl i => exact ⟨i, rfl⟩
        | inr j => exact False.elim (hz ⟨k, j, hsk⟩)
      choose u hu using hl
      exact hs ⟨u, funext (fun k => (hu k).symm)⟩
    obtain ⟨k, j, hkj⟩ := hz
    have hzero : metricRm04At g x.1 (fun a => (b (s a)).1) = 0 := by
      apply (metricRm04At g x.1).map_coord_zero k
      rw [hkj, b_inr]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · intro s
    congr 1
    congr 1
    funext k
    exact (congrArg Prod.fst (b_inl (s k))).symm

theorem normSq0S_metricRm04At_productReal
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M × ℝ) :
    TensorInner.FiberMetric.normSq0S (g.prod (euclideanMetric (E := ℝ))) x 4
        (metricRm04At (g.prod (euclideanMetric (E := ℝ))) x) =
      TensorInner.FiberMetric.normSq0S g x.1 4 (metricRm04At g x.1) := by
  exact normSq0S_metricRm04At_productMetric_of_eq_zero g
    (euclideanMetric (E := ℝ)) x
    (metricRm04At_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp) x.2)

theorem riemannOp_productReal_vertical_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (u v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x) (r : ℝ) :
    riemannOp (leviCivitaConnection (g.prod (euclideanMetric (E := ℝ)))) x u v (0, r) = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hprod := riemannOp_productMetric g (euclideanMetric (E := ℝ)) x u v
    (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) x from (0, r))
  apply hprod.trans
  apply Prod.ext
  · exact (riemannOp (leviCivitaConnection g) x.1 u.1 v.1).map_zero
  · exact riemannOp_eq_zero_of_finrank_le_one _
      (by simp : Module.finrank ℝ ℝ ≤ 1) _ _ _ _

theorem productReal_vertical_mem_curvatureOperatorImageAnnihilatorAt
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M × ℝ) (r : ℝ) :
    (0, r) ∈ curvatureOperatorImageAnnihilatorAt
      (g.prod (euclideanMetric (E := ℝ))) x
      ⟨metricRm04At (g.prod (euclideanMetric (E := ℝ))) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (g.prod (euclideanMetric (E := ℝ))) x⟩ := by
  apply (mem_curvatureOperatorImageAnnihilatorAt_iff_tensor04StandardAt_eq_zero _ _ _ _).mpr
  intro a b w
  change metricRm04StandardAt (g.prod (euclideanMetric (E := ℝ))) x a b (0, r) w = 0
  have hinner := DifferentialGeometry.eq_inner_riem
    (g.prod (euclideanMetric (E := ℝ))) x a b
      (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) x from (0, r)) w
  rw [riemannOp_productReal_vertical_eq_zero] at hinner
  simpa only [map_zero] using hinner

theorem ricciTensor_productReal_vertical_eq_zero
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M × ℝ) (r : ℝ)
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x) :
    ricciTensor (g.prod (euclideanMetric (E := ℝ))) x (0, r) w = 0 := by
  exact ricciTensor_eq_zero_of_mem_curvatureOperatorImageAnnihilatorAt _ _
    (productReal_vertical_mem_curvatureOperatorImageAnnihilatorAt g x r) w

set_option backward.isDefEq.respectTransparency false in
theorem metricScalarAt_productMetric
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) :
    metricScalarAt (g.prod h) x = metricScalarAt g x.1 + metricScalarAt h x.2 := by
  have hsharp :
      (ricciSharp (g.prod h) x).toLinearMap =
        LinearMap.prodMap (ricciSharp g x.1).toLinearMap (ricciSharp h x.2).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply LeviCivita.Koszul.eq_of_inner_eq (I := I.prod J) (g.prod h)
    intro w
    change (g.prod h).inner x (ricciSharp (g.prod h) x v) w =
      (g.prod h).inner x (ricciSharp g x.1 v.1, ricciSharp h x.2 v.2) w
    rw [inner_ricciSharp, ricciTensor_productMetric,
      ← inner_ricciSharp, ← inner_ricciSharp]
    exact (SmoothRiemannianMetric.prod_inner g h x
      (ricciSharp g x.1 v.1, ricciSharp h x.2 v.2) w).symm
  rw [metricScalar_eq_trace_ricciSharp, metricScalar_eq_trace_ricciSharp,
    metricScalar_eq_trace_ricciSharp, hsharp]
  change LinearMap.trace ℝ (E × F)
      (LinearMap.prodMap (ricciSharp g x.1).toLinearMap (ricciSharp h x.2).toLinearMap) =
    LinearMap.trace ℝ E (ricciSharp g x.1).toLinearMap +
      LinearMap.trace ℝ F (ricciSharp h x.2).toLinearMap
  exact LinearMap.trace_prodMap' _ _

theorem metricRicciAt_productMetric_apply
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M × N) (v : Fin 2 → TangentSpace (I.prod J) x) :
    metricRicciAt (g.prod h) x v =
      metricRicciAt g x.1 (fun k => (v k).1) + metricRicciAt h x.2 (fun k => (v k).2) := by
  have hv : v = (vec2 (I := I.prod J) (x := x) (v 0) (v 1) :
      Fin 2 → TangentSpace (I.prod J) x) := by
    funext i
    fin_cases i <;> rfl
  have hv₁ : (fun k => (v k).1) = vec2 (I := I) (x := x.1) (v 0).1 (v 1).1 := by
    funext i
    fin_cases i <;> rfl
  have hv₂ : (fun k => (v k).2) = vec2 (I := J) (x := x.2) (v 0).2 (v 1).2 := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rw [hv₁, hv₂,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (g := g.prod h) x (v 0) (v 1),
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (g := g) x.1 (v 0).1 (v 1).1,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (g := h) x.2 (v 0).2 (v 1).2,
    ricciTensor_productMetric]


theorem iterCov_metricRm04_prod_of_flat
    [I.Boundaryless] [J.Boundaryless]
    [CompleteSpace E] [CompleteSpace F]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hflat : ∀ (y : N) (w : Fin 4 → TangentSpace J y), metricRm04At h y w = 0) :
    ∀ (m : ℕ) (x : M × N) (v : Fin (4 + m) → TangentSpace (I.prod J) x),
      iterCov (I := I.prod J) (M := M × N) (g.prod h) 4 (metricRm04 (g.prod h)) m x v =
        iterCov (I := I) (M := M) g 4 (metricRm04 g) m x.1
          (fun i => (v i).1) := by
  intro m
  induction m with
  | zero =>
      intro x v
      change metricRm04At (I := I.prod J) (g.prod h) x v =
        metricRm04At (I := I) g x.1 (fun i => (v i).1)
      rw [metricRm04At_productMetric_apply (I := I) (J := J) g h x v,
        hflat x.2 (fun k => (v k).2), add_zero]
  | succ m ih =>
      intro x v
      rw [iterCov_succ (I := I.prod J) (M := M × N) (g.prod h) 4
          (metricRm04 (g.prod h)) m,
        iterCov_succ (I := I) (M := M) g 4 (metricRm04 g) m]
      exact (covStep_prod_fst (I := I) (J := J) (g := g) (h := h)
        (A := iterCov (I := I) (M := M) g 4 (metricRm04 g) m)
        (B := iterCov (I := I.prod J) (M := M × N) (g.prod h) 4
          (metricRm04 (g.prod h)) m)
        (fun p q w => ih (p, q) w) x.1 x.2 v).symm

theorem iterCov_metricRicci_prod_of_flat
    [CompleteSpace E] [CompleteSpace F]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hflat : ∀ (y : N) (w : Fin 2 → TangentSpace J y), metricRicciAt h y w = 0) :
    ∀ (m : ℕ) (x : M × N) (v : Fin (2 + m) → TangentSpace (I.prod J) x),
      iterCov (I := I.prod J) (M := M × N) (g.prod h) 2 (metricRicci (g.prod h)) m x v =
        iterCov (I := I) (M := M) g 2 (metricRicci g) m x.1
          (fun i => (v i).1) := by
  intro m
  induction m with
  | zero =>
      intro x v
      change metricRicciAt (I := I.prod J) (g.prod h) x v =
        metricRicciAt (I := I) g x.1 (fun i => (v i).1)
      rw [metricRicciAt_productMetric_apply (I := I) (J := J) g h x v,
        hflat x.2 (fun k => (v k).2), add_zero]
  | succ m ih =>
      intro x v
      rw [iterCov_succ (I := I.prod J) (M := M × N) (g.prod h) 2
          (metricRicci (g.prod h)) m,
        iterCov_succ (I := I) (M := M) g 2 (metricRicci g) m]
      exact (covStep_prod_fst (I := I) (J := J) (g := g) (h := h)
        (A := iterCov (I := I) (M := M) g 2 (metricRicci g) m)
        (B := iterCov (I := I.prod J) (M := M × N) (g.prod h) 2
          (metricRicci (g.prod h)) m)
        (fun p q w => ih (p, q) w) x.1 x.2 v).symm

end DifferentialGeometry.Geometry.Curvature
