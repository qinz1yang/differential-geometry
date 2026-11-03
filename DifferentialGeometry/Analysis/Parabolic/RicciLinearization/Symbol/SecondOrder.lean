module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

noncomputable def linearizedMetricMatrix
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (y : V) : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  Matrix.of fun p q => G y (b p) (b q)

noncomputable def linearizedMetricInverse
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (y : V) : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  (linearizedMetricMatrix G b y)⁻¹

noncomputable def linearizedMetricPerturbationDeriv
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (p q : Fin (Module.finrank ℝ V)) : V → V →L[ℝ] ℝ :=
  fun y => fderiv ℝ (fun z => h z (b p) (b q)) y

noncomputable def linearizedMetricPerturbationSecondDeriv
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (p q r s : Fin (Module.finrank ℝ V)) (x : V) : ℝ :=
  fderiv ℝ (fun y => linearizedMetricPerturbationDeriv h b p q y (b r)) x (b s)

noncomputable def linearizedChristoffelPrincipal
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (a b₀ d : Fin (Module.finrank ℝ V)) : V → ℝ :=
  fun y =>
    (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ V),
      linearizedMetricInverse G b y d l *
        (linearizedMetricPerturbationDeriv h b l b₀ y (b a) +
         linearizedMetricPerturbationDeriv h b l a y (b b₀) -
         linearizedMetricPerturbationDeriv h b a b₀ y (b l))

noncomputable def linearizedRicciSecondOrderPart
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (x : V) : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ :=
  fun i k =>
    ∑ j : Fin (Module.finrank ℝ V),
      (fderiv ℝ (linearizedChristoffelPrincipal G h b i k j) x (b j) -
       fderiv ℝ (linearizedChristoffelPrincipal G h b i j j) x (b k))

noncomputable def linearizedRicciPrincipalSymbol
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (x : V) : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ :=
  fun i k =>
    (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ V), ∑ l : Fin (Module.finrank ℝ V),
      linearizedMetricInverse G b x j l *
        (linearizedMetricPerturbationSecondDeriv h b l k i j x +
         linearizedMetricPerturbationSecondDeriv h b i j l k x -
         linearizedMetricPerturbationSecondDeriv h b i k l j x -
         linearizedMetricPerturbationSecondDeriv h b l j i k x)

noncomputable def linearizedRicciFirstOrderRemainder
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (x : V) : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ :=
  fun i k =>
    (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ V), ∑ l : Fin (Module.finrank ℝ V),
      fderiv ℝ (fun y => linearizedMetricInverse G b y j l) x (b j) *
        (linearizedMetricPerturbationDeriv h b l k x (b i) +
         linearizedMetricPerturbationDeriv h b l i x (b k) -
         linearizedMetricPerturbationDeriv h b i k x (b l)) -
    (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ V), ∑ l : Fin (Module.finrank ℝ V),
      fderiv ℝ (fun y => linearizedMetricInverse G b y j l) x (b k) *
        (linearizedMetricPerturbationDeriv h b l j x (b i) +
         linearizedMetricPerturbationDeriv h b l i x (b j) -
         linearizedMetricPerturbationDeriv h b i j x (b l))

omit [FiniteDimensional ℝ V] in
private lemma fderiv_christoffel_apply
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) {x : V}
    (hGinv : ∀ p q : Fin (Module.finrank ℝ V),
      DifferentiableAt ℝ (fun y => linearizedMetricInverse G b y p q) x)
    (hD : ∀ p q r : Fin (Module.finrank ℝ V),
      DifferentiableAt ℝ
        (fun y => linearizedMetricPerturbationDeriv h b p q y (b r)) x)
    (a b₀ d e : Fin (Module.finrank ℝ V)) :
    fderiv ℝ (linearizedChristoffelPrincipal G h b a b₀ d) x (b e) =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ V),
        (fderiv ℝ (fun y => linearizedMetricInverse G b y d l) x (b e) *
            (linearizedMetricPerturbationDeriv h b l b₀ x (b a) +
             linearizedMetricPerturbationDeriv h b l a x (b b₀) -
             linearizedMetricPerturbationDeriv h b a b₀ x (b l)) +
          linearizedMetricInverse G b x d l *
            (linearizedMetricPerturbationSecondDeriv h b l b₀ a e x +
             linearizedMetricPerturbationSecondDeriv h b l a b₀ e x -
             linearizedMetricPerturbationSecondDeriv h b a b₀ l e x)) := by
  classical
  let A : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → V → ℝ := fun p q y =>
    linearizedMetricInverse G b y p q
  let D : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → V → ℝ := fun p q r y =>
    linearizedMetricPerturbationDeriv h b p q y (b r)
  let B : Fin (Module.finrank ℝ V) → V → ℝ := fun l y =>
    D l b₀ a y + D l a b₀ y - D a b₀ l y
  have hA : ∀ p q, DifferentiableAt ℝ (A p q) x := hGinv
  have hB : ∀ l, DifferentiableAt ℝ (B l) x := by
    intro l
    exact ((hD l b₀ a).add (hD l a b₀)).sub (hD a b₀ l)
  have hsummand : ∀ l : Fin (Module.finrank ℝ V),
      DifferentiableAt ℝ (fun y => A d l y * B l y) x :=
    fun l => (hA d l).mul (hB l)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ l : Fin (Module.finrank ℝ V), A d l y * B l y) x := by
    exact DifferentiableAt.fun_sum (fun l _ => hsummand l)
  have hmain := fderiv_const_mul hsum (1 / 2 : ℝ)
  have hsumderiv :
      fderiv ℝ (fun y => ∑ l : Fin (Module.finrank ℝ V), A d l y * B l y) x =
        ∑ l : Fin (Module.finrank ℝ V), fderiv ℝ (fun y => A d l y * B l y) x :=
    fderiv_fun_sum (fun l _ => hsummand l)
  have hprod : ∀ l : Fin (Module.finrank ℝ V),
      fderiv ℝ (fun y => A d l y * B l y) x (b e) =
        fderiv ℝ (A d l) x (b e) * B l x +
          A d l x * fderiv ℝ (B l) x (b e) := by
    intro l
    rw [fderiv_fun_mul (hA d l) (hB l)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hBderiv : ∀ l : Fin (Module.finrank ℝ V),
      fderiv ℝ (B l) x (b e) =
        linearizedMetricPerturbationSecondDeriv h b l b₀ a e x +
          linearizedMetricPerturbationSecondDeriv h b l a b₀ e x -
          linearizedMetricPerturbationSecondDeriv h b a b₀ l e x := by
    intro l
    have hsub :
        (fun y => D l b₀ a y + D l a b₀ y - D a b₀ l y) =
          (fun y => D l b₀ a y + D l a b₀ y) - D a b₀ l := by
      funext y
      rfl
    have hsumfun : (fun y => D l b₀ a y + D l a b₀ y) =
        (fun y => D l b₀ a y) + fun y => D l a b₀ y := by
      funext y
      rfl
    change fderiv ℝ (fun y => D l b₀ a y + D l a b₀ y - D a b₀ l y) x (b e) = _
    rw [hsub, hsumfun, fderiv_sub ((hD l b₀ a).add (hD l a b₀)) (hD a b₀ l),
      fderiv_add (hD l b₀ a) (hD l a b₀), sub_apply, add_apply]
    rfl
  calc
    fderiv ℝ (linearizedChristoffelPrincipal G h b a b₀ d) x (b e) =
        fderiv ℝ (fun y => (1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ V), A d l y * B l y) x (b e) := by
      congr 2
    _ = (1 / 2 : ℝ) *
        fderiv ℝ (fun y => ∑ l : Fin (Module.finrank ℝ V), A d l y * B l y) x (b e) := by
      rw [hmain]
      rfl
    _ = (1 / 2 : ℝ) *
        ∑ l : Fin (Module.finrank ℝ V), fderiv ℝ (fun y => A d l y * B l y) x (b e) := by
      rw [hsumderiv, sum_apply]
    _ = (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ V),
        (fderiv ℝ (fun y => linearizedMetricInverse G b y d l) x (b e) *
            (linearizedMetricPerturbationDeriv h b l b₀ x (b a) +
             linearizedMetricPerturbationDeriv h b l a x (b b₀) -
             linearizedMetricPerturbationDeriv h b a b₀ x (b l)) +
          linearizedMetricInverse G b x d l *
            (linearizedMetricPerturbationSecondDeriv h b l b₀ a e x +
             linearizedMetricPerturbationSecondDeriv h b l a b₀ e x -
             linearizedMetricPerturbationSecondDeriv h b a b₀ l e x)) := by
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hprod l, hBderiv l]

omit [FiniteDimensional ℝ V] in
theorem secondOrderPart_eq_principalSymbol_add_remainder
    (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) {U : Set V} (_hU : IsOpen U)
    {x : V} (_hx : x ∈ U)
    (hGinv : ∀ p q : Fin (Module.finrank ℝ V),
      DifferentiableAt ℝ (fun y => linearizedMetricInverse G b y p q) x)
    (hD : ∀ p q r : Fin (Module.finrank ℝ V),
      DifferentiableAt ℝ
        (fun y => linearizedMetricPerturbationDeriv h b p q y (b r)) x)
    (hsecond : ∀ p q r s : Fin (Module.finrank ℝ V),
      linearizedMetricPerturbationSecondDeriv h b p q r s x =
        linearizedMetricPerturbationSecondDeriv h b p q s r x) :
    linearizedRicciSecondOrderPart G h b x =
      linearizedRicciPrincipalSymbol G h b x +
        linearizedRicciFirstOrderRemainder G h b x := by
  funext i k
  change linearizedRicciSecondOrderPart G h b x i k =
    linearizedRicciPrincipalSymbol G h b x i k +
      linearizedRicciFirstOrderRemainder G h b x i k
  simp only [linearizedRicciSecondOrderPart, linearizedRicciPrincipalSymbol,
    linearizedRicciFirstOrderRemainder]
  simp only [fderiv_christoffel_apply G h b hGinv hD]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [hsecond l i k j]
  ring


end DifferentialGeometry.Analysis.Parabolic.RicciLinearization

end
