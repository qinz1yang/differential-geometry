module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.Christoffel
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

section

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
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    {x : V}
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

end

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace Analysis.Parabolic.RicciLinearization.Symbol



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Differentiability

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α j l) y := by
  have hcd : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α j l)
      (extChartAt I α).target := chartInvGramOnE_contDiffOn (I := I) g α j l
  have hcd_int : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α j l)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hop : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hat : ContDiffAt ℝ ∞ (chartInvGramOnE (I := I) g α j l) y :=
    hcd_int.contDiffAt (hop.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_contDiff_of_contDiff
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) := by
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hu.fderiv_right (by rw [ENat.coe_top_add_one])
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  exact hfderiv.clm_apply contDiff_const

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_perturbation_contDiff
    (h : Variation.ChartMetricPerturbation E) (i a b : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h a b)) :=
  partialDeriv_contDiff_of_contDiff (h.contDiff a b) i

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_perturbation_differentiableAt
    (h : Variation.ChartMetricPerturbation E) (i a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h a b)) y :=
  ((partialDeriv_perturbation_contDiff h i a b).differentiable (by simp)).differentiableAt

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLinearizedChristoffelPrincipal_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j k y') y := by
  have hcd : ContDiffOn ℝ ∞
      (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j k y')
      (interior (extChartAt I α).target) :=
    (Variation.chartLinearizedChristoffelPrincipal_contDiffOn (I := I) g α h i j k).mono
      interior_subset
  have hat : ContDiffAt ℝ ∞
      (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j k y') y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_partialDeriv_perturbation_swap
    (h : Variation.ChartMetricPerturbation E) (a b p q : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h a b)) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h a b)) y := by
  classical
  have hsmooth : ContDiff ℝ ∞ (h a b) := h.contDiff a b
  have hcontDiffAt : ContDiffAt ℝ ∞ (h a b) y := hsmooth.contDiffAt
  have hsymm2 : IsSymmSndFDerivAt ℝ (h a b) y := by
    refine ContDiffAt.isSymmSndFDerivAt hcontDiffAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ (h a b)) y := by
    have hfderiv : ContDiff ℝ ∞ (fderiv ℝ (h a b)) :=
      hsmooth.fderiv_right (by rw [ENat.coe_top_add_one])
    exact (hfderiv.differentiable (by simp)).differentiableAt
  have hkey : ∀ r s : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) s (h a b)) y =
        (fderiv ℝ (fderiv ℝ (h a b)) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) r))
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) s) := by
    intro r s
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    set L : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) s)
    have hcomp_eq : (fun z : E => fderiv ℝ (h a b) z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) s)) =
        L ∘ (fderiv ℝ (h a b)) := by
      funext z; rfl
    rw [hcomp_eq, fderiv_comp y L.differentiableAt hg_diff, L.fderiv]
    rfl
  rw [hkey p q, hkey q p]
  exact hsymm2 _ _

end Differentiability

def chartRicciSecondOrderPart (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciSecondOrderPart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPart (I := I) g α h i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y) :=
  rfl

def chartRicciSecondOrderPrincipalSymbol (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciSecondOrderPrincipalSymbol_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y) :=
  rfl

def chartRicciFirstOrderRemainder (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k) y) -
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciFirstOrderRemainder_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α h i k y =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k) y) -
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y) :=
  rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedChristoffelPrincipal
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (a b j d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h a b j y') y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b)) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b)) y)) := by
  classical
  set S : Fin (Module.finrank ℝ E) → E → ℝ := fun l y' =>
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b) y' +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a) y' -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b) y' with hS
  have hS_diff : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (S l) y := by
    intro l
    have h1 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b)) y :=
      partialDeriv_perturbation_differentiableAt h a l b y
    have h2 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a)) y :=
      partialDeriv_perturbation_differentiableAt h b l a y
    have h3 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b)) y :=
      partialDeriv_perturbation_differentiableAt h l a b y
    exact (h1.add h2).sub h3
  have hG_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α j l) y :=
    fun l => chartInvGramOnE_differentiableAt_interior (I := I) g α j l hy
  have hsummand_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α j l y' * S l y') y :=
    fun l => (hG_diff l).mul (hS_diff l)
  have hrewrite : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h a b j y') =
      fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α j l y' * S l y' := by
    funext y'
    rw [Variation.chartLinearizedChristoffelPrincipal_def]
  rw [hrewrite]
  rw [Calculus.PartialDerivative.partialDeriv_const_mul (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y' * S l y')
        (DifferentiableAt.fun_sum (fun l _ => hsummand_diff l))]
  congr 1
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ
        (fun l y' => chartInvGramOnE (I := I) g α j l y' * S l y')
        (fun l _ => hsummand_diff l)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_mul (chartInvGramOnE (I := I) g α j l) (S l)
        (hG_diff l) (hS_diff l)]
  have hSderiv : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (S l) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b)) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b)) y := by
    have h1 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b)) y :=
      partialDeriv_perturbation_differentiableAt h a l b y
    have h2 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a)) y :=
      partialDeriv_perturbation_differentiableAt h b l a y
    have h3 : DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b)) y :=
      partialDeriv_perturbation_differentiableAt h l a b y
    rw [hS]
    rw [Calculus.PartialDerivative.partialDeriv_sub (E := E)
          (fun y' => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b) y' +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a) y')
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h a b)) (h1.add h2) h3]
    rw [Calculus.PartialDerivative.partialDeriv_add (E := E)
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (h l b)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (h l a)) h1 h2]
  rw [hSderiv, hS]

private noncomputable def chartMetricForm
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin (I := I) g α ((extChartAt I α).symm y)

private noncomputable def chartPerturbationForm
    (h : Variation.ChartMetricPerturbation E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
    h.toFun p q y •
      ((DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E p).smulRight
        (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E q))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartMetricForm_basis
    (g : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p q : Fin (Module.finrank ℝ E)) :
    chartMetricForm (I := I) g α y
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α
        ((extChartAt I α).symm y) p q := by
  rw [chartMetricForm, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_apply]
  simp only [Module.Basis.equivFun_self]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartPerturbationForm_basis
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (p q : Fin (Module.finrank ℝ E)) :
    chartPerturbationForm h y
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q) =
      h.toFun p q y := by
  simp only [chartPerturbationForm, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply,
    Module.Basis.equivFun_self]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartMetricForm_matrix
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricMatrix
      (chartMetricForm (I := I) g α)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) y =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α
        ((extChartAt I α).symm y) := by
  ext p q
  rw [DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricMatrix,
    Matrix.of_apply, chartMetricForm_basis]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartMetricForm_inverse
    (g : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p q : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricInverse
      (chartMetricForm (I := I) g α)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) y p q =
      chartInvGramOnE (I := I) g α p q y := by
  rw [DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricInverse,
    chartMetricForm_matrix, chartInvGramOnE_def, chartInvGramMatrix]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartPerturbationForm_deriv
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (p q r : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun z => chartPerturbationForm h z
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q)) y
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E r) =
      partialDeriv r (h.toFun p q) y := by
  have hfun : (fun z => chartPerturbationForm h z
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q)) =
      (fun z => h.toFun p q z) := by
    funext z
    exact chartPerturbationForm_basis h z p q
  rw [hfun]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartPerturbationForm_second
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (p q r s : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => chartPerturbationForm h w
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q)) z
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E r)) y
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E s) =
      partialDeriv s (partialDeriv r (h.toFun p q)) y := by
  have hfun : (fun w => chartPerturbationForm h w
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q)) =
      (fun w => h.toFun p q w) := by
    funext w
    exact chartPerturbationForm_basis h w p q
  rw [hfun]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartChristoffel_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (a b d : Fin (Module.finrank ℝ E)) :
    Variation.chartLinearizedChristoffelPrincipal (I := I) g α h a b d y =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedChristoffelPrincipal
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a b d y := by
  unfold Variation.chartLinearizedChristoffelPrincipal
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedChristoffelPrincipal
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationDeriv
  simp only [chartMetricForm_inverse, chartPerturbationForm_basis, partialDeriv]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartSecond_eq
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (p q r s : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationSecondDeriv
        (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) p q r s y =
      partialDeriv s (partialDeriv r (h.toFun p q)) y := by
  unfold DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationSecondDeriv
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationDeriv
  exact chartPerturbationForm_second h y p q r s

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartRicciSecondOrderPart_eq_abstract
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (i k : Fin (Module.finrank ℝ E)) :
    chartRicciSecondOrderPart (I := I) g α h i k y =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciSecondOrderPart
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) y i k := by
  unfold chartRicciSecondOrderPart
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciSecondOrderPart
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hk : (Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j) =
      (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedChristoffelPrincipal
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i k j) := by
    funext z
    exact chartChristoffel_eq g α h z i k j
  have hj : (Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j) =
      (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedChristoffelPrincipal
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i j j) := by
    funext z
    exact chartChristoffel_eq g α h z i j j
  rw [hk, hj]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartRicciPrincipalSymbol_eq_abstract
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (i k : Fin (Module.finrank ℝ E)) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciPrincipalSymbol
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) y i k := by
  unfold chartRicciSecondOrderPrincipalSymbol
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciPrincipalSymbol
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [chartMetricForm_inverse]
  congr 1
  rw [chartSecond_eq h y l k i j, chartSecond_eq h y i j l k,
    chartSecond_eq h y i k l j, chartSecond_eq h y l j i k]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartRicciFirstOrderRemainder_eq_abstract
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (y : E)
    (i k : Fin (Module.finrank ℝ E)) :
    chartRicciFirstOrderRemainder (I := I) g α h i k y =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciFirstOrderRemainder
        (chartMetricForm (I := I) g α) (chartPerturbationForm h)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) y i k := by
  unfold chartRicciFirstOrderRemainder
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciFirstOrderRemainder
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationDeriv
  have hinv : ∀ p q : Fin (Module.finrank ℝ E),
      (fun z => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricInverse
        (chartMetricForm (I := I) g α)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) z p q) =
      (fun z => chartInvGramOnE (I := I) g α p q z) := by
    intro p q
    funext z
    exact chartMetricForm_inverse g α z p q
  simp only [hinv, chartPerturbationForm_basis, partialDeriv]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_eq_principalSymbol_add_remainder
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α h i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y +
        chartRicciFirstOrderRemainder (I := I) g α h i k y := by
  let G := chartMetricForm (I := I) g α
  let H := chartPerturbationForm h
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hGinv : ∀ p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun z => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricInverse
          G b z p q) y := by
    intro p q
    have hfun : (fun z => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricInverse
        G b z p q) = (fun z => chartInvGramOnE (I := I) g α p q z) := by
      funext z
      exact chartMetricForm_inverse g α z p q
    rw [hfun]
    exact chartInvGramOnE_differentiableAt_interior (I := I) g α p q hy
  have hD : ∀ p q r : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun z => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationDeriv
          H b p q z (b r)) y := by
    intro p q r
    have hfun : (fun z => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationDeriv
        H b p q z (b r)) = (fun z => partialDeriv r (h.toFun p q) z) := by
      funext z
      exact chartPerturbationForm_deriv h z p q r
    rw [hfun]
    exact partialDeriv_perturbation_differentiableAt h r p q y
  have hsecond : ∀ p q r s : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationSecondDeriv
          H b p q r s y =
        DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedMetricPerturbationSecondDeriv
          H b p q s r y := by
    intro p q r s
    rw [chartSecond_eq h y p q r s, chartSecond_eq h y p q s r]
    exact partialDeriv_partialDeriv_perturbation_swap h p q s r y
  have hmain :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.secondOrderPart_eq_principalSymbol_add_remainder
      (G := G) (h := H) (b := b)
      hGinv hD hsecond
  have hcomp := congrFun (congrFun hmain i) k
  rw [← chartRicciSecondOrderPart_eq_abstract g α h y i k] at hcomp
  change chartRicciSecondOrderPart (I := I) g α h i k y =
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciPrincipalSymbol
        G H b y i k +
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.linearizedRicciFirstOrderRemainder
        G H b y i k at hcomp
  rw [← chartRicciPrincipalSymbol_eq_abstract g α h y i k,
    ← chartRicciFirstOrderRemainder_eq_abstract g α h y i k] at hcomp
  exact hcomp

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_eq_principalSymbol_add_remainder_of_mem_source
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (chartAt H α).source) :
    chartRicciSecondOrderPart (I := I) g α h i k (extChartAt I α x) =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k (extChartAt I α x) +
        chartRicciFirstOrderRemainder (I := I) g α h i k (extChartAt I α x) := by
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  have hx_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  exact chartRicciSecondOrderPart_eq_principalSymbol_add_remainder (I := I) g α h i k hx_int

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_eq_first_order_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α h i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (((1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k) y +
            ((1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y +
            ((1 / 2 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y) := by
  classical
  rw [chartRicciFirstOrderRemainder_def]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciSecondOrderPart_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPart (I := I) g α
      (0 : Variation.ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciSecondOrderPart_def]
  have hzero : ∀ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : Variation.ChartMetricPerturbation E) i k j y') y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : Variation.ChartMetricPerturbation E) i j j y') y = 0 := by
    intro j
    have hik : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
        (0 : Variation.ChartMetricPerturbation E) i k j y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_zero]
    have hij : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
        (0 : Variation.ChartMetricPerturbation E) i j j y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_zero]
    rw [hik, hij, Calculus.PartialDerivative.partialDeriv_const, Calculus.PartialDerivative.partialDeriv_const, sub_zero]
  rw [Finset.sum_congr rfl (fun j _ => hzero j), Finset.sum_const_zero]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α (h₁ + h₂) i k y =
      chartRicciSecondOrderPart (I := I) g α h₁ i k y +
        chartRicciSecondOrderPart (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciSecondOrderPart_def, chartRicciSecondOrderPart_def,
    chartRicciSecondOrderPart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hadd_ik : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) i k j y')
        y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y') y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y') y := by
    have heq : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
          (h₁ + h₂) i k j y') =
        fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y' +
          Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y' := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_add]
    rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E)
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y')
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₁ i k j hy)
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₂ i k j hy)]
  have hadd_ij : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) i j j y')
        y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y') y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y') y := by
    have heq : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
          (h₁ + h₂) i j j y') =
        fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y' +
          Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y' := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_add]
    rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E)
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y')
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₁ i j j hy)
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₂ i j j hy)]
  rw [hadd_ik, hadd_ij]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α (c • h) i k y =
      c • chartRicciSecondOrderPart (I := I) g α h i k y := by
  classical
  rw [chartRicciSecondOrderPart_def, chartRicciSecondOrderPart_def, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hsmul_ik : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α (c • h) i k j y')
        y =
      c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y := by
    have heq : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
          (c • h) i k j y') =
        fun y' => c • Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j y' := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_smul]
    rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i k j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h i k j hy),
      smul_eq_mul]
  have hsmul_ij : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α (c • h) i j j y')
        y =
      c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y := by
    have heq : (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α
          (c • h) i j j y') =
        fun y' => c • Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j y' := by
      funext y'; rw [Variation.chartLinearizedChristoffelPrincipal_smul]
    rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c
          (fun y' => Variation.chartLinearizedChristoffelPrincipal (I := I) g α h i j j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h i j j hy),
      smul_eq_mul]
  rw [hsmul_ik, hsmul_ij]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciSecondOrderPrincipalSymbol_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α
      (0 : Variation.ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def]
  have hiter : ∀ p q a b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((0 : Variation.ChartMetricPerturbation E) a b)) y = 0 := by
    intro p q a b
    have hinner : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((0 : Variation.ChartMetricPerturbation E) a b) =
        fun _ : E => (0 : ℝ) := by
      funext y'
      have hconst : ((0 : Variation.ChartMetricPerturbation E) a b) = fun _ : E => (0 : ℝ) := rfl
      rw [hconst, Calculus.PartialDerivative.partialDeriv_const]
    rw [hinner, Calculus.PartialDerivative.partialDeriv_const]
  have hzero : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            ((0 : Variation.ChartMetricPerturbation E) l k)) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
            ((0 : Variation.ChartMetricPerturbation E) i j)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
            ((0 : Variation.ChartMetricPerturbation E) i k)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            ((0 : Variation.ChartMetricPerturbation E) l j)) y) = 0 := by
    intro j l
    rw [hiter j i l k, hiter k l i j, hiter j l i k, hiter k i l j]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero j l))]
  rw [Finset.sum_const_zero, Finset.sum_const_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_partialDeriv_add
    (h₁ h₂ : Variation.ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b)) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₁ a b)) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₂ a b)) y := by
  have hinner : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b) =
      fun y' => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₁ a b) y' +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₂ a b) y' := by
    funext y'
    have heq : ((h₁ + h₂) a b) = fun y'' => h₁ a b y'' + h₂ a b y'' := rfl
    rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ a b) (h₂ a b)
          (h₁.differentiableAt a b y') (h₂.differentiableAt a b y')]
  rw [hinner, Calculus.PartialDerivative.partialDeriv_add (E := E)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₁ a b)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h₂ a b))
        (partialDeriv_perturbation_differentiableAt h₁ q a b y)
        (partialDeriv_perturbation_differentiableAt h₂ q a b y)]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_partialDeriv_smul
    (c : ℝ) (h : Variation.ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((c • h) a b)) y =
      c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h a b)) y := by
  have hinner : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q ((c • h) a b) =
      fun y' => c • DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h a b) y' := by
    funext y'
    have heq : ((c • h) a b) = fun y'' => c • h a b y'' := rfl
    rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h a b) (h.differentiableAt a b y')]
  rw [hinner, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h a b))
        (partialDeriv_perturbation_differentiableAt h q a b y), smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciSecondOrderPrincipalSymbol_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α (h₁ + h₂) i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h₁ i k y +
        chartRicciSecondOrderPrincipalSymbol (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def,
    chartRicciSecondOrderPrincipalSymbol_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_partialDeriv_add h₁ h₂ j i l k y,
    partialDeriv_partialDeriv_add h₁ h₂ k l i j y,
    partialDeriv_partialDeriv_add h₁ h₂ j l i k y,
    partialDeriv_partialDeriv_add h₁ h₂ k i l j y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciSecondOrderPrincipalSymbol_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α (c • h) i k y =
      c • chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def,
    smul_eq_mul]
  have hsummand : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l k)) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i j)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i k)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l j)) y) =
      c * (chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y)) := by
    intro j l
    rw [partialDeriv_partialDeriv_smul c h j i l k y,
      partialDeriv_partialDeriv_smul c h k l i j y,
      partialDeriv_partialDeriv_smul c h j l i k y,
      partialDeriv_partialDeriv_smul c h k i l j y]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hsummand j l))]
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        c * (chartInvGramOnE (I := I) g α j l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y))) =
      c * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α j l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y) :=
    fun j => by rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciFirstOrderRemainder_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α
      (0 : Variation.ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciFirstOrderRemainder_def]
  have hzero1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((0 : Variation.ChartMetricPerturbation E) l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k ((0 : Variation.ChartMetricPerturbation E) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((0 : Variation.ChartMetricPerturbation E) i k) y) = 0 := by
    intro j l
    have e1 : ((0 : Variation.ChartMetricPerturbation E) l k) = fun _ : E => (0 : ℝ) := rfl
    have e2 : ((0 : Variation.ChartMetricPerturbation E) l i) = fun _ : E => (0 : ℝ) := rfl
    have e3 : ((0 : Variation.ChartMetricPerturbation E) i k) = fun _ : E => (0 : ℝ) := rfl
    rw [e1, e2, e3]
    simp only [Calculus.PartialDerivative.partialDeriv_const]
    ring
  have hzero2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((0 : Variation.ChartMetricPerturbation E) l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((0 : Variation.ChartMetricPerturbation E) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((0 : Variation.ChartMetricPerturbation E) i j) y) = 0 := by
    intro j l
    have e1 : ((0 : Variation.ChartMetricPerturbation E) l j) = fun _ : E => (0 : ℝ) := rfl
    have e2 : ((0 : Variation.ChartMetricPerturbation E) l i) = fun _ : E => (0 : ℝ) := rfl
    have e3 : ((0 : Variation.ChartMetricPerturbation E) i j) = fun _ : E => (0 : ℝ) := rfl
    rw [e1, e2, e3]
    simp only [Calculus.PartialDerivative.partialDeriv_const]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero1 j l))]
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero2 j l))]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α (h₁ + h₂) i k y =
      chartRicciFirstOrderRemainder (I := I) g α h₁ i k y +
        chartRicciFirstOrderRemainder (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciFirstOrderRemainder_def, chartRicciFirstOrderRemainder_def,
    chartRicciFirstOrderRemainder_def]
  have hsummand1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k ((h₁ + h₂) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i k) y) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₁ l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h₁ l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₁ i k) y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₂ l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h₂ l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₂ i k) y) := by
    intro j l
    have ea : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l k) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₁ l k) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₂ l k) y := by
      have heq : ((h₁ + h₂) l k) = fun y'' => h₁ l k y'' + h₂ l k y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ l k) (h₂ l k)
            (h₁.differentiableAt l k y) (h₂.differentiableAt l k y)]
    have eb : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k ((h₁ + h₂) l i) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h₁ l i) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h₂ l i) y := by
      have heq : ((h₁ + h₂) l i) = fun y'' => h₁ l i y'' + h₂ l i y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ l i) (h₂ l i)
            (h₁.differentiableAt l i y) (h₂.differentiableAt l i y)]
    have ec : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i k) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₁ i k) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₂ i k) y := by
      have heq : ((h₁ + h₂) i k) = fun y'' => h₁ i k y'' + h₂ i k y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ i k) (h₂ i k)
            (h₁.differentiableAt i k y) (h₂.differentiableAt i k y)]
    rw [ea, eb, ec]
    ring
  have hsummand2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((h₁ + h₂) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i j) y) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₁ l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₁ l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₁ i j) y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₂ l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₂ l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₂ i j) y) := by
    intro j l
    have ea : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l j) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₁ l j) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₂ l j) y := by
      have heq : ((h₁ + h₂) l j) = fun y'' => h₁ l j y'' + h₂ l j y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ l j) (h₂ l j)
            (h₁.differentiableAt l j y) (h₂.differentiableAt l j y)]
    have eb : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((h₁ + h₂) l i) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₁ l i) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₂ l i) y := by
      have heq : ((h₁ + h₂) l i) = fun y'' => h₁ l i y'' + h₂ l i y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ l i) (h₂ l i)
            (h₁.differentiableAt l i y) (h₂.differentiableAt l i y)]
    have ec : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i j) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₁ i j) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₂ i j) y := by
      have heq : ((h₁ + h₂) i j) = fun y'' => h₁ i j y'' + h₂ i j y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E) (h₁ i j) (h₂ i j)
            (h₁.differentiableAt i j y) (h₂.differentiableAt i j y)]
    rw [ea, eb, ec]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand1 j l)),
    Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand2 j l))]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib),
    Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α (c • h) i k y =
      c • chartRicciFirstOrderRemainder (I := I) g α h i k y := by
  classical
  rw [chartRicciFirstOrderRemainder_def, chartRicciFirstOrderRemainder_def, smul_eq_mul]
  have hsummand1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k ((c • h) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i k) y) =
      c * (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k) y)) := by
    intro j l
    have ea : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l k) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k) y := by
      have heq : ((c • h) l k) = fun y'' => c • h l k y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h l k) (h.differentiableAt l k y),
        smul_eq_mul]
    have eb : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k ((c • h) l i) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i) y := by
      have heq : ((c • h) l i) = fun y'' => c • h l i y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h l i) (h.differentiableAt l i y),
        smul_eq_mul]
    have ec : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i k) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k) y := by
      have heq : ((c • h) i k) = fun y'' => c • h i k y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h i k) (h.differentiableAt i k y),
        smul_eq_mul]
    rw [ea, eb, ec]
    ring
  have hsummand2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((c • h) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i j) y) =
      c * (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y)) := by
    intro j l
    have ea : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l j) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y := by
      have heq : ((c • h) l j) = fun y'' => c • h l j y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h l j) (h.differentiableAt l j y),
        smul_eq_mul]
    have eb : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((c • h) l i) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y := by
      have heq : ((c • h) l i) = fun y'' => c • h l i y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h l i) (h.differentiableAt l i y),
        smul_eq_mul]
    have ec : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i j) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y := by
      have heq : ((c • h) i j) = fun y'' => c • h i j y'' := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c (h i j) (h.differentiableAt i j y),
        smul_eq_mul]
    rw [ea, eb, ec]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand1 j l)),
    Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand2 j l))]
  rw [Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ c).symm),
    Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ c).symm),
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPrincipalSymbol_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : Variation.ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h k i y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def]
  congr 1
  have hsplit : ∀ p q : Fin (Module.finrank ℝ E),
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y) +
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y) -
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y) -
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y) := by
    intro p q
    have hinner : ∀ j : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y) +
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y) -
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y) -
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y) := by
      intro j
      rw [show (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α j l y *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y +
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
            (∑ l : Fin (Module.finrank ℝ E),
              (chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l q)) y +
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p j)) y -
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h p q)) y -
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h l j)) y)) from
        Finset.sum_congr rfl (fun l _ => by ring)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ => hinner j)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit i k, hsplit k i]
  have hA : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l i)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [chartInvGramOnE_symm (I := I) g α l j y, h.symm_fun j i,
      partialDeriv_partialDeriv_perturbation_swap h i j l k y]
  have hB : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h k j)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l k)) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [chartInvGramOnE_symm (I := I) g α l j y, h.symm_fun k l,
      partialDeriv_partialDeriv_perturbation_swap h l k i j y]
  have hC : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h k i)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i k)) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [h.symm_fun k i]
  have hD : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h l j)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [partialDeriv_partialDeriv_perturbation_swap h l j i k y]
  rw [hA, hB, hC, hD]
  ring


end Analysis.Parabolic.RicciLinearization.Symbol
end DifferentialGeometry
