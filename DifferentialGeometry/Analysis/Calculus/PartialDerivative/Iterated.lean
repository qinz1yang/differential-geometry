module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ProductDifferenceBounds
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Linear

public section

noncomputable section

open Set
open scoped Topology BigOperators ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem norm_iteratedFDerivWithin_fderivWithin_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (v : E) (N : ℕ) {y : E} (hy : y ∈ s) :
    ‖iteratedFDerivWithin ℝ N (fun z => fderivWithin ℝ u s z v) s y‖ ≤
      ‖v‖ * ‖iteratedFDerivWithin ℝ (N + 1) u s y‖ := by
  have hf : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ u s) s y :=
    (hu.fderivWithin hs.uniqueDiffOn (by rw [ENat.coe_top_add_one])).contDiffWithinAt hy
  have h := norm_iteratedFDerivWithin_clm_apply_const
    (f := fderivWithin ℝ u s) (c := v) (s := s) (x := y)
    (N := ∞) (n := N) hf hs.uniqueDiffOn hy (by exact_mod_cast le_top)
  rwa [norm_iteratedFDerivWithin_fderivWithin hs.uniqueDiffOn hy] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem partialDeriv_eq_iteratedFDeriv_one
    (u : E → ℝ) (i : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y =
      iteratedFDeriv ℝ 1 u y ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i] := by
  rw [iteratedFDeriv_one_apply]
  rfl

theorem partialDeriv_partialDeriv_eq_iteratedFDeriv_two
    (u : E → ℝ) {y : E} (hu : ContDiffAt ℝ ∞ u y)
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j u) y =
      iteratedFDeriv ℝ 2 u y
        ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j] := by
  have hfderiv_diff : DifferentiableAt ℝ (fun z : E => fderiv ℝ u z) y := by
    have hderiv := hu.fderiv_right (m := ∞) le_rfl
    exact hderiv.differentiableAt (by simp)
  have hj : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j u =
      fun z : E => fderiv ℝ u z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
    funext z
    rfl
  rw [show DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j u) y =
      fderiv ℝ (fun z : E => fderiv ℝ u z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) y
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) from by rw [hj]; rfl]
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfderiv_diff (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

lemma partialDeriv_contDiffOn_of_isOpen
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) s := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ u) s :=
    hu.fderiv_of_isOpen hs (by rw [ENat.coe_top_add_one])
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  exact hfderiv.clm_apply contDiffOn_const

lemma partialDeriv_sub_eqOn
    {u v : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s)
    (i : Fin (Module.finrank ℝ E)) :
    EqOn (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u z - DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i v z)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun z => u z - v z)) s := by
  intro y hy
  have hdu : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ v y :=
    (hv.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  simp only [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv]
  have hfd : fderiv ℝ (fun z => u z - v z) y = fderiv ℝ u y - fderiv ℝ v y := by
    have hfun : (fun z => u z - v z) = u - v := by
      funext z
      rfl
    rw [hfun]
    exact fderiv_sub (𝕜 := ℝ) hdu hdv
  rw [hfd, sub_apply]

lemma partialDeriv_eqOn_fderivWithin_apply
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (i : Fin (Module.finrank ℝ E)) :
    EqOn (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u)
      (fun y => fderivWithin ℝ u s y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s := by
  intro y hy
  simp only [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, fderivWithin_of_isOpen hs hy]

theorem partialDeriv_partialDeriv_partialDeriv_eq_iteratedFDeriv_three
    (u : E → ℝ) {y : E} (hu : ContDiffAt ℝ ∞ u y)
    (n m l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) n (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u)) y =
      iteratedFDeriv ℝ 3 u y
        ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l] := by
  obtain ⟨t, ht_nhds, hut⟩ := hu.contDiffOn (m := 3)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3) (by simp)
  obtain ⟨s, hst, hs_open, hys⟩ := mem_nhds_iff.mp ht_nhds
  have hu_s : ContDiffOn ℝ 3 u s := hut.mono hst
  have hpartial_at : ContDiffAt ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u) y := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    exact (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hfderiv_s : ContDiffOn ℝ 2 (fderivWithin ℝ u s) s :=
    hu_s.fderivWithin hs_open.uniqueDiffOn (by norm_num)
  calc
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) n (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u)) y =
        iteratedFDeriv ℝ 2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u) y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] :=
      partialDeriv_partialDeriv_eq_iteratedFDeriv_two
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u) hpartial_at n m
    _ = iteratedFDerivWithin ℝ 2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l u) s y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] := by
      rw [iteratedFDerivWithin_of_isOpen 2 hs_open hys]
    _ = iteratedFDerivWithin ℝ 2
          (fun z => fderivWithin ℝ u s z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)) s y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] := by
      rw [iteratedFDerivWithin_congr
        (partialDeriv_eqOn_fderivWithin_apply hs_open l) hys 2]
    _ = iteratedFDerivWithin ℝ 2 (fderivWithin ℝ u s) s y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) := by
      exact iteratedFDerivWithin_clm_apply_const_apply hs_open.uniqueDiffOn hfderiv_s
        (by norm_num) hys
    _ = iteratedFDerivWithin ℝ 3 u s y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l] := by
      have htuple :
          (![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l] : Fin 3 → E) =
            Fin.snoc (![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] : Fin 2 → E)
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) := by
        funext i
        fin_cases i <;> rfl
      symm
      rw [htuple]
      simpa only [Fin.init_snoc, Fin.snoc_last] using
        iteratedFDerivWithin_succ_apply_right (𝕜 := ℝ) (f := u)
        hs_open.uniqueDiffOn hys
          (Fin.snoc (![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] : Fin 2 → E)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))
    _ = iteratedFDeriv ℝ 3 u y
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) n, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l] := by
      rw [iteratedFDerivWithin_of_isOpen 3 hs_open hys]

theorem norm_iteratedFDerivWithin_partialDeriv_le
    {u : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) (i : Fin (Module.finrank ℝ E))
    (N : ℕ) {y : E} (hy : y ∈ s) :
    ‖iteratedFDerivWithin ℝ N (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) s y‖ ≤
      ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * ‖iteratedFDerivWithin ℝ (N + 1) u s y‖ := by
  rw [iteratedFDerivWithin_congr (partialDeriv_eqOn_fderivWithin_apply hs i) hy N]
  exact norm_iteratedFDerivWithin_fderivWithin_apply_le hs hu
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) N hy

theorem iteratedFDerivSeminorm_partialDeriv_le
    {u : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) (i : Fin (Module.finrank ℝ E))
    (N : ℕ) {y : E} (hy : y ∈ s) :
    iteratedFDerivSeminorm N (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) s y ≤
      ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * iteratedFDerivSeminorm (N + 1) u s y := by
  classical
  have hstep :
      iteratedFDerivSeminorm N (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) s y ≤
        ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ *
          ∑ l ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ (l + 1) u s y‖ := by
    unfold iteratedFDerivSeminorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    exact norm_iteratedFDerivWithin_partialDeriv_le hs hu i l hy
  refine hstep.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold iteratedFDerivSeminorm
  have himg :
      ∑ l ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ (l + 1) u s y‖ =
        ∑ m ∈ (Finset.range (N + 1)).image (· + 1),
          ‖iteratedFDerivWithin ℝ m u s y‖ := by
    rw [Finset.sum_image (g := (· + 1))
      (f := fun m => ‖iteratedFDerivWithin ℝ m u s y‖)
      (by intro a _ b _ hab; simpa using hab)]
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨l, hl, rfl⟩ := hm
  rw [Finset.mem_range] at hl ⊢
  omega

end Calculus
end Analysis
end DifferentialGeometry

end
section Mixed

set_option autoImplicit false

open scoped Topology ContDiff

namespace DifferentialGeometry

section ModelMixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem model_spatial_fderiv_eq
    (F : ℝ -> E -> ℝ)
    (hF : ContDiff ℝ 2 (fun p : ℝ × E => F p.1 p.2))
    (s : ℝ) (x V : E) :
    (fderiv ℝ (F s) x) V =
      (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (s, x)) (0, V) := by
  let G : ℝ × E -> ℝ := fun p => F p.1 p.2
  let L : E -> ℝ × E := fun y => (s, y)
  have hG : DifferentiableAt ℝ G (s, x) :=
    hF.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) (s, x)
  have hL : DifferentiableAt ℝ L x := by
    fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := G) hG hL
  have hLderiv : (fderiv ℝ L x) V = (0, V) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change (fderiv ℝ (G ∘ L) x) V = (fderiv ℝ G (s, x)) (0, V)
  rw [hcomp]
  change (fderiv ℝ G (s, x)) ((fderiv ℝ L x) V) =
    (fderiv ℝ G (s, x)) (0, V)
  rw [hLderiv]

private theorem model_spatial_fderiv_eq_of_contDiffAt
    (F : ℝ -> E -> ℝ)
    {s : ℝ} {x V : E}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (s, x)) :
    (fderiv ℝ (F s) x) V =
      (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (s, x)) (0, V) := by
  let G : ℝ × E -> ℝ := fun p => F p.1 p.2
  let L : E -> ℝ × E := fun y => (s, y)
  have hG : DifferentiableAt ℝ G (s, x) :=
    hF.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hL : DifferentiableAt ℝ L x := by
    fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := G) hG hL
  have hLderiv : (fderiv ℝ L x) V = (0, V) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change (fderiv ℝ (G ∘ L) x) V = (fderiv ℝ G (s, x)) (0, V)
  rw [hcomp]
  change (fderiv ℝ G (s, x)) ((fderiv ℝ L x) V) =
    (fderiv ℝ G (s, x)) (0, V)
  rw [hLderiv]

private theorem model_hasDerivAt_fixed_snd
    (A : ℝ × E -> ℝ) (t : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (t, x)) :
    HasDerivAt (fun s : ℝ => A (s, x))
      ((fderiv ℝ A (t, x)) (1, 0)) t := by
  let L : ℝ -> ℝ × E := fun s => (s, x)
  have hL : DifferentiableAt ℝ L t := by
    fun_prop
  have hcomp := (hA.hasFDerivAt.comp t hL.hasFDerivAt).hasDerivAt
  have hLderiv : (fderiv ℝ L t) 1 = (1, 0) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change HasDerivAt (A ∘ L)
    ((fderiv ℝ A (t, x)) ((fderiv ℝ L t) 1)) t at hcomp
  rw [hLderiv] at hcomp
  exact hcomp

theorem modelLine_fst_hasDerivAt
    {A : ℝ × ℝ -> ℝ} {s t : ℝ}
    (hA : DifferentiableAt ℝ A (s, t)) :
    HasDerivAt (fun σ : ℝ => A (σ, t))
      ((fderiv ℝ A (s, t)) ((1 : ℝ), 0)) s := by
  let L : ℝ -> ℝ × ℝ := fun σ => (σ, t)
  have hL : DifferentiableAt ℝ L s := by
    fun_prop
  have hcomp := (hA.hasFDerivAt.comp s hL.hasFDerivAt).hasDerivAt
  have hLderiv : (fderiv ℝ L s) 1 = ((1 : ℝ), 0) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change HasDerivAt (A ∘ L)
    ((fderiv ℝ A (s, t)) ((fderiv ℝ L s) 1)) s at hcomp
  rw [hLderiv] at hcomp
  exact hcomp

theorem modelLine_snd_hasDerivAt
    {A : ℝ × ℝ -> ℝ} {s t : ℝ}
    (hA : DifferentiableAt ℝ A (s, t)) :
    HasDerivAt (fun τ : ℝ => A (s, τ))
      ((fderiv ℝ A (s, t)) (0, (1 : ℝ))) t := by
  let L : ℝ -> ℝ × ℝ := fun τ => (s, τ)
  have hL : DifferentiableAt ℝ L t := by
    fun_prop
  have hcomp := (hA.hasFDerivAt.comp t hL.hasFDerivAt).hasDerivAt
  have hLderiv : (fderiv ℝ L t) 1 = (0, (1 : ℝ)) := by
    rw [DifferentiableAt.fderiv_prodMk]
    · simp
    · fun_prop
    · fun_prop
  change HasDerivAt (A ∘ L)
    ((fderiv ℝ A (s, t)) ((fderiv ℝ L t) 1)) t at hcomp
  rw [hLderiv] at hcomp
  exact hcomp

theorem fixedBaseFDerivTimeDerivativeAt_of_contDiff
    (F : ℝ -> E -> ℝ)
    (hF : ContDiff ℝ 2 (fun p : ℝ × E => F p.1 p.2))
    (t : ℝ) (x V : E) :
    HasDerivAt
      (fun s : ℝ => (fderiv ℝ (F s) x) V)
      ((fderiv ℝ
        (fun y : E =>
          (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (t, y)) (1, 0))
        x) V)
      t := by
  let G : ℝ × E -> ℝ := fun p => F p.1 p.2
  let A : ℝ × E -> ℝ := fun p => (fderiv ℝ G p) (0, V)
  let B : ℝ × E -> ℝ := fun p => (fderiv ℝ G p) (1, 0)
  have hAcont : ContDiff ℝ 1 A := by
    have hDA := hF.contDiff_fderiv_apply (m := (1 : WithTop ℕ∞)) (by norm_num)
    exact hDA.comp (contDiff_id.prodMk contDiff_const)
  have hA : DifferentiableAt ℝ A (t, x) :=
    (ContDiff.differentiable hAcont (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) (t, x)
  have h0 := model_hasDerivAt_fixed_snd (E := E) A t x hA
  have hswap :
      (fderiv ℝ A (t, x)) (1, 0) =
        (fderiv ℝ (fun y : E => B (t, y)) x) V := by
    have hlie := VectorField.fderiv_apply_lieBracket
      (𝕜 := ℝ) (E := ℝ × E) (F := ℝ)
      (f := G)
      (V := fun _ : ℝ × E => (1, 0))
      (W := fun _ : ℝ × E => (0, V))
      (x := (t, x))
      hF.contDiffAt
      (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
      (by fun_prop)
      (by fun_prop)
    have hlie' :
        (fderiv ℝ A (t, x)) (1, 0) =
          (fderiv ℝ B (t, x)) (0, V) := by
      unfold A B
      simp [VectorField.lieBracket] at hlie
      linarith
    rw [hlie']
    symm
    have hBcont : ContDiff ℝ 1 B := by
      have hDB := hF.contDiff_fderiv_apply (m := (1 : WithTop ℕ∞)) (by norm_num)
      exact hDB.comp (contDiff_id.prodMk contDiff_const)
    have hBdiff : DifferentiableAt ℝ B (t, x) :=
      (ContDiff.differentiable hBcont (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) (t, x)
    let L : E -> ℝ × E := fun y => (t, y)
    have hL : DifferentiableAt ℝ L x := by
      fun_prop
    have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := B) hBdiff hL
    have hLderiv : (fderiv ℝ L x) V = (0, V) := by
      rw [DifferentiableAt.fderiv_prodMk]
      · simp
      · fun_prop
      · fun_prop
    change (fderiv ℝ (B ∘ L) x) V = (fderiv ℝ B (t, x)) (0, V)
    rw [hcomp]
    change (fderiv ℝ B (t, x)) ((fderiv ℝ L x) V) =
      (fderiv ℝ B (t, x)) (0, V)
    rw [hLderiv]
  refine (h0.congr_deriv hswap).congr_of_eventuallyEq ?_
  filter_upwards with s
  exact model_spatial_fderiv_eq (E := E) F hF s x V

theorem fixedBaseFDerivTimeDerivativeAt_of_contDiffAt
    (F : ℝ -> E -> ℝ)
    {t : ℝ} {x V : E}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (t, x)) :
    HasDerivAt
      (fun s : ℝ => (fderiv ℝ (F s) x) V)
      ((fderiv ℝ
        (fun y : E =>
          (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (t, y)) (1, 0))
        x) V)
      t := by
  let G : ℝ × E -> ℝ := fun p => F p.1 p.2
  let A : ℝ × E -> ℝ := fun p => (fderiv ℝ G p) (0, V)
  let B : ℝ × E -> ℝ := fun p => (fderiv ℝ G p) (1, 0)
  have hAcont : ContDiffAt ℝ 1 A (t, x) := by
    have hDA : ContDiffAt ℝ 1 (fderiv ℝ G) (t, x) :=
      hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
    exact hDA.clm_apply contDiffAt_const
  have hA : DifferentiableAt ℝ A (t, x) :=
    hAcont.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have h0 := model_hasDerivAt_fixed_snd (E := E) A t x hA
  have hswap :
      (fderiv ℝ A (t, x)) (1, 0) =
        (fderiv ℝ (fun y : E => B (t, y)) x) V := by
    have hlie := VectorField.fderiv_apply_lieBracket
      (𝕜 := ℝ) (E := ℝ × E) (F := ℝ)
      (f := G)
      (V := fun _ : ℝ × E => (1, 0))
      (W := fun _ : ℝ × E => (0, V))
      (x := (t, x))
      hF
      (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
      (by fun_prop)
      (by fun_prop)
    have hlie' :
        (fderiv ℝ A (t, x)) (1, 0) =
          (fderiv ℝ B (t, x)) (0, V) := by
      unfold A B
      simp [VectorField.lieBracket] at hlie
      linarith
    rw [hlie']
    symm
    have hBcont : ContDiffAt ℝ 1 B (t, x) := by
      have hDB : ContDiffAt ℝ 1 (fderiv ℝ G) (t, x) :=
        hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
      exact hDB.clm_apply contDiffAt_const
    have hBdiff : DifferentiableAt ℝ B (t, x) :=
      hBcont.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    let L : E -> ℝ × E := fun y => (t, y)
    have hL : DifferentiableAt ℝ L x := by
      fun_prop
    have hcomp := fderiv_comp (𝕜 := ℝ) (x := x) (f := L) (g := B) hBdiff hL
    have hLderiv : (fderiv ℝ L x) V = (0, V) := by
      rw [DifferentiableAt.fderiv_prodMk]
      · simp
      · fun_prop
      · fun_prop
    change (fderiv ℝ (B ∘ L) x) V = (fderiv ℝ B (t, x)) (0, V)
    rw [hcomp]
    change (fderiv ℝ B (t, x)) ((fderiv ℝ L x) V) =
      (fderiv ℝ B (t, x)) (0, V)
    rw [hLderiv]
  refine (h0.congr_deriv hswap).congr_of_eventuallyEq ?_
  have h_event :
      ∀ᶠ s in 𝓝 t,
        ContDiffAt ℝ 2 (fun p : ℝ × E => F p.1 p.2) (s, x) :=
    by
      have hmap : ContinuousAt (fun s : ℝ => (s, x)) t := by
        fun_prop
      exact hmap.eventually
        (hF.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞))
  filter_upwards [h_event] with s hs
  exact model_spatial_fderiv_eq_of_contDiffAt (E := E) F hs

theorem fixedBaseFDerivTimeDerivativeWithinAt_of_contDiff
    (F : ℝ -> E -> ℝ)
    (hF : ContDiff ℝ 2 (fun p : ℝ × E => F p.1 p.2))
    {timeSet : Set ℝ} {t : ℝ}
    (x V : E) :
    HasDerivWithinAt
      (fun s : ℝ => (fderiv ℝ (F s) x) V)
      ((fderiv ℝ
        (fun y : E =>
          (fderiv ℝ (fun p : ℝ × E => F p.1 p.2) (t, y)) (1, 0))
        x) V)
      timeSet
      t :=
  (fixedBaseFDerivTimeDerivativeAt_of_contDiff (E := E) F hF t x V).hasDerivWithinAt

theorem fderiv_fst_fderiv_snd_eq_fderiv_snd_fderiv_fst
    {φ : ℝ × ℝ -> ℝ} {s t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (s, t)) :
    (fderiv ℝ (fun p : ℝ × ℝ => (fderiv ℝ φ p) (0, (1 : ℝ))) (s, t))
        ((1 : ℝ), 0) =
      (fderiv ℝ (fun p : ℝ × ℝ => (fderiv ℝ φ p) ((1 : ℝ), 0)) (s, t))
        (0, (1 : ℝ)) := by
  have hlie := VectorField.fderiv_apply_lieBracket
    (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
    (f := φ)
    (V := fun _ : ℝ × ℝ => ((1 : ℝ), 0))
    (W := fun _ : ℝ × ℝ => (0, (1 : ℝ)))
    (x := (s, t))
    hφ
    (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
    (by fun_prop)
    (by fun_prop)
  simp [VectorField.lieBracket] at hlie
  linarith

theorem fderiv_fst_fderiv_snd_fderiv_snd_eq_fderiv_snd_fderiv_fst_fderiv_snd
    {φ : ℝ × ℝ -> ℝ} {s t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ (s, t)) :
    (fderiv ℝ
        (fun p : ℝ × ℝ =>
          (fderiv ℝ (fun q : ℝ × ℝ => (fderiv ℝ φ q) (0, (1 : ℝ))) p)
            (0, (1 : ℝ))) (s, t))
        ((1 : ℝ), 0) =
      (fderiv ℝ
        (fun p : ℝ × ℝ =>
          (fderiv ℝ (fun q : ℝ × ℝ => (fderiv ℝ φ q) (0, (1 : ℝ))) p)
            ((1 : ℝ), 0)) (s, t))
        (0, (1 : ℝ)) := by
  have hD : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (fderiv ℝ φ q) (0, (1 : ℝ)))
      (s, t) := by
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ φ) (s, t) :=
      hφ.fderiv_right (m := (2 : WithTop ℕ∞)) (by norm_num)
    exact hfd.clm_apply contDiffAt_const
  exact fderiv_fst_fderiv_snd_eq_fderiv_snd_fderiv_fst
    (φ := fun q : ℝ × ℝ => (fderiv ℝ φ q) (0, (1 : ℝ))) (s := s) (t := t) hD

end ModelMixed

end DifferentialGeometry
end Mixed
section CoordinateFactorization

open RealInnerProductSpace InnerProductSpace Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus.PartialDerivative

noncomputable section

variable {m : ℕ}

theorem coord_expand (v : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, (v i) • (EuclideanSpace.basisFun (Fin m) ℝ i) = v := by
  calc ∑ i : Fin m, (v i) • (EuclideanSpace.basisFun (Fin m) ℝ i)
      = ∑ i : Fin m, ((EuclideanSpace.basisFun (Fin m) ℝ).repr v i) •
          (EuclideanSpace.basisFun (Fin m) ℝ i) :=
        Finset.sum_congr rfl (fun i _ => by rw [EuclideanSpace.basisFun_repr])
    _ = v := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v

theorem fderiv_apply_eq_zero_of_off_partial
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {k : Fin m}
    (hzero : ∀ z ∈ U, ∀ j : Fin m, j ≠ k →
      fderiv ℝ g z (EuclideanSpace.basisFun (Fin m) ℝ j) = 0)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U)
    {v : EuclideanSpace ℝ (Fin m)} (hvk : v k = 0) :
    fderiv ℝ g y v = 0 := by
  conv_lhs => rw [← coord_expand v]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_mul]
  by_cases hik : i = k
  · subst hik; rw [hvk]; ring
  · rw [hzero y hy i hik]; ring

theorem hasDerivAt_affine (x v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
    have heq : (fun s : ℝ => s • v) = ⇑(ContinuousLinearMap.toSpanSingleton ℝ v) := by
      funext s; rw [ContinuousLinearMap.toSpanSingleton_apply]
    rw [heq]
    have h : HasDerivAt (⇑(ContinuousLinearMap.toSpanSingleton ℝ v))
        ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) t :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasDerivAt
    rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  exact h1.const_add x

end

end DifferentialGeometry.Analysis.Calculus.PartialDerivative


variable {m : ℕ}

theorem eq_of_forall_fderiv_basis_ne_eq_zero
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hUopen : IsOpen U) (hUconv : Convex ℝ U) (hdiff : DifferentiableOn ℝ g U)
    {k : Fin m}
    (hzero : ∀ z ∈ U, ∀ j : Fin m, j ≠ k →
      fderiv ℝ g z (EuclideanSpace.basisFun (Fin m) ℝ j) = 0)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) (hy : y ∈ U) (hk : x k = y k) :
    g x = g y := by
  have hvk : (y - x) k = 0 := by
    have h1 : (y - x) k = y k - x k := rfl
    rw [h1, hk, sub_self]
  have hseg : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → x + t • (y - x) ∈ U := by
    intro t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hcomb]
    exact hUconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hdiffφ : DifferentiableOn ℝ (g ∘ fun s : ℝ => x + s • (y - x)) (Set.Icc (0:ℝ) 1) := by
    have hLdiff : Differentiable ℝ (fun s : ℝ => x + s • (y - x)) :=
      fun t => (DifferentialGeometry.Analysis.Calculus.PartialDerivative.hasDerivAt_affine x (y - x) t).differentiableAt
    have hL : DifferentiableOn ℝ (fun s : ℝ => x + s • (y - x)) (Set.Icc (0:ℝ) 1) :=
      hLdiff.differentiableOn.mono (Set.subset_univ _)
    exact hdiff.comp hL (fun t ht => hseg t ht)
  have hderiv0 : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      fderivWithin ℝ (g ∘ fun s : ℝ => x + s • (y - x)) (Set.Icc (0:ℝ) 1) t = 0 := by
    intro t ht
    have hmem : x + t • (y - x) ∈ U := hseg t ht
    have hgAt : DifferentiableAt ℝ g (x + t • (y - x)) :=
      hdiff.differentiableAt (hUopen.mem_nhds hmem)
    have hφAt : DifferentiableAt ℝ (g ∘ fun s : ℝ => x + s • (y - x)) t :=
      hgAt.comp t (DifferentialGeometry.Analysis.Calculus.PartialDerivative.hasDerivAt_affine x (y - x) t).differentiableAt
    have hudi : UniqueDiffWithinAt ℝ (Set.Icc (0:ℝ) 1) t :=
      uniqueDiffOn_Icc (by norm_num) t ht
    rw [hφAt.fderivWithin hudi, ← toSpanSingleton_deriv]
    have hder : HasDerivAt (g ∘ fun s : ℝ => x + s • (y - x))
        (fderiv ℝ g (x + t • (y - x)) (y - x)) t :=
      hgAt.hasFDerivAt.comp_hasDerivAt t (DifferentialGeometry.Analysis.Calculus.PartialDerivative.hasDerivAt_affine x (y - x) t)
    have hc : fderiv ℝ g (x + t • (y - x)) (y - x) = 0 :=
      DifferentialGeometry.Analysis.Calculus.PartialDerivative.fderiv_apply_eq_zero_of_off_partial hzero hmem hvk
    rw [hc] at hder
    rw [hder.deriv]
    simp
  have hconst := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero hdiffφ hderiv0
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : (g ∘ fun s : ℝ => x + s • (y - x)) 0 = g x := by
    simp only [Function.comp_apply, zero_smul, add_zero]
  have h1y : (g ∘ fun s : ℝ => x + s • (y - x)) 1 = g y := by
    have hxy : x + (1:ℝ) • (y - x) = y := by module
    simp only [Function.comp_apply, hxy]
  rw [h0, h1y] at hconst
  exact hconst

namespace DifferentialGeometry.Analysis.Calculus.PartialDerivative

variable {m : ℕ}

end DifferentialGeometry.Analysis.Calculus.PartialDerivative
end CoordinateFactorization
section PartialDerivative

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem partialSnd_contMDiffOn {s : Set ℝ} (hs : UniqueMDiffOn 𝓘(ℝ, ℝ) s)
    (N : ℕ) (f : M → ℝ → ℝ)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ((N : WithTop ℕ∞) + 1)
      (fun p : M × ℝ => f p.1 p.2) (Set.univ ×ˢ s)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (N : WithTop ℕ∞)
      (fun p : M × ℝ => derivWithin (fun u => f p.1 u) s p.2)
      (Set.univ ×ˢ s) := by
  have hrw : (fun p : M × ℝ => derivWithin (fun u => f p.1 u) s p.2) =
      fun p : M × ℝ =>
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => f p.1 u) s p.2) (1 : ℝ) := by
    funext p
    rw [mfderivWithin_eq_fderivWithin]
    exact (fderivWithin_derivWithin (𝕜 := ℝ) (f := fun u => f p.1 u)
      (s := s) (x := p.2)).symm
  rw [hrw]
  intro p₀ hp₀
  have hf' : ContMDiffWithinAt ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      ((N : WithTop ℕ∞) + 1)
      (Function.uncurry (fun (p : M × ℝ) (u : ℝ) => f p.1 u))
      (((Set.univ : Set M) ×ˢ s) ×ˢ s) (p₀, p₀.2) := by
    have harg : ContMDiffWithinAt ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        ((N : WithTop ℕ∞) + 1)
        (fun q : (M × ℝ) × ℝ => (q.1.1, q.2))
        (((Set.univ : Set M) ×ˢ s) ×ˢ s) (p₀, p₀.2) :=
      (contMDiffWithinAt_fst.fst).prodMk contMDiffWithinAt_snd
    have hmaps : Set.MapsTo (fun q : (M × ℝ) × ℝ => (q.1.1, q.2))
        (((Set.univ : Set M) ×ˢ s) ×ˢ s) ((Set.univ : Set M) ×ˢ s) :=
      fun q hq => ⟨Set.mem_univ _, hq.2⟩
    exact (hf (p₀.1, p₀.2) ⟨Set.mem_univ _, hp₀.2⟩).comp (p₀, p₀.2) harg hmaps
  have h_apply :=
    ContMDiffWithinAt.mfderivWithin_apply
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (f := fun (p : M × ℝ) (u : ℝ) => f p.1 u)
      (g := fun p : M × ℝ => p.2) (g₁ := fun p : M × ℝ => p)
      (g₂ := fun _ : M × ℝ => (1 : ℝ))
      (t := (Set.univ : Set M) ×ˢ s)
      (u := s)
      (v := (Set.univ : Set M) ×ˢ s)
      (x₀ := p₀) (n := (N : WithTop ℕ∞) + 1) (m := (N : WithTop ℕ∞))
      hf'
      contMDiffWithinAt_snd contMDiffWithinAt_id contMDiffWithinAt_const le_rfl
      (Set.mapsTo_id _) hp₀
      (fun q hq => hq.2) hs
  rw [inTangentCoordinates_model_space
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (f := fun p : M × ℝ => p.2)
    (g := fun p : M × ℝ => f p.1 p.2)
    (ϕ := fun p : M × ℝ =>
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun u => f p.1 u) s p.2))
    (x₀ := p₀)] at h_apply
  exact h_apply

end DifferentialGeometry

end
end PartialDerivative
