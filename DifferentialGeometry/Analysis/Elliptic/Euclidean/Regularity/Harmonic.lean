module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.LaplaceCoefficient
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.HarmonicMinimizer

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private def laplaceCoeff (Ω : Set E) : DeGiorgi.EllipticCoeff d Ω where
  a := fun _ => 1
  lam := 1
  Λ := 1
  measurable_comp := fun _ _ => measurable_const
  hlam := zero_lt_one
  hΛ := le_rfl
  coercive := Filter.Eventually.of_forall fun _ v => by
    rw [one_mul, DeGiorgi.matMulE_one, real_inner_self_eq_norm_sq]
  coercive_inv := Filter.Eventually.of_forall fun _ v => by
    rw [inv_one, one_mul, inv_one, DeGiorgi.matMulE_one, real_inner_self_eq_norm_sq]

private def laplaceForm :
    NirenbergEuclidean.SmoothEllipticBilinearForm d (Set.univ : Set E) where
  a := fun _ => 1
  c := fun _ => 0
  symm := by
    intro _ i j
    simp only [Matrix.one_apply, eq_comm]
  smooth_a := fun _ _ => contDiff_const
  smooth_c := contDiff_const
  lam := 1
  capLam := 1
  ellipticity_pos := zero_lt_one
  ellipticity_le_upper := le_rfl
  coercive := fun _ _ v => by
    rw [one_mul, DeGiorgi.matMulE_one, real_inner_self_eq_norm_sq]

private theorem isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    DeGiorgi.IsSolution (laplaceCoeff Ω) u := by
  apply DeGiorgi.isHomogeneousWeakSolution_isSolution
  refine ⟨hu.memW1p, ?_⟩
  apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ (laplaceCoeff Ω)
    (fun _ => 0) (by intros; simp) (by intros; simp) 0 (by intros; simp) hu
  intro φ hφ
  simpa only [DeGiorgi.bilinFormOfCoeff, DeGiorgi.bilinFormIntegrandOfCoeff,
    laplaceCoeff, DeGiorgi.matMulE_one, DeGiorgi.smoothTestWitness] using hweak φ hφ

theorem memWkp_of_integral_inner_weakGrad_smoothGrad_eq_zero
    (k : ℕ) {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hV_compact : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    MemWkp (d := d) k 2 u V := by
  exact (isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero
    hΩ hu hweak).memWkp k hΩ hV hV_compact hV_sub laplaceForm
      (rho := 1) one_ne_zero (by intros; simp only [laplaceCoeff, laplaceForm, one_mul])

theorem exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hV_compact : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) v V ∧
      u =ᵐ[volume.restrict V] v := by
  have _ : IsOpen V := hV
  have _ : IsCompact (closure V) := hV_compact
  have hVΩ : V ⊆ Ω := subset_closure.trans hV_sub
  have hsol : DeGiorgi.IsSolution (laplaceCoeff Ω) u :=
    isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero hΩ hu hweak
  obtain ⟨v, hv, huv⟩ :=
    DeGiorgi.IsSolution.exists_contDiffOn_ae_eq (A := laplaceCoeff Ω) (u := u) hΩ hsol
      laplaceForm (by intro x hx; rfl)
  exact ⟨v, hv.mono hVΩ,
    huv.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hVΩ le_rfl))⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_weakly_harmonic_dirichlet_minimizer_with_component_representatives
    (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ι : Type*} [Fintype ι]
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω)
    (hV : IsOpen V) (hV_compact : IsCompact (closure V))
    (hV_sub : closure V ⊆ Ω) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        (∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2) ∧
        (∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
          (∫ x in Ω, inner ℝ ((hu i).weakGrad x)
            (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∀ i, ∃ v : E → ℝ,
          ContDiffOn ℝ (∞ : WithTop ℕ∞) v V ∧
          (fun x => u x i) =ᵐ[volume.restrict V] v) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨u, hu0, hu, hmin, hEuler⟩ :=
    exists_weakly_harmonic_dirichlet_minimizer hd hΩ hΩb hb
  refine ⟨u, hu0, hu, hmin, hEuler, fun i => ?_⟩
  exact exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    hΩ hV hV_compact hV_sub (hu i) (hEuler i)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
