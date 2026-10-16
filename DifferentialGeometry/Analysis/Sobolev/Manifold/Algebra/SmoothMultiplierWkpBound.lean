import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.Basic
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuant
import DifferentialGeometry.Analysis.Sobolev.Tools.StrictStrongSupport
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Preliminaries


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] in
private lemma wkpNorm_eta_target_le_split
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (_hp_top : p ≠ (⊤ : ℝ≥0∞))
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C0 C1 : ℝ} (hC0_nn : 0 ≤ C0) (_hC1_nn : 0 ≤ C1)
    (hη0 : ∀ x ∈ Ω, ‖η x‖ ≤ C0)
    (hη1 : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C1)
    {u : EuclN → ℝ}
    (hu : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) 1 p u Ω) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p (fun x => η x * u x) Ω ≤
      ENNReal.ofReal C0 *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p u Ω +
      ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) * ENNReal.ofReal C1 *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p u Ω := by
  classical
  have hwkp_one : ∀ v : EuclN → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p v Ω =
        eLpNorm v p (volume.restrict Ω) +
          ∑ i : Fin (Module.finrank ℝ E),
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) p i v Ω) p (volume.restrict Ω) := by
    intro v
    have h := EuclideanIterated.wkpNorm_succ_eq (d := Module.finrank ℝ E) 0 p v Ω
    rw [show (0 : ℕ) + 1 = 1 from rfl] at h
    rw [h]
    simp only [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero]
  have hηu_meas : AEStronglyMeasurable (fun x => η x * u x)
      (volume.restrict Ω) :=
    hη_smooth.continuous.aestronglyMeasurable.mul hu.memLp.aestronglyMeasurable
  have hLp_bound : eLpNorm (fun x => η x * u x) p (volume.restrict Ω) ≤
      ENNReal.ofReal C0 * eLpNorm u p (volume.restrict Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_eta_mul_le
      (d := Module.finrank ℝ E) hΩ_open hη0 u hηu_meas
  have hu_W1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) p u Ω := hu.memW1p
  set Cmax : ℝ := max C0 C1 with hCmax_def
  have hCmax_nn : 0 ≤ Cmax := le_max_of_le_left hC0_nn
  have hη0_max : ∀ x ∈ Ω, ‖η x‖ ≤ Cmax := fun x hx =>
    (hη0 x hx).trans (le_max_left _ _)
  have hη1_max : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ Cmax := fun x hx =>
    (hη1 x hx).trans (le_max_right _ _)
  have h_chosen_bnd : ∀ i : Fin (Module.finrank ℝ E),
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) p i (fun x => η x * u x) Ω) p
          (volume.restrict Ω) ≤
        ENNReal.ofReal C0 *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) +
        ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω) := by
    intro i
    classical
    have hae :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_smul_smooth_bounded_ae
        (d := Module.finrank ℝ E) hp_one hΩ_open hη_smooth hη0_max hη1_max hu_W1p i
    have hηcwp_meas : AEStronglyMeasurable
        (fun x => η x * DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i u Ω x)
        (volume.restrict Ω) :=
      hη_smooth.continuous.aestronglyMeasurable.mul
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
          hu_W1p i).aestronglyMeasurable
    have hSumEq :
        (fun x => η x * DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i u Ω x +
          (fderiv ℝ η x) (EuclideanSpace.single i (1 : ℝ)) * u x) =
        (fun x => η x * DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i u Ω x) +
        (fun x => (fderiv ℝ η x) (EuclideanSpace.single i (1 : ℝ)) * u x) := by
      funext x
      simp [Pi.add_apply]
    rw [eLpNorm_congr_ae hae, hSumEq]
    refine (eLpNorm_add_le hp_one).trans ?_
    exact add_le_add
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_eta_mul_le
        (d := Module.finrank ℝ E) hΩ_open hη0
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) p i u Ω) hηcwp_meas)
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_partial_eta_mul_le
        (d := Module.finrank ℝ E) hΩ_open hη1 i u)

  simp only [hwkp_one]
  have hGrad_LHS_bnd :
      ∑ i : Fin (Module.finrank ℝ E),
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) p i (fun x => η x * u x) Ω) p
          (volume.restrict Ω) ≤
      ∑ i : Fin (Module.finrank ℝ E),
        (ENNReal.ofReal C0 *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) +
        ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω)) :=
    Finset.sum_le_sum (fun i _ => h_chosen_bnd i)
  refine (add_le_add hLp_bound hGrad_LHS_bnd).trans ?_
  have hSum_split :
      ∑ i : Fin (Module.finrank ℝ E),
        (ENNReal.ofReal C0 *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) +
        ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω)) =
        (∑ i : Fin (Module.finrank ℝ E),
          ENNReal.ofReal C0 *
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω)) +
        ∑ _i : Fin (Module.finrank ℝ E),
          ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω) := Finset.sum_add_distrib
  rw [hSum_split]
  have hCard : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card =
      Module.finrank ℝ E := by
    rw [Finset.card_univ]; simp
  have hSum_const :
      ∑ _i : Fin (Module.finrank ℝ E),
        ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω) =
        ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal C1 * eLpNorm u p (volume.restrict Ω)) := by
    rw [Finset.sum_const, hCard, nsmul_eq_mul]
  rw [hSum_const]
  have hSum_factor :
      ∑ i : Fin (Module.finrank ℝ E),
        ENNReal.ofReal C0 *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) =
      ENNReal.ofReal C0 * ∑ i : Fin (Module.finrank ℝ E),
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) := by
    rw [Finset.mul_sum]
  rw [hSum_factor]
  set Au : ℝ≥0∞ := eLpNorm u p (volume.restrict Ω) with hAu_def
  set SBu : ℝ≥0∞ := ∑ i : Fin (Module.finrank ℝ E),
    eLpNorm
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) p i u Ω) p (volume.restrict Ω) with hSBu_def
  set OC0 : ℝ≥0∞ := ENNReal.ofReal C0 with hOC0_def
  set OC1 : ℝ≥0∞ := ENNReal.ofReal C1 with hOC1_def
  set Nat_d : ℝ≥0∞ := ((Module.finrank ℝ E : ℕ) : ℝ≥0∞) with hNd_def
  change OC0 * Au + (OC0 * SBu + Nat_d * (OC1 * Au)) ≤
    OC0 * (Au + SBu) + Nat_d * OC1 * (Au + SBu)
  rw [mul_add OC0 Au SBu, mul_add (Nat_d * OC1) Au SBu]
  have hAssoc : Nat_d * (OC1 * Au) = Nat_d * OC1 * Au :=
    (mul_assoc Nat_d OC1 Au).symm
  rw [hAssoc]
  have hRearrange : OC0 * Au + (OC0 * SBu + Nat_d * OC1 * Au) =
      OC0 * Au + OC0 * SBu + Nat_d * OC1 * Au :=
    (add_assoc (OC0 * Au) (OC0 * SBu) (Nat_d * OC1 * Au)).symm
  rw [hRearrange]
  refine add_le_add (le_refl _) ?_
  exact le_self_add

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
