module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import DifferentialGeometry.Analysis.Integration.Convolution.Estimates
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

theorem eLpNorm_mul_le_of_bound
    {μ : Measure EuclN} {c u : EuclN → ℝ} {D : ℝ}
    (hb : ∀ᵐ x ∂μ, u x ≠ 0 → ‖c x‖ ≤ D)
    (hcu : AEStronglyMeasurable (fun x => c x * u x) μ) :
    eLpNorm (fun x => c x * u x) 2 μ ≤
      ENNReal.ofReal D * eLpNorm u 2 μ := by
  classical
  have hpt : ∀ᵐ x ∂μ, ‖c x * u x‖ ≤ D * ‖u x‖ := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    by_cases hu : u x = 0
    · rw [hu, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hx hu) (norm_nonneg _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcu hpt 2

theorem exists_eLpNorm_lowerOrder_le_wkpNorm_one
    {Ω K : Set EuclN} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (c0 : EuclN → ℝ) (c1 : Fin d → EuclN → ℝ)
    (hc0 : ContinuousOn c0 Ω) (hc1 : ∀ i, ContinuousOn (c1 i) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, MemWkp (d := d) 1 2 u Ω →
      eLpNorm (fun x => c0 x * u x +
        ∑ i : Fin d, c1 i x * chosenWeakPartialOrZero (d := d) 2 i u Ω x) 2
        (volume.restrict K) ≤
      ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) 1 2 u Ω := by
  classical
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hc0.mono hKΩ)
  choose Ci hCi using fun i : Fin d =>
    hK.exists_bound_of_continuousOn ((hc1 i).mono hKΩ)
  let C1 : ℝ := ∑ i : Fin d, max (Ci i) 0
  have hC1_nn : 0 ≤ C1 :=
    Finset.sum_nonneg (fun i _ => le_max_right (Ci i) 0)
  have hCi_le : ∀ i : Fin d, max (Ci i) 0 ≤ C1 := by
    intro i
    exact Finset.single_le_sum
      (f := fun i : Fin d => max (Ci i) 0)
      (fun j _ => le_max_right (Ci j) 0) (Finset.mem_univ i)
  let D : ℝ := max (max C0 0) C1
  have hD_nn : 0 ≤ D := le_trans (le_max_right C0 0) (le_max_left _ _)
  have hD0 : ∀ x ∈ K, ‖c0 x‖ ≤ D := by
    intro x hx
    exact (hC0 x hx).trans ((le_max_left C0 0).trans (le_max_left _ _))
  have hD1 : ∀ i : Fin d, ∀ x ∈ K, ‖c1 i x‖ ≤ D := by
    intro i x hx
    exact (hCi i x hx).trans ((le_max_left (Ci i) 0).trans ((hCi_le i).trans (le_max_right _ _)))
  refine ⟨D, hD_nn, ?_⟩
  intro u hu
  have hu_mem : DeGiorgi.MemW1p (d := d) 2 u Ω := (MemWkp.one_iff_memW1p).mp hu
  have hu_lp : MemLp u 2 ((volume : Measure EuclN).restrict Ω) := hu.memLp
  let p : Fin d → EuclN → ℝ :=
    fun i => chosenWeakPartialOrZero (d := d) 2 i u Ω
  have hp_lp : ∀ i : Fin d, MemLp (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
    fun i => chosenWeakPartialOrZero_memLp_of_mem (d := d) hu_mem i
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hmono : (volume : Measure EuclN).restrict K ≤
      (volume : Measure EuclN).restrict Ω :=
    Measure.restrict_mono hKΩ le_rfl
  have hmul : ∀ (c w : EuclN → ℝ), ContinuousOn c K →
      (∀ x ∈ K, ‖c x‖ ≤ D) → MemLp w 2 ((volume : Measure EuclN).restrict Ω) →
      eLpNorm (fun x => c x * w x) 2 ((volume : Measure EuclN).restrict K) ≤
        ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict Ω) := by
    intro c w hc hcb hw
    have hwK : AEStronglyMeasurable w ((volume : Measure EuclN).restrict K) :=
      hw.aestronglyMeasurable.mono_measure hmono
    have hcu : AEStronglyMeasurable (fun x => c x * w x)
        ((volume : Measure EuclN).restrict K) :=
      (hc.aestronglyMeasurable hK_meas).mul hwK
    have hb : ∀ᵐ x ∂((volume : Measure EuclN).restrict K), w x ≠ 0 → ‖c x‖ ≤ D := by
      rw [ae_restrict_iff' hK_meas]
      exact Filter.Eventually.of_forall (fun x hx _ => hcb x hx)
    calc
      eLpNorm (fun x => c x * w x) 2 ((volume : Measure EuclN).restrict K)
          ≤ ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict K) :=
        eLpNorm_mul_le_of_bound hb hcu
      _ ≤ ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict Ω) :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_mono_measure w hmono) (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D)
  have hterm0 : eLpNorm (fun x => c0 x * u x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ENNReal.ofReal D * eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) :=
    hmul c0 u (hc0.mono hKΩ) hD0 hu_lp
  have htermi : ∀ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ENNReal.ofReal D * eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
    fun i => hmul (c1 i) (p i) ((hc1 i).mono hKΩ) (hD1 i) (hp_lp i)
  have hadd : eLpNorm
      (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
      eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K) := by
    have hfun : (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) =
        (fun x => c0 x * u x) + (fun x => ∑ i : Fin d, c1 i x * p i x) := by
      funext x
      rfl
    rw [hfun]
    exact eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
  have hsum : eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ∑ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K) := by
    have h := eLpNorm_sum_le (p := (2 : ℝ≥0∞))
      (μ := (volume : Measure EuclN).restrict K)
      (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d => fun x => c1 i x * p i x) (by norm_num)
    have h' : (fun x => ∑ i : Fin d, c1 i x * p i x) =
        ∑ i : Fin d, fun x => c1 i x * p i x := by
      funext x
      rw [Finset.sum_apply]
    rw [h']
    exact h
  calc
    eLpNorm (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K)
        ≤ eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
          eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
            ((volume : Measure EuclN).restrict K) := hadd
    _ ≤ eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
          ∑ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
            ((volume : Measure EuclN).restrict K) := add_le_add le_rfl hsum
    _ ≤ ENNReal.ofReal D * eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) +
          ∑ i : Fin d,
            ENNReal.ofReal D * eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
      add_le_add hterm0 (Finset.sum_le_sum (fun i _ => htermi i))
    _ = ENNReal.ofReal D *
          (eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) +
            ∑ i : Fin d, eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω)) := by
      rw [mul_add, Finset.mul_sum]
    _ = ENNReal.ofReal D * iteratedWeakSobolevNorm (d := d) 1 2 u Ω := by
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) 0 2 Ω u]
      simp only [p, wkpNorm_zero]

end ChartBilinearH1Compl
end Laplacian
end Analysis
end DifferentialGeometry

end
