module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
public import DifferentialGeometry.External.DeGiorgi.BallExtension.RoughInput

@[expose] public section

section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {ι : Type*}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_extension_of_memW01p_sub
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {w q : E → F} (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (hqw : ∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - w x i) U) :
    ∃ (v : E → F), Nonempty (∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω) ∧
      EqOn v q U ∧ EqOn v w Uᶜ := by
  classical
  have hz (i : ι) : DeGiorgi.MemW01p 2 (U.indicator (fun x => q x i - w x i)) univ := by
    simpa only [ENNReal.ofReal_ofNat] using
      DeGiorgi.zeroExtend_memW01p_p hU (by norm_num : (1 : ℝ) < 2)
        (by simpa only [ENNReal.ofReal_ofNat] using hqw i)
  let hd (i : ι) := DeGiorgi.MemW1p.someWitness (hz i).memW1p
  let v : E → F := fun x => WithLp.toLp 2 fun i =>
    w x i + U.indicator (fun y => q y i - w y i) x
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω :=
    (hw i).add (DeGiorgi.MemW1pWitness.restrict hΩ (subset_univ _) (hd i))
  refine ⟨v, ⟨hv⟩, ?_, ?_⟩
  · intro x hx
    ext i
    change w x i + U.indicator (fun y => q y i - w y i) x = q x i
    rw [indicator_of_mem hx]
    ring
  · intro x hx
    ext i
    change w x i + U.indicator (fun y => q y i - w y i) x = w x i
    rw [indicator_of_notMem hx, add_zero]

theorem exists_weak_extension_mem_set_of_memW01p_sub
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {z q : E → F}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) Ω)
    (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) U)
    (hqz : ∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) U)
    {K : Set F} (hzK : ∀ᵐ x ∂volume.restrict Ω, z x ∈ K)
    (hqK : ∀ᵐ x ∂volume.restrict U, q x ∈ K) :
    ∃ f : E → F,
      ∃ hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω,
        EqOn f q U ∧ EqOn f z Uᶜ ∧
        (∀ᵐ x ∂volume.restrict Ω, f x ∈ K) ∧
        ∀ i, (hf i).weakGrad =ᵐ[volume.restrict U] (hq i).weakGrad := by
  obtain ⟨f, ⟨hf⟩, hfq, hfz⟩ := exists_weak_extension_of_memW01p_sub hΩ hU hz hqz
  have hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K := by
    filter_upwards [hzK, ae_restrict_of_ae ((ae_restrict_iff' hU.measurableSet).mp hqK)]
      with x hxz hxq
    by_cases hxU : x ∈ U
    · rw [hfq hxU]
      exact hxq hxU
    · rw [hfz hxU]
      exact hxz
  refine ⟨f, hf, hfq, hfz, hfK, ?_⟩
  intro i
  have heq : (fun x => f x i) =ᵐ[volume.restrict U] (fun x => q x i) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact congrArg (fun y : F => y i) (hfq hx)
  exact (((hf i).restrict hU hUΩ).congr heq).ae_eq hU (hq i)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
