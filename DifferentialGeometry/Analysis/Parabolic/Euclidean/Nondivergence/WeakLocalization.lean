module

public import DifferentialGeometry.Analysis.Integration.Lp.Cutoff
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
public import DifferentialGeometry.Analysis.Sobolev.Tools.DiffQuotLocal

public section

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_second_mul_cutoff_univ
    {Ω : Set E} (hΩ : IsOpen Ω) {u gj gk gjk η : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hgj : MemLp gj 2 (volume.restrict Ω))
    (hgk : MemLp gk 2 (volume.restrict Ω))
    (hgjk : MemLp gjk 2 (volume.restrict Ω))
    (j k : Fin d)
    (hfirst_j : DeGiorgi.HasWeakPartialDeriv j gj u Ω)
    (hfirst_k : DeGiorgi.HasWeakPartialDeriv k gk u Ω)
    (hsecond : DeGiorgi.HasWeakPartialDeriv j gjk gk Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    DeGiorgi.HasWeakPartialDeriv k
      (fun x => η x * gk x + fderiv ℝ η x (EuclideanSpace.single k 1) * u x)
      (fun x => η x * u x) univ ∧
    DeGiorgi.HasWeakPartialDeriv j
      (fun x => η x * gjk x + fderiv ℝ η x (EuclideanSpace.single j 1) * gk x +
        fderiv ℝ η x (EuclideanSpace.single k 1) * gj x +
        fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single j 1) * u x)
      (fun x => η x * gk x + fderiv ℝ η x (EuclideanSpace.single k 1) * u x)
      univ := by
  refine ⟨Sobolev.hasWeakPartialDeriv_mul_cutoff_univ hΩ hu hgk k hfirst_k hη hηc hηs, ?_⟩
  let Dη : Fin d → E → ℝ := fun i x => fderiv ℝ η x (EuclideanSpace.single i 1)
  have hDη (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (Dη i) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hDηc (i : Fin d) : HasCompactSupport (Dη i) :=
    hηc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hDηs (i : Fin d) : tsupport (Dη i) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hηs
  have hDDη : Continuous
      (fun x => fderiv ℝ (Dη k) x (EuclideanSpace.single j 1)) :=
    ((hDη k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDDηc : HasCompactSupport
      (fun x => fderiv ℝ (Dη k) x (EuclideanSpace.single j 1)) :=
    (hDηc k).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  have hDDηs : tsupport
      (fun x => fderiv ℝ (Dη k) x (EuclideanSpace.single j 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans (hDηs k)
  have hlocal {v ξ : E → ℝ} (hv : MemLp v 2 (volume.restrict Ω))
      (hξ : Continuous ξ) (hξc : HasCompactSupport ξ) (hξs : tsupport ξ ⊆ Ω) :
      LocallyIntegrable (fun x => ξ x * v x) (volume.restrict univ) := by
    simpa only [Measure.restrict_univ, smul_eq_mul] using
      (hv.continuous_smul_of_tsupport_subset hΩ.measurableSet hξ hξc hξs).locallyIntegrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hleft := Sobolev.hasWeakPartialDeriv_mul_cutoff_univ hΩ hgk hgjk j hsecond hη hηc hηs
  have hright := Sobolev.hasWeakPartialDeriv_mul_cutoff_univ hΩ hu hgj j hfirst_j
    (hDη k) (hDηc k) (hDηs k)
  have hsum := hleft.add hright
    (hlocal hgk hη.continuous hηc hηs)
    (hlocal hu (hDη k).continuous (hDηc k) (hDηs k))
    ((hlocal hgjk hη.continuous hηc hηs).add
      (hlocal hgk (hDη j).continuous (hDηc j) (hDηs j)))
    ((hlocal hgj (hDη k).continuous (hDηc k) (hDηs k)).add
      (hlocal hu hDDη hDDηc hDDηs))
  convert hsum using 1
  ext x
  simp only [Pi.add_apply, Dη]
  ring

end DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence
end
end

noncomputable section
open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_nondivergence_cutoff
    {Ω : Set E} (hΩ : IsOpen Ω) {u dtU du d2u a f η : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hdtU : MemLp dtU 2 (volume.restrict Ω))
    (hdu : MemLp du 2 (volume.restrict Ω))
    (hd2u : MemLp d2u 2 (volume.restrict Ω))
    (it ix : Fin d)
    (htime : DeGiorgi.HasWeakPartialDeriv it dtU u Ω)
    (hspace : DeGiorgi.HasWeakPartialDeriv ix du u Ω)
    (hsecond : DeGiorgi.HasWeakPartialDeriv ix d2u du Ω)
    (heq : dtU =ᵐ[volume.restrict Ω] fun x => a x * d2u x + f x)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    let v := fun x => η x * u x
    let vt := fun x => η x * dtU x + fderiv ℝ η x (EuclideanSpace.single it 1) * u x
    let vx := fun x => η x * du x + fderiv ℝ η x (EuclideanSpace.single ix 1) * u x
    let vxx := fun x => η x * d2u x +
      2 * fderiv ℝ η x (EuclideanSpace.single ix 1) * du x +
      fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) x
        (EuclideanSpace.single ix 1) * u x
    let residual := fun x => η x * f x +
      fderiv ℝ η x (EuclideanSpace.single it 1) * u x -
      a x * (2 * fderiv ℝ η x (EuclideanSpace.single ix 1) * du x +
        fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) x
          (EuclideanSpace.single ix 1) * u x)
    DeGiorgi.HasWeakPartialDeriv it vt v univ ∧
      DeGiorgi.HasWeakPartialDeriv ix vx v univ ∧
      DeGiorgi.HasWeakPartialDeriv ix vxx vx univ ∧
      vt =ᵐ[volume] fun x => a x * vxx x + residual x := by
  dsimp only
  have ht := hasWeakPartialDeriv_mul_cutoff_univ hΩ hu hdtU it htime hη hηc hηs
  have hs := Nondivergence.hasWeakPartialDeriv_second_mul_cutoff_univ hΩ hu hdu hdu hd2u
    ix ix hspace hspace hsecond hη hηc hηs
  refine ⟨ht, hs.1, ?_, ?_⟩
  · convert hs.2 using 1
    ext x
    ring
  · have heq' := ae_imp_of_ae_restrict heq
    filter_upwards [heq'] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
      ring
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxΩ (hηs h))
      have htηs : tsupport (fun y => fderiv ℝ η y (EuclideanSpace.single it 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single it 1)).trans hηs
      have hxηs : tsupport (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ix 1)).trans hηs
      have hxxηs : tsupport (fun z =>
          fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) z
            (EuclideanSpace.single ix 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single ix 1)).trans hxηs
      have htηx : (fun y => fderiv ℝ η y (EuclideanSpace.single it 1)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ η y (EuclideanSpace.single it 1))
          (x := x) (fun h => hxΩ (htηs h))
      have hxηx : (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ η y (EuclideanSpace.single ix 1))
          (x := x) (fun h => hxΩ (hxηs h))
      have hxxηx : (fun z =>
          fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) z
            (EuclideanSpace.single ix 1)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun z => fderiv ℝ (fun y => fderiv ℝ η y (EuclideanSpace.single ix 1)) z
            (EuclideanSpace.single ix 1)) (x := x) (fun h => hxΩ (hxxηs h))
      simp only [hηx, htηx, hxηx, hxxηx, zero_mul, add_zero, sub_zero, mul_zero]

end DifferentialGeometry.Analysis.Parabolic.Euclidean
