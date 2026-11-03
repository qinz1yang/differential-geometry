module

public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.Heat

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def heatMildSolution (S : BoundedC0Semigroup H) (u0 : H)
    (F : ℝ → H) (t : ℝ) : H :=
  duhamel S u0 F t

theorem heatMildSolution_coeff {ι : Type*} (S : BoundedC0Semigroup H)
    (e : HilbertBasis ι ℝ H) (lambda : ι → ℝ)
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hS : ∀ (t : ℝ), 0 ≤ t → ∀ (i : ι),
      S.toFun t (e i) = Real.exp (-(lambda i) * t) • e i)
    (u0 : H) {F : ℝ → H} (hF : Continuous F) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    e.repr (heatMildSolution S u0 F t) i =
      Real.exp (-(lambda i) * t) * e.repr u0 i +
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(lambda i) * (t - τ)) * e.repr (F τ) i := by
  have hSop : ∀ {t : ℝ}, 0 ≤ t →
      S.toFun t = abstractSpectralSemigroup e hlambda t := by
    intro t ht
    apply ContinuousLinearMap.ext
    intro u
    have hrepr : HasSum (fun j : ι => e.repr u j • e j) u := e.hasSum_repr u
    have hmap := (S.toFun t).map_tsum hrepr.summable
    rw [hrepr.tsum_eq] at hmap
    rw [hmap, abstractSpectralSemigroup_apply_of_nonneg e hlambda ht u]
    apply tsum_congr
    intro j
    rw [map_smul, hS t ht j, smul_comm, heatCoeff_def, e.repr_apply_apply]
  have hdu : heatMildSolution S u0 F t = abstractSpectralDuhamel e hlambda u0 F t := by
    unfold heatMildSolution abstractSpectralDuhamel duhamel
    rw [hSop ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    exact congrArg (fun A : H →L[ℝ] H => A (F τ))
      (hSop (sub_nonneg.mpr hτ.2))
  rw [hdu]
  exact abstractSpectralDuhamel_repr_apply e hlambda u0 hF ht i

end DifferentialGeometry.Analysis.Parabolic.Heat
