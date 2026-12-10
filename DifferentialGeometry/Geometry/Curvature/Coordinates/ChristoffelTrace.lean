module

public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def chartChristoffelOfCoefficients
    (G : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (G y)⁻¹ k l *
      (partialDeriv i (fun z => G z l j) y +
       partialDeriv j (fun z => G z l i) y -
       partialDeriv l (fun z => G z i j) y)

theorem contractedChristoffel_eq_half_trace_inverseGram_partialDeriv_of_symm
    {U : Set E}
    (G : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (hGinv_symm : ∀ z ∈ U, ∀ j l : Fin (Module.finrank ℝ E),
      (G z)⁻¹ j l = (G z)⁻¹ l j)
    (i : Fin (Module.finrank ℝ E)) (y : U)
    (hD : ∀ j l : Fin (Module.finrank ℝ E),
      partialDeriv l (fun z => G z j i) y =
        partialDeriv l (fun z => G z i j) y) :
    (∑ j : Fin (Module.finrank ℝ E),
        chartChristoffelOfCoefficients G i j j y) =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (G y)⁻¹ j l * partialDeriv i (fun z => G z l j) y := by
  classical
  let A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := G (y : E)
  let B (l j : Fin (Module.finrank ℝ E)) := partialDeriv i (fun z => G z l j) (y : E)
  let D (j l : Fin (Module.finrank ℝ E)) := partialDeriv j (fun z => G z l i) (y : E)
  let Eterm (j l : Fin (Module.finrank ℝ E)) := partialDeriv l (fun z => G z i j) (y : E)
  have hDsymm : ∀ j l, D l j = Eterm j l := by
    intro j l
    simpa only [D, Eterm] using hD j l
  have hswap : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * D j l) =
      ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * Eterm j l := by
    calc
      (∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * D j l) =
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E), A⁻¹ j l * D j l := Finset.sum_comm
      _ = ∑ j : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E), A⁻¹ l j * D l j := rfl
      _ = ∑ j : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * Eterm j l := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
        rw [hDsymm, hGinv_symm (y : E) y.2]
  have hlin : ∀ j : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        A⁻¹ j l * (B l j + D j l - Eterm j l)) =
        (∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * B l j) +
          (∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * D j l) -
          (∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * Eterm j l) := by
    intro j
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  change (∑ j : Fin (Module.finrank ℝ E),
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        A⁻¹ j l * (B l j + D j l - Eterm j l)) =
    (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E), A⁻¹ j l * B l j
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [hlin]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hswap]
  ring

theorem contractedChristoffel_eq_half_trace_inverseGram_partialDeriv
    {U : Set E} (hU : IsOpen U)
    (G : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (hG : ∀ y ∈ U, (G y).PosDef)
    (i : Fin (Module.finrank ℝ E)) (y : U) :
    (∑ j : Fin (Module.finrank ℝ E),
        chartChristoffelOfCoefficients G i j j (y : E)) =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (G (y : E))⁻¹ j l * partialDeriv i (fun z => G z l j) (y : E) := by
  classical
  have hGinv_symm : ∀ z ∈ U, ∀ j l : Fin (Module.finrank ℝ E),
      (G z)⁻¹ j l = (G z)⁻¹ l j := by
    intro z hz j l
    simpa using (hG z hz).inv.isHermitian.apply l j
  have hD : ∀ j l : Fin (Module.finrank ℝ E),
      partialDeriv l (fun z => G z j i) (y : E) =
        partialDeriv l (fun z => G z i j) (y : E) := by
    intro j l
    have hfun : (fun z => G z j i) =ᶠ[nhds (y : E)] (fun z => G z i j) := by
      filter_upwards [hU.mem_nhds y.2] with z hz
      simpa using (hG z hz).isHermitian.apply i j
    rw [partialDeriv, partialDeriv, hfun.fderiv_eq]
  exact contractedChristoffel_eq_half_trace_inverseGram_partialDeriv_of_symm
    G hGinv_symm i y hD

end Curvature
end Geometry
end DifferentialGeometry
