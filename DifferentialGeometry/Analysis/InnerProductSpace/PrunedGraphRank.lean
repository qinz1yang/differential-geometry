module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectedGraphRank

@[expose] public section

set_option autoImplicit false

namespace ContinuousLinearMap

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem pruned_graph_range_surjective_of_approximation
    (K : H →L[ℝ] H) (Q : H →L[ℝ] F) (T : F →L[ℝ] H)
    (L : E →L[ℝ] F) (D : E →L[ℝ] H)
    (hK : ‖K‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (hQT : Q.comp (K.comp T) = ContinuousLinearMap.id ℝ F)
    (hKD : K.comp D = D) {a e b l : ℝ}
    (ha : 0 < a) (he : e < a) (hl : ∀ z, a * ‖z‖ ≤ ‖L.adjoint z‖)
    (hT : ‖T‖ ≤ b) (hL : ‖L‖ ≤ l) (herror : ‖D - T.comp L‖ ≤ e) :
    let P := (K.comp T).range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ ‖D - (K.comp T).range.subtypeL.comp P‖ ≤ e ∧
      ∀ v ∈ P.kerᗮ, (a - e) * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ (b * l + e) * ‖v‖ := by
  have hlower (z : F) : ‖z‖ ≤ ‖K (T z)‖ := by
    have hz : Q (K (T z)) = z := congrArg (fun A : F →L[ℝ] F => A z) hQT
    calc
      ‖z‖ = ‖Q (K (T z))‖ := congrArg norm hz.symm
      _ ≤ ‖Q‖ * ‖K (T z)‖ := Q.le_opNorm _
      _ ≤ ‖K (T z)‖ := mul_le_of_le_one_left (norm_nonneg _) hQ
  have hbound : ‖K.comp T‖ ≤ b :=
    ((opNorm_comp_le K T).trans (mul_le_of_le_one_left (norm_nonneg T) hK)).trans hT
  have herr : ‖D - (K.comp T).comp L‖ ≤ e := by
    have hid : D - (K.comp T).comp L = K.comp (D - T.comp L) := by
      rw [comp_sub, hKD, comp_assoc]
    rw [hid]
    exact ((opNorm_comp_le K _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hK)).trans herror
  exact projected_range_surjective_of_approximation (K.comp T) L D ha he hl hlower hbound hL herr

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis

open Filter
open scoped Topology

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem pruned_graph_derivative_surjective_of_approximation
    (K : H →L[ℝ] H) (Q : H →L[ℝ] F)
    {f : E → H} {η : E → F} {Φ : F → H} {x : E}
    (hf : DifferentiableAt ℝ f x)
    (hΦ : DifferentiableAt ℝ Φ (η x))
    (hfix : (K ∘ f) =ᶠ[𝓝 x] f)
    (hgraph : (Q ∘ K ∘ Φ) =ᶠ[𝓝 (η x)] id)
    (hK : ‖K‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {a e b l : ℝ}
    (ha : 0 < a) (he : e < a)
    (hl : ∀ z, a * ‖z‖ ≤ ‖(fderiv ℝ η x).adjoint z‖)
    (hT : ‖fderiv ℝ Φ (η x)‖ ≤ b) (hL : ‖fderiv ℝ η x‖ ≤ l)
    (herror : ‖fderiv ℝ f x - (fderiv ℝ Φ (η x)).comp (fderiv ℝ η x)‖ ≤ e) :
    let T := fderiv ℝ (K ∘ Φ) (η x)
    let D := fderiv ℝ f x
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ ‖D - T.range.subtypeL.comp P‖ ≤ e ∧
      ∀ v ∈ P.kerᗮ, (a - e) * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ (b * l + e) * ‖v‖ := by
  have hKD : K.comp (fderiv ℝ f x) = fderiv ℝ f x := by
    rw [← (K.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
    exact hfix.fderiv_eq
  have hQT : Q.comp (K.comp (fderiv ℝ Φ (η x))) = ContinuousLinearMap.id ℝ F := by
    have hd := Q.hasFDerivAt.comp (η x) (K.hasFDerivAt.comp (η x) hΦ.hasFDerivAt)
    exact (hd.congr_of_eventuallyEq hgraph.symm).unique (hasFDerivAt_id (η x))
  have hder : fderiv ℝ (K ∘ Φ) (η x) = K.comp (fderiv ℝ Φ (η x)) :=
    (K.hasFDerivAt.comp (η x) hΦ.hasFDerivAt).fderiv
  dsimp only
  rw [hder]
  exact ContinuousLinearMap.pruned_graph_range_surjective_of_approximation
    K Q (fderiv ℝ Φ (η x)) (fderiv ℝ η x) (fderiv ℝ f x)
    hK hQ hQT hKD ha he hl hT hL herror

end DifferentialGeometry.Analysis
