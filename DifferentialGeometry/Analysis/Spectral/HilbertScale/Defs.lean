module

public import DifferentialGeometry.Analysis.Spectral.HilbertScale.Diagonal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal RealInnerProductSpace InnerProductSpace
open Set Filter

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

instance factRpowPositiveWeights {ι : Type*} {w : ι → ℝ} [PositiveWeights w]
    (σ : ℝ) : Fact (∀ i, 0 < w i ^ σ) :=
  ⟨fun i => Real.rpow_pos_of_pos (PositiveWeights.pos i) σ⟩

namespace WeightedL2

variable {ι : Type*} {w : ι → ℝ} [PositiveWeights w]

private lemma shift_term (θ σ : ℝ) (i : ι) (c : ℝ) :
    w i ^ (σ - 2 * θ) * (w i ^ θ * c) ^ 2 = w i ^ σ * c ^ 2 := by
  have hpos : 0 < w i := PositiveWeights.pos i
  calc
    w i ^ (σ - 2 * θ) * (w i ^ θ * c) ^ 2
        = w i ^ (σ - 2 * θ) * (w i ^ θ * w i ^ θ) * c ^ 2 := by ring
    _ = w i ^ (σ - 2 * θ) * w i ^ (θ + θ) * c ^ 2 := by
      rw [Real.rpow_add hpos θ θ]
    _ = w i ^ ((σ - 2 * θ) + (θ + θ)) * c ^ 2 := by
      rw [Real.rpow_add hpos (σ - 2 * θ) (θ + θ)]
    _ = w i ^ σ * c ^ 2 := by
      rw [show σ - 2 * θ + (θ + θ) = σ by ring]

private lemma shift_inv_term (θ σ : ℝ) (i : ι) (c : ℝ) :
    w i ^ σ * ((w i ^ (-θ)) * c) ^ 2 =
      w i ^ (σ - 2 * θ) * c ^ 2 := by
  have hpos : 0 < w i := PositiveWeights.pos i
  calc
    w i ^ σ * (w i ^ (-θ) * c) ^ 2
        = w i ^ σ * (w i ^ (-θ) * w i ^ (-θ)) * c ^ 2 := by ring
    _ = w i ^ σ * w i ^ ((-θ) + (-θ)) * c ^ 2 := by
      rw [Real.rpow_add hpos (-θ) (-θ)]
    _ = w i ^ (σ + ((-θ) + (-θ))) * c ^ 2 := by
      rw [Real.rpow_add hpos σ ((-θ) + (-θ))]
    _ = w i ^ (σ - 2 * θ) * c ^ 2 := by
      rw [show σ + (-θ + -θ) = σ - 2 * θ by ring]

def shiftFun (θ σ : ℝ) (c : WeightedL2 (fun i => w i ^ σ)) :
    WeightedL2 (fun i => w i ^ (σ - 2 * θ)) where
  coeff i := w i ^ θ * c.coeff i
  weighted_summable := by
    rw [show (fun i => w i ^ (σ - 2 * θ) * (w i ^ θ * c.coeff i) ^ 2) =
      (fun i => w i ^ σ * (c.coeff i) ^ 2) from
        funext (fun i => shift_term (w := w) θ σ i (c.coeff i))]
    exact c.weighted_summable

@[simp] lemma shiftFun_coeff (θ σ : ℝ) (c : WeightedL2 (fun i => w i ^ σ))
    (i : ι) :
    (shiftFun (w := w) θ σ c).coeff i = w i ^ θ * c.coeff i := rfl

def shiftInvFun (θ σ : ℝ) (c : WeightedL2 (fun i => w i ^ (σ - 2 * θ))) :
    WeightedL2 (fun i => w i ^ σ) where
  coeff i := w i ^ (-θ) * c.coeff i
  weighted_summable := by
    rw [show (fun i => w i ^ σ * (w i ^ (-θ) * c.coeff i) ^ 2) =
      (fun i => w i ^ (σ - 2 * θ) * (c.coeff i) ^ 2) from
        funext (fun i => shift_inv_term (w := w) θ σ i (c.coeff i))]
    exact c.weighted_summable

@[simp] lemma shiftInvFun_coeff (θ σ : ℝ)
    (c : WeightedL2 (fun i => w i ^ (σ - 2 * θ))) (i : ι) :
    (shiftInvFun (w := w) θ σ c).coeff i = w i ^ (-θ) * c.coeff i := rfl

lemma shiftFun_add (θ σ : ℝ) (S T : WeightedL2 (fun i => w i ^ σ)) :
    shiftFun (w := w) θ σ (S + T) =
      shiftFun (w := w) θ σ S + shiftFun (w := w) θ σ T := by
  ext i
  simp only [shiftFun_coeff, _root_.DifferentialGeometry.Analysis.WeightedL2.add_coeff]
  ring

lemma shiftFun_smul (θ σ : ℝ) (a : ℝ)
    (T : WeightedL2 (fun i => w i ^ σ)) :
    shiftFun (w := w) θ σ (a • T) =
      a • shiftFun (w := w) θ σ T := by
  ext i
  simp only [shiftFun_coeff, _root_.DifferentialGeometry.Analysis.WeightedL2.smul_coeff]
  ring

lemma shiftFun_injective (θ σ : ℝ) :
    Function.Injective (shiftFun (w := w) (ι := ι) θ σ) := by
  intro S T hST
  ext i
  have h := congrArg (fun U => U.coeff i) hST
  simp only [shiftFun_coeff] at h
  have hpos : 0 < w i ^ θ :=
    Real.rpow_pos_of_pos (PositiveWeights.pos i) θ
  exact mul_left_cancel₀ hpos.ne' h

lemma shiftFun_surjective (θ σ : ℝ) :
    Function.Surjective (shiftFun (w := w) (ι := ι) θ σ) := by
  intro T
  refine ⟨shiftInvFun (w := w) θ σ T, ?_⟩
  ext i
  simp only [shiftFun_coeff, shiftInvFun_coeff]
  have hpos : 0 < w i := PositiveWeights.pos i
  have hpow : w i ^ θ * w i ^ (-θ) = 1 := by
    rw [← Real.rpow_add hpos θ (-θ), add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, hpow, one_mul]

noncomputable def shiftEquiv (θ σ : ℝ) :
    WeightedL2 (fun i => w i ^ σ) ≃ₗᵢ[ℝ]
      WeightedL2 (fun i => w i ^ (σ - 2 * θ)) :=
  (LinearEquiv.ofBijective
    ({ toFun := shiftFun (w := w) (ι := ι) θ σ
       map_add' := shiftFun_add (w := w) θ σ
       map_smul' := fun a T => shiftFun_smul (w := w) θ σ a T } :
      WeightedL2 (fun i => w i ^ σ) →ₗ[ℝ]
        WeightedL2 (fun i => w i ^ (σ - 2 * θ)))
    ⟨shiftFun_injective (w := w) θ σ, shiftFun_surjective (w := w) θ σ⟩).isometryOfInner
      (by
        intro S T
        rw [_root_.DifferentialGeometry.Analysis.WeightedL2.inner_def, _root_.DifferentialGeometry.Analysis.WeightedL2.inner_def]
        refine tsum_congr (fun i => ?_)
        change w i ^ (σ - 2 * θ) *
          ((shiftFun (w := w) θ σ S).coeff i *
            (shiftFun (w := w) θ σ T).coeff i) =
          w i ^ σ * (S.coeff i * T.coeff i)
        rw [shiftFun_coeff, shiftFun_coeff]
        calc
          w i ^ (σ - 2 * θ) * (w i ^ θ * S.coeff i * (w i ^ θ * T.coeff i))
              = w i ^ (σ - 2 * θ) * (w i ^ θ * w i ^ θ) *
                  (S.coeff i * T.coeff i) := by ring
          _ = w i ^ (σ - 2 * θ) * w i ^ (θ + θ) *
                (S.coeff i * T.coeff i) := by
            rw [Real.rpow_add (PositiveWeights.pos i) θ θ]
          _ = w i ^ ((σ - 2 * θ) + (θ + θ)) *
                (S.coeff i * T.coeff i) := by
            rw [Real.rpow_add (PositiveWeights.pos i) (σ - 2 * θ) (θ + θ)]
          _ = w i ^ σ * (S.coeff i * T.coeff i) := by
            rw [show σ - 2 * θ + (θ + θ) = σ by ring])

def weightedL2_shift (θ σ : ℝ) :
    WeightedL2 (fun i => w i ^ σ) ≃ₗᵢ[ℝ]
      WeightedL2 (fun i => w i ^ (σ - 2 * θ)) :=
  shiftEquiv (w := w) θ σ

def weightedL2_succEquiv (σ : ℝ) :
    WeightedL2 (fun i => w i ^ (σ + 2)) ≃ₗᵢ[ℝ]
      WeightedL2 (fun i => w i ^ (σ + 2 - 2 * 1)) :=
  shiftEquiv (w := w) 1 (σ + 2)

end WeightedL2

end Spectral
end Analysis
end DifferentialGeometry

end
