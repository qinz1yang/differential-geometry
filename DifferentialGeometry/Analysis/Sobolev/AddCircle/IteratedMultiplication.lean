module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleIteratedDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ContinuousMultiplication
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuousInjective
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.MultiplicationInclusion
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

public section

noncomputable section
open scoped Manifold ContDiff BigOperators
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral

private theorem scalarH1ToContinuous_inclusion_scalarHsMul
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (u v : Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))
    (x : AddCircle (1 : ℝ)) :
    scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
          (scalarHsMul g n (by simpa using hn) u v)) x =
      scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) u) x *
      scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) v) x := by
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast hn : ((1 : ℕ) : ℝ) ≤ (n : ℝ))
  let E₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
  have hmul : J (scalarHsMul g n (by simpa using hn) u v) =
      scalarHsMul g 1 (by norm_num) (J u) (J v) :=
    tensorHsInclusion_scalarHsMul g
      (by norm_num : Module.finrank ℝ ℝ / 2 + 1 ≤ 1) hn u v
  have hprod := congrArg (fun w => scalarH1ToContinuous g (E₁ w) x) hmul
  have heval := scalarH1ToContinuous_scalarHsMul g (J u) (J v) x
  have h := hprod.trans heval
  simpa only [J, E₁, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using h

theorem iteratedDerivative_mul
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n k : ℕ} (hn : 1 ≤ n)
    (u v : Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ)) :
    iteratedParameterDerivativeHs g n k
        (scalarHsMul g (n + k) (by simpa using (show 1 ≤ n + k by omega)) u v) =
      ∑ j : Fin (k + 1), (k.choose (j : ℕ) : ℝ) •
        scalarHsMul g n (by simpa using hn)
          (iteratedParameterDerivativeHs g n (j : ℕ)
            (tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by exact_mod_cast Nat.add_le_add_left (by omega : (j : ℕ) ≤ k) n :
                ((n + (j : ℕ) : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ)) u))
          (iteratedParameterDerivativeHs g n (k - (j : ℕ))
            (tensorHsInclusion (g := g) (r := 0) (s := 0)
              (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le k (j : ℕ)) n :
                ((n + (k - (j : ℕ)) : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ)) v)) := by
  classical
  let jet : (j : ℕ) → j ≤ k → Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ) →
      Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ) :=
    fun j hj w =>
      (iteratedParameterDerivativeHs g n j).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by exact_mod_cast Nat.add_le_add_left hj n :
            ((n + j : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ))) w
  have hnk : 1 ≤ n + k := hn.trans (Nat.le_add_right n k)
  have hmuln : Module.finrank ℝ ℝ / 2 + 1 ≤ n := by simpa using hn
  have hmulnk : Module.finrank ℝ ℝ / 2 + 1 ≤ n + k :=
    hmuln.trans (Nat.le_add_right n k)
  let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)))
  let F := fun (w : Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ)) (x : ℝ) =>
    scalarH1ToContinuous g (tensorHsInclusion
      (by exact_mod_cast hnk :
        (1 : ℝ) ≤ ((n + k : ℕ) : ℝ)) w) (x : AddCircle (1 : ℝ))
  have hreg (w : Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ)) : ContDiff ℝ k (F w) := by
    have h := contDiff_scalarH1ToContinuous g k (tensorHsInclusion
      (by push_cast; exact_mod_cast (show k + 1 ≤ n + k by omega) :
        (k : ℝ) + 1 ≤ ((n + k : ℕ) : ℝ)) w)
    simpa only [F, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using h
  have hjet (j : ℕ) (hj : j ≤ k)
      (w : Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ)) (x : ℝ) :
      C (jet j hj w) (x : AddCircle (1 : ℝ)) = iteratedDeriv j (F w) x := by
    have h := congrFun (scalarH1ToContinuous_iteratedParameterDerivativeHs g hn j
      (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_left hj n :
        ((n + j : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ)) w)) x
    simpa only [jet, C, F, ContinuousLinearMap.comp_apply,
      ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using h
  apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
    (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
  apply scalarH1ToContinuous_injective g
  apply ContinuousMap.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let E := (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp C
  change E (iteratedParameterDerivativeHs g n k
    (scalarHsMul g (n + k) hmulnk u v)) = E _
  have hprod : F (scalarHsMul g (n + k) hmulnk u v) = F u * F v := by
    funext t
    exact scalarH1ToContinuous_inclusion_scalarHsMul g hnk u v t
  have hleft := congrFun (scalarH1ToContinuous_iteratedParameterDerivativeHs g hn k
    (scalarHsMul g (n + k) hmulnk u v)) x
  change E (iteratedParameterDerivativeHs g n k _) =
    iteratedDeriv k (F (scalarHsMul g (n + k) hmulnk u v)) x at hleft
  rw [hprod] at hleft
  rw [hleft, map_sum]
  rw [iteratedDeriv_mul (hreg u).contDiffAt (hreg v).contDiffAt,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j : ℕ) ≤ k := by omega
  rw [map_smul]
  change _ = (k.choose (j : ℕ) : ℝ) *
    C (scalarHsMul g n hmuln
      (jet (j : ℕ) hj u) (jet (k - (j : ℕ)) (Nat.sub_le _ _) v)) x
  rw [show C (scalarHsMul g n hmuln
        (jet (j : ℕ) hj u) (jet (k - (j : ℕ)) (Nat.sub_le _ _) v)) x =
      C (jet (j : ℕ) hj u) x * C (jet (k - (j : ℕ)) (Nat.sub_le _ _) v) x from
        scalarH1ToContinuous_inclusion_scalarHsMul g hn _ _ _]
  rw [hjet (j : ℕ) hj u x, hjet (k - (j : ℕ)) (Nat.sub_le _ _) v x]
  simp only [mul_assoc]

end AddCircle
end
