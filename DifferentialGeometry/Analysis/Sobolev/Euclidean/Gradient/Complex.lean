module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.CoordinateTransition.LinearIsometry
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem exists_restrict_lp_columns_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set V} {b : ℝ} (hball : Metric.closedBall (0 : V) b ⊆ Ω)
    {D : Fin 2 → ℕ → ℂ → F} {G : Fin 2 → ℂ → F}
    {B : Fin 2 → ℕ →
      Lp F 2 (volume.restrict (Complex.orthonormalBasisOneI.repr ⁻¹' Ω))}
    {B₀ : Fin 2 →
      Lp F 2 (volume.restrict (Complex.orthonormalBasisOneI.repr ⁻¹' Ω))}
    (hB : ∀ j n, (B j n : ℂ → F) =ᵐ[volume.restrict
      (Complex.orthonormalBasisOneI.repr ⁻¹' Ω)] D j n)
    (hB₀ : ∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict
      (Complex.orthonormalBasisOneI.repr ⁻¹' Ω)] G j)
    (hweak : ∀ j (L : Lp F 2
        (volume.restrict (Complex.orthonormalBasisOneI.repr ⁻¹' Ω)) →L[ℝ] ℝ),
      Tendsto (fun n => L (B j n)) atTop (𝓝 (L (B₀ j)))) :
    ∃ (C : Fin 2 → ℕ →
        Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
      (C₀ : Fin 2 →
        Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b))),
      (∀ j n, (C j n : ℂ → F) =ᵐ[
        volume.restrict (Metric.closedBall (0 : ℂ) b)] D j n) ∧
      (∀ j, (C₀ j : ℂ → F) =ᵐ[
        volume.restrict (Metric.closedBall (0 : ℂ) b)] G j) ∧
      ∀ j (L : Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) →L[ℝ] ℝ),
        Tendsto (fun n => L (C j n)) atTop (𝓝 (L (C₀ j))) := by
  classical
  let T : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr
  have hsub : Metric.closedBall (0 : ℂ) b ⊆ T ⁻¹' Ω := by
    intro z hz
    rw [Set.mem_preimage]
    apply hball
    rw [Metric.mem_closedBall] at hz ⊢
    simpa only [T, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
  let hle : volume.restrict (Metric.closedBall (0 : ℂ) b) ≤
      (1 : ℝ≥0∞) • volume.restrict (T ⁻¹' Ω) :=
    by simpa only [one_smul] using Measure.restrict_mono_set volume hsub
  let R : Lp F 2 (volume.restrict (T ⁻¹' Ω)) →L[ℝ]
      Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    Lp.LpToLpOfMeasureLeSMul (E := F) (p := 2)
      (by simp : (1 : ℝ≥0∞) ≠ ∞) hle
  have hR (X : Lp F 2 (volume.restrict (T ⁻¹' Ω))) :
      (R X : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)] X :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (E := F) (p := 2)
      (by simp : (1 : ℝ≥0∞) ≠ ∞) hle X
  refine ⟨fun j n => R (B j n), fun j => R (B₀ j), ?_, ?_, ?_⟩
  · intro j n
    filter_upwards [hR (B j n),
      ae_mono (Measure.restrict_mono_set volume hsub) (hB j n)] with z hz hb
    exact hz.trans hb
  · intro j
    filter_upwards [hR (B₀ j),
      ae_mono (Measure.restrict_mono_set volume hsub) (hB₀ j)] with z hz hb
    exact hz.trans hb
  · intro j L
    exact hweak j (L.comp R)

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_complex_lp_columns_of_tendsto_dual
    {Ω : Set V} {b : ℝ} (hball : Metric.closedBall (0 : V) b ⊆ Ω)
    (U : ℕ → ℂ → F) (G : Fin 2 → V → F)
    (A : Fin 2 → ℕ → Lp F 2 (volume.restrict Ω))
    (A₀ : Fin 2 → Lp F 2 (volume.restrict Ω))
    (hA : ∀ j n, (A j n : V → F) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (U n ∘ Complex.orthonormalBasisOneI.repr.symm) x
        (EuclideanSpace.single j 1)))
    (hA₀ : ∀ j, (A₀ j : V → F) =ᵐ[volume.restrict Ω] G j)
    (hweak : ∀ j (L : Lp F 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun n => L (A j n)) atTop (𝓝 (L (A₀ j)))) :
    ∃ (B : Fin 2 → ℕ → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
      (B₀ : Fin 2 → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b))),
      (∀ j n, (B j n : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
        (fun z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j))) ∧
      (∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
        (fun z => G j (Complex.orthonormalBasisOneI.repr z))) ∧
      ∀ j (L : Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) →L[ℝ] ℝ),
        Tendsto (fun n => L (B j n)) atTop (𝓝 (L (B₀ j))) := by
  classical
  let T : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr
  let f : ℕ → V → F := fun n => U n ∘ T.symm
  have hTb : ∀ j : Fin 2,
      T (Complex.orthonormalBasisOneI j) =
        (EuclideanSpace.basisFun (Fin 2) ℝ) j := by
    intro j
    simpa only [EuclideanSpace.basisFun_apply] using
      Complex.orthonormalBasisOneI.repr_self j
  have hA' : ∀ j n, (A j n : V → F) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (f n) x
        ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) := by
    intro j n
    simpa only [f, T, EuclideanSpace.basisFun_apply] using hA j n
  obtain ⟨B, B₀, hB, hB₀, hweakB⟩ :=
    exists_lp_columns_comp_linearIsometry
      (E := ℂ) (E' := V) (F := F)
      (b := Complex.orthonormalBasisOneI)
      (b' := EuclideanSpace.basisFun (Fin 2) ℝ)
      (f := f) (A := A) (A₀ := A₀)
      T hTb hA' hweak
  have hcomp (n : ℕ) : f n ∘ T = U n := by
    funext z
    simp only [f, T, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  have hB' : ∀ j n, (B j n : ℂ → F) =ᵐ[
      volume.restrict (T ⁻¹' Ω)] (fun z => fderiv ℝ (U n) z
        (Complex.orthonormalBasisOneI j)) := by
    intro j n
    simpa only [hcomp n] using hB j n
  have hT : MeasurePreserving T volume volume :=
    LinearIsometryEquiv.measurePreserving T
  have hTΩ : MeasurePreserving T (volume.restrict (T ⁻¹' Ω))
      (volume.restrict Ω) :=
    hT.restrict_preimage_emb T.toHomeomorph.measurableEmbedding Ω
  have hB₀' : ∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict (T ⁻¹' Ω)]
      (fun z => G j (T z)) := by
    intro j
    have hpull := hTΩ.quasiMeasurePreserving.ae (hA₀ j)
    filter_upwards [hB₀ j, hpull] with z hz hg
    exact hz.trans hg
  exact exists_restrict_lp_columns_closedBall
    (D := fun j n z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j))
    (G := fun j z => G j (T z))
    hball hB' hB₀' hweakB

end Normed

variable {ι : Type*} [Fintype ι]
local notation "F" => EuclideanSpace ℝ ι

theorem exists_complex_lp_gradient_columns_of_tendsto_inner
    {Ω : Set V} {b : ℝ} (hball : Metric.closedBall (0 : V) b ⊆ Ω)
    (U : ℕ → ℂ → F) (v : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => U n (Complex.orthonormalBasisOneI.repr.symm x) i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (K : ℕ → ℝ≥0) (hU : ∀ n, LipschitzWith (K n) (U n))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => U n (Complex.orthonormalBasisOneI.repr.symm y) i)
        x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict Ω)),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z))) :
    ∃ (B : Fin 2 → ℕ → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
      (B₀ : Fin 2 → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b))),
      (∀ j n, (B j n : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
        (fun z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j))) ∧
      (∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
        (fun z => WithLp.toLp 2
          (fun i => (hv i).weakGrad (Complex.orthonormalBasisOneI.repr z) j))) ∧
      ∀ j (L : Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) →L[ℝ] ℝ),
        Tendsto (fun n => L (B j n)) atTop (𝓝 (L (B₀ j))) := by
  classical
  let T : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr
  let f : ℕ → V → F := fun n => U n ∘ T.symm
  have hTb : ∀ j : Fin 2,
      T (Complex.orthonormalBasisOneI j) = EuclideanSpace.single j 1 :=
    fun j => Complex.orthonormalBasisOneI.repr_self j
  have hLip : ∀ n, LipschitzWith (K n) (f n) := by
    intro n
    simpa only [f, mul_one] using
      (hU n).comp T.symm.isometry.lipschitzWith
  obtain ⟨B, B₀, hB, hB₀, hweakB⟩ :=
    exists_lp_gradient_columns_comp_linearIsometry
      (E := ℂ) (ι := ι)
      (b := Complex.orthonormalBasisOneI)
      (f := f) (v := v)
      T hTb K hs hv hLip hrep hweak
  have hcomp (n : ℕ) : f n ∘ T = U n := by
    funext z
    simp only [f, T, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  have hB' : ∀ j n, (B j n : ℂ → F) =ᵐ[volume.restrict (T ⁻¹' Ω)]
      (fun z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j)) := by
    intro j n
    simpa only [hcomp n] using hB j n
  have hB₀' : ∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict (T ⁻¹' Ω)]
      (fun z => WithLp.toLp 2
        (fun i => (hv i).weakGrad (T z) j)) := by
    intro j
    simpa only [T] using hB₀ j
  exact exists_restrict_lp_columns_closedBall
    (D := fun j n z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j))
    (G := fun j z => WithLp.toLp 2
      (fun i => (hv i).weakGrad (T z) j))
    hball hB' hB₀' hweakB

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F]

theorem exists_complex_lp_columns_tendsto_of_tendsto_eLpNorm
    (U : ℕ → ℂ → F) (G : Fin 2 → ℂ → F) (K : ℕ → ℝ≥0)
    (hU : ∀ n, LipschitzWith (K n) (U n)) (b : ℝ)
    (B₀ : Fin 2 → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
    (hB₀ : ∀ j, (B₀ j : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)] G j)
    (hstrong : ∀ j, Tendsto (fun n => eLpNorm
      (fun z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j) - G j z)
      2 (volume.restrict (Metric.ball (0 : ℂ) b))) atTop (𝓝 0)) :
    ∃ B : Fin 2 → ℕ → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)),
      (∀ j n, (B j n : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
        (fun z => fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j))) ∧
      ∀ j, Tendsto (B j) atTop (𝓝 (B₀ j)) := by
  classical
  borelize F
  let μ : Measure ℂ := volume.restrict (Metric.closedBall (0 : ℂ) b)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) b).measure_lt_top.ne
  let D (j : Fin 2) (n : ℕ) (z : ℂ) :=
    fderiv ℝ (U n) z (Complex.orthonormalBasisOneI j)
  have hD (j : Fin 2) (n : ℕ) : MemLp (D j n) 2 μ := by
    apply MemLp.of_bound
      (measurable_fderiv_apply_const ℝ (U n) (Complex.orthonormalBasisOneI j)).aestronglyMeasurable
      ((K n : ℝ) * ‖Complex.orthonormalBasisOneI j‖)
    exact Eventually.of_forall fun z => ((fderiv ℝ (U n) z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hU n)) (norm_nonneg _))
  let A (j : Fin 2) (n : ℕ) : Lp F 2 μ := (hD j n).toLp (D j n)
  have hA (j : Fin 2) (n : ℕ) : (A j n : ℂ → F) =ᵐ[μ] D j n :=
    (hD j n).coeFn_toLp
  have hstrong' (j : Fin 2) : Tendsto (fun n => eLpNorm
      (fun z => D j n z - G j z) 2 μ) atTop (𝓝 0) := by
    have h := hstrong j
    rw [restrict_ball_eq_restrict_closedBall_complex b] at h
    exact h
  refine ⟨A, ?_, ?_⟩
  · intro j n
    simpa only [D] using hA j n
  · intro j
    exact tendsto_lp_of_tendsto_eLpNorm (hA j) (hB₀ j) (hstrong' j)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
