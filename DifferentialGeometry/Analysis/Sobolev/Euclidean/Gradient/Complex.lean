module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Gradient.Columns
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

noncomputable section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem exists_lp_columns_comp_linearIsometry
    {E E' F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (b' : OrthonormalBasis (Fin d) ℝ E')
    (T : E ≃ₗᵢ[ℝ] E') (hTb : ∀ j, T (b j) = b' j)
    {Ω : Set E'} {f : ℕ → E' → F}
    {A : Fin d → ℕ → Lp F 2 (volume.restrict Ω)}
    {A₀ : Fin d → Lp F 2 (volume.restrict Ω)}
    (hA : ∀ j n, (A j n : E' → F) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (f n) x (b' j)))
    (hweak : ∀ j (L : Lp F 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun n => L (A j n)) atTop (𝓝 (L (A₀ j)))) :
    ∃ (B : Fin d → ℕ → Lp F 2 (volume.restrict (T ⁻¹' Ω)))
      (B₀ : Fin d → Lp F 2 (volume.restrict (T ⁻¹' Ω))),
      (∀ j n, (B j n : E → F) =ᵐ[volume.restrict (T ⁻¹' Ω)]
        (fun x => fderiv ℝ (f n ∘ T) x (b j))) ∧
      (∀ j, (B₀ j : E → F) =ᵐ[volume.restrict (T ⁻¹' Ω)]
        (fun x => A₀ j (T x))) ∧
      ∀ j (L : Lp F 2 (volume.restrict (T ⁻¹' Ω)) →L[ℝ] ℝ),
        Tendsto (fun n => L (B j n)) atTop (𝓝 (L (B₀ j))) := by
  classical
  have hT : MeasurePreserving T volume volume := LinearIsometryEquiv.measurePreserving T
  have hTΩ : MeasurePreserving T (volume.restrict (T ⁻¹' Ω)) (volume.restrict Ω) :=
    hT.restrict_preimage_emb T.toHomeomorph.measurableEmbedding Ω
  let P : Lp F 2 (volume.restrict Ω) →ₗᵢ[ℝ]
      Lp F 2 (volume.restrict (T ⁻¹' Ω)) :=
    Lp.compMeasurePreservingₗᵢ (p := 2) ℝ T hTΩ
  refine ⟨fun j n => P (A j n), fun j => P (A₀ j), ?_, ?_, ?_⟩
  · intro j n
    have hcoe := Lp.coeFn_compMeasurePreserving (A j n) hTΩ
    have hsource := hTΩ.quasiMeasurePreserving.ae (hA j n)
    filter_upwards [hcoe, hsource] with x hx hs
    have hchain : fderiv ℝ (f n ∘ T) x (b j) =
        fderiv ℝ (f n) (T x) (b' j) := by
      have hcomp := congrArg (fun L : E →L[ℝ] F => L (b j))
        (ContinuousLinearEquiv.comp_right_fderiv
          (iso := T.toContinuousLinearEquiv) (f := f n) (x := x))
      change (fderiv ℝ (f n ∘ T) x) (b j) =
        (fderiv ℝ (f n) (T x)) ((T : E → E') (b j)) at hcomp
      simpa only [hTb j] using hcomp
    exact hx.trans (hs.trans hchain.symm)
  · intro j
    have hcoe := Lp.coeFn_compMeasurePreserving (A₀ j) hTΩ
    filter_upwards [hcoe] with x hx
    exact hx
  · intro j L
    exact hweak j (L.comp P.toContinuousLinearMap)


theorem tendsto_lp_of_tendsto_eLpNorm
    {P F : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup F]
    {D : ℕ → P → F} {G : P → F}
    {A : ℕ → Lp F 2 μ} {A₀ : Lp F 2 μ}
    (hA : ∀ n, (A n : P → F) =ᵐ[μ] D n)
    (hA₀ : (A₀ : P → F) =ᵐ[μ] G)
    (h : Tendsto (fun n => eLpNorm (fun x => D n x - G x) 2 μ) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 A₀) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' A A₀).mpr
  refine h.congr' ?_
  filter_upwards with n
  exact eLpNorm_congr_ae ((hA n).sub hA₀).symm

theorem tendsto_inner_of_tendsto_eLpNorm
    {P F : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : ℕ → P → F} {G : P → F}
    {A : ℕ → Lp F 2 μ} {A₀ : Lp F 2 μ}
    (hA : ∀ n, (A n : P → F) =ᵐ[μ] D n)
    (hA₀ : (A₀ : P → F) =ᵐ[μ] G)
    (h : Tendsto (fun n => eLpNorm (fun x => D n x - G x) 2 μ) atTop (𝓝 0))
    (L : Lp F 2 μ →L[ℝ] ℝ) :
    Tendsto (fun n => L (A n)) atTop (𝓝 (L A₀)) :=
  L.continuous.continuousAt.tendsto.comp
    (tendsto_lp_of_tendsto_eLpNorm hA hA₀ h)

theorem exists_lp_gradient_columns_comp_linearIsometry
    {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {ι : Type*} [Fintype ι] (b : OrthonormalBasis (Fin d) ℝ E)
    (T : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hTb : ∀ j, T (b j) = EuclideanSpace.single j 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    (K : ℕ → ℝ≥0)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2 (fun x => f n x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (hLip : ∀ n, LipschitzWith (K n) (f n))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))
    (hconv : ∀ i (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z))) :
    ∃ (A : Fin d → ℕ →
        Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (T ⁻¹' Ω)))
      (A₀ : Fin d →
        Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (T ⁻¹' Ω))),
      (∀ j n, (A j n : E → EuclideanSpace ℝ ι)
        =ᵐ[volume.restrict (T ⁻¹' Ω)]
        (fun x => fderiv ℝ (f n ∘ T) x (b j))) ∧
      (∀ j, (A₀ j : E → EuclideanSpace ℝ ι)
        =ᵐ[volume.restrict (T ⁻¹' Ω)]
        (fun x => WithLp.toLp 2 (fun i => (hv i).weakGrad (T x) j))) ∧
      ∀ j (L : Lp (EuclideanSpace ℝ ι) 2
          (volume.restrict (T ⁻¹' Ω)) →L[ℝ] ℝ),
        Tendsto (fun n => L (A j n)) atTop (𝓝 (L (A₀ j))) := by
  classical
  let A' : Fin d → ℕ →
      Lp (EuclideanSpace ℝ ι) 2 (volume.restrict Ω) :=
    fun j n => Lp.euclideanColumn
      (fun i => DeGiorgi.gradLpOfWitness (hs n i)) j
  let A₀' : Fin d →
      Lp (EuclideanSpace ℝ ι) 2 (volume.restrict Ω) :=
    fun j => Lp.euclideanColumn
      (fun i => DeGiorgi.gradLpOfWitness (hv i)) j
  have hA' : ∀ j n, (A' j n : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ ι) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (f n) x (EuclideanSpace.single j 1)) := by
    intro j n
    simpa only [A'] using
      euclideanColumn_gradLpOfWitness_eq_fderiv_ae
        (f := f n) (hLip n) (hs n) (hrep n) j
  have hweak' : ∀ j (L : Lp (EuclideanSpace ℝ ι) 2
        (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun n => L (A' j n)) atTop (𝓝 (L (A₀' j))) := by
    intro j L
    simpa only [A', A₀'] using
      Lp.tendsto_dual_euclideanColumn_of_tendsto_inner
        (fun i n => DeGiorgi.gradLpOfWitness (hs n i))
        (fun i => DeGiorgi.gradLpOfWitness (hv i)) hconv j L
  have hA'' : ∀ j n, (A' j n : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ ι) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (f n) x
        ((EuclideanSpace.basisFun (Fin d) ℝ) j)) := by
    intro j n
    simpa only [EuclideanSpace.basisFun_apply] using hA' j n
  obtain ⟨A, A₀, hA, hA₀, hweak⟩ :=
    exists_lp_columns_comp_linearIsometry
      (E := E) (E' := EuclideanSpace ℝ (Fin d))
      (F := EuclideanSpace ℝ ι)
      (b := b) (b' := EuclideanSpace.basisFun (Fin d) ℝ)
      (f := f) (A := A') (A₀ := A₀')
      T (by intro j; simpa only [EuclideanSpace.basisFun_apply] using hTb j)
      hA'' hweak'
  refine ⟨A, A₀, hA, ?_, hweak⟩
  intro j
  have hcoe := euclideanColumn_gradLpOfWitness_coeFn hv j
  have hT : MeasurePreserving T volume volume :=
    LinearIsometryEquiv.measurePreserving T
  have hTΩ : MeasurePreserving T (volume.restrict (T ⁻¹' Ω))
      (volume.restrict Ω) :=
    hT.restrict_preimage_emb T.toHomeomorph.measurableEmbedding Ω
  have hpull := hTΩ.quasiMeasurePreserving.ae hcoe
  filter_upwards [hA₀ j, hpull] with x hx hc
  exact hx.trans (by simpa only [A₀'] using hc)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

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
    rw [Integration.Measure.restrict_ball_eq_restrict_closedBall_complex b] at h
    exact h
  refine ⟨A, ?_, ?_⟩
  · intro j n
    simpa only [D] using hA j n
  · intro j
    exact tendsto_lp_of_tendsto_eLpNorm (hA j) (hB₀ j) (hstrong' j)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
