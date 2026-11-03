module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Gradient.Columns

@[expose] public section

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
    [NormedAddCommGroup F] [NormedSpace ℝ F]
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
