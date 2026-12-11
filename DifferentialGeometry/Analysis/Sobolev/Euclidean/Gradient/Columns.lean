module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Analysis.Integration.Lp.PiLp
public import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests

@[expose] public section

section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Lp

private theorem tendsto_dual_of_tendsto_inner
    {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {l : Filter A} {u : A → H} {u₀ : H}
    (hu : ∀ z, Tendsto (fun a => inner ℝ (u a) z) l (𝓝 (inner ℝ u₀ z)))
    (F : H →L[ℝ] ℝ) :
    Tendsto (fun a => F (u a)) l (𝓝 (F u₀)) := by
  have hF (w : H) : F w = inner ℝ w ((_root_.InnerProductSpace.toDual ℝ H).symm F) := by
    rw [real_inner_comm, _root_.InnerProductSpace.toDual_symm_apply]
  simpa only [hF] using hu ((_root_.InnerProductSpace.toDual ℝ H).symm F)

theorem tendsto_dual_piLpEquiv_symm_of_tendsto_inner
    {P A ι : Type*} [MeasurableSpace P] {μ : Measure P} [Fintype ι]
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, InnerProductSpace ℝ (X i)] [∀ i, CompleteSpace (X i)]
    {l : Filter A} (u : ∀ i, A → Lp (X i) 2 μ)
    (u₀ : ∀ i, Lp (X i) 2 μ)
    (hu : ∀ i (z : Lp (X i) 2 μ),
      Tendsto (fun a => inner ℝ (u i a) z) l (𝓝 (inner ℝ (u₀ i) z)))
    (F : Lp (PiLp 2 X) 2 μ →L[ℝ] ℝ) :
    Tendsto
      (fun a => F ((piLpEquiv (𝕜 := ℝ) μ).symm (WithLp.toLp 2 (fun i => u i a)))) l
      (𝓝 (F ((piLpEquiv (𝕜 := ℝ) μ).symm (WithLp.toLp 2 u₀)))) := by
  let V : A → PiLp 2 (fun i => Lp (X i) 2 μ) :=
    fun a => WithLp.toLp 2 (fun i => u i a)
  let V₀ : PiLp 2 (fun i => Lp (X i) 2 μ) := WithLp.toLp 2 u₀
  have hV (z : PiLp 2 (fun i => Lp (X i) 2 μ)) :
      Tendsto (fun a => inner ℝ (V a) z) l (𝓝 (inner ℝ V₀ z)) := by
    change Tendsto (fun a => ∑ i, inner ℝ (u i a) (z i)) l
      (𝓝 (∑ i, inner ℝ (u₀ i) (z i)))
    exact tendsto_finsetSum _ fun i _ => hu i (z i)
  exact tendsto_dual_of_tendsto_inner hV
    (F.comp (piLpEquiv (𝕜 := ℝ) (X := X) μ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

variable {P ι κ : Type*} [MeasurableSpace P] {μ : Measure P}
  [Fintype ι] [Fintype κ]

def euclideanColumn (u : ι → Lp (EuclideanSpace ℝ κ) 2 μ) (j : κ) :
    Lp (EuclideanSpace ℝ ι) 2 μ :=
  (piLpEquiv (𝕜 := ℝ) (X := fun _ : ι => ℝ) μ).symm
    (WithLp.toLp 2 (fun i => (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u i)))

theorem euclideanColumn_coeFn
    (u : ι → Lp (EuclideanSpace ℝ κ) 2 μ) (j : κ) :
    (euclideanColumn u j : P → EuclideanSpace ℝ ι) =ᵐ[μ]
      (fun x => WithLp.toLp 2 (fun i => u i x j)) := by
  have he : ∀ᵐ x ∂μ, ∀ i,
      ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u i)) x = u i x j :=
    ae_all_iff.mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL (u i)
  filter_upwards [piLpEquiv_symm_apply (𝕜 := ℝ) μ
    (WithLp.toLp 2 (fun i => (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u i))), he]
    with x hx he
  exact hx.trans (PiLp.ext he)

theorem tendsto_dual_euclideanColumn_of_tendsto_inner
    {A : Type*} {l : Filter A}
    (u : ι → A → Lp (EuclideanSpace ℝ κ) 2 μ)
    (u₀ : ι → Lp (EuclideanSpace ℝ κ) 2 μ)
    (hu : ∀ i (z : Lp (EuclideanSpace ℝ κ) 2 μ),
      Tendsto (fun a => inner ℝ (u i a) z) l (𝓝 (inner ℝ (u₀ i) z)))
    (j : κ) (F : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] ℝ) :
    Tendsto (fun a => F (euclideanColumn (fun i => u i a) j)) l
      (𝓝 (F (euclideanColumn u₀ j))) := by
  have hc (i : ι) (z : Lp ℝ 2 μ) :
      Tendsto
        (fun a => inner ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u i a)) z) l
        (𝓝 (inner ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u₀ i)) z)) := by
    have h := tendsto_dual_of_tendsto_inner (hu i)
      ((innerSL ℝ z).comp ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ))
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] using h
  exact tendsto_dual_piLpEquiv_symm_of_tendsto_inner
    (fun i a => (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u i a))
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ (u₀ i)) hc F

end MeasureTheory.Lp

end

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem euclideanColumn_gradLpOfWitness_coeFn
    {Ω : Set E} {f : E → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω) (j : Fin d) :
    (Lp.euclideanColumn (fun i => DeGiorgi.gradLpOfWitness (hf i)) j : E → F)
      =ᵐ[volume.restrict Ω] (fun x => WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) := by
  have hg : ∀ᵐ x ∂volume.restrict Ω, ∀ i,
      DeGiorgi.gradLpOfWitness (hf i) x = (hf i).weakGrad x :=
    ae_all_iff.mpr fun i => (hf i).weakGrad_memLp.coeFn_toLp
  filter_upwards [Lp.euclideanColumn_coeFn
    (fun i => DeGiorgi.gradLpOfWitness (hf i)) j, hg] with x hx hg
  exact hx.trans (PiLp.ext fun i => congrArg (fun z : E => z j) (hg i))

theorem euclideanColumn_gradLpOfWitness_eq_fderiv_ae
    {Ω : Set E} {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hs : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hrep : ∀ i j, (fun x => (hs i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1))) (j : Fin d) :
    (Lp.euclideanColumn (fun i => DeGiorgi.gradLpOfWitness (hs i)) j : E → F)
      =ᵐ[volume.restrict Ω] (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) := by
  have hrepj : ∀ᵐ x ∂volume.restrict Ω, ∀ i,
      (hs i).weakGrad x j =
        fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1) :=
    ae_all_iff.mpr fun i => hrep i j
  filter_upwards [euclideanColumn_gradLpOfWitness_coeFn hs j,
    ae_restrict_of_ae (s := Ω) hf.ae_differentiableAt, hrepj] with x hx hdiff hrepj
  rw [hx]
  apply PiLp.ext
  intro i
  change (hs i).weakGrad x j = (fderiv ℝ f x (EuclideanSpace.single j 1)) i
  rw [hrepj i]
  have hchain : fderiv ℝ (fun y => f y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f x) :=
    ((ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i)).comp x
      hdiff.hasFDerivAt).fderiv
  rw [hchain]
  rfl

theorem exists_lp_gradient_columns_of_tendsto_inner
    {Ω : Set E} (f : ℕ → E → F) (v : E → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2 (fun x => f n x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (K : ℕ → ℝ≥0) (hf : ∀ n, LipschitzWith (K n) (f n))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp E 2 (volume.restrict Ω)),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z))) :
    ∃ (A : Fin d → ℕ → Lp F 2 (volume.restrict Ω))
      (A₀ : Fin d → Lp F 2 (volume.restrict Ω)),
      (∀ j n, (A j n : E → F) =ᵐ[volume.restrict Ω]
        (fun x => fderiv ℝ (f n) x (EuclideanSpace.single j 1))) ∧
      (∀ j, (A₀ j : E → F) =ᵐ[volume.restrict Ω]
        (fun x => WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
      ∀ j (L : Lp F 2 (volume.restrict Ω) →L[ℝ] ℝ),
        Tendsto (fun n => L (A j n)) atTop (𝓝 (L (A₀ j))) := by
  refine ⟨(fun j n => Lp.euclideanColumn
    (fun i => DeGiorgi.gradLpOfWitness (hs n i)) j),
    (fun j => Lp.euclideanColumn (fun i => DeGiorgi.gradLpOfWitness (hv i)) j), ?_, ?_, ?_⟩
  · intro j n
    exact euclideanColumn_gradLpOfWitness_eq_fderiv_ae (hf n) (hs n) (hrep n) j
  · intro j
    exact euclideanColumn_gradLpOfWitness_coeFn hv j
  · intro j L
    exact Lp.tendsto_dual_euclideanColumn_of_tendsto_inner
      (fun i n => DeGiorgi.gradLpOfWitness (hs n i))
      (fun i => DeGiorgi.gradLpOfWitness (hv i)) hweak j L

end DifferentialGeometry.Analysis.Sobolev.Euclidean
