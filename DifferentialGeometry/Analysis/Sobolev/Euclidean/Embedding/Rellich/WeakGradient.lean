module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroBoundaryGraph
public import DifferentialGeometry.Topology.Order.DiagonalExtraction

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

omit [NeZero d] in
private lemma innerₗ_injective_lp :
    Function.Injective (innerₗ Y) := by
  intro x y h
  have h' : ∀ z : Y, (innerₗ Y) x z = (innerₗ Y) y z := by
    intro z
    exact congrArg (fun f : Y →ₗ[ℝ] ℝ => f z) h
  exact ext_inner_right ℝ (fun z => by simpa only [innerₗ_apply_apply] using h' z)

private instance weakBilinInner_t2Space : T2Space (WeakBilin (innerₗ Y)) :=
  (WeakBilin.isEmbedding innerₗ_injective_lp).t2Space

omit [NeZero d] in
private theorem gradLpOfWitness_eq_of_hasWeakPartialDeriv (hΩ : IsOpen Ω)
    {v : E → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v Ω) {G : Y}
    (hG : ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun x => G x i) v Ω) :
    G = DeGiorgi.gradLpOfWitness hv := by
  have hcoord (i : Fin d) : (fun x => G x i) =ᵐ[volume.restrict Ω]
      (fun x => hv.weakGrad x i) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hG i) (hv.isWeakGrad i)
      (((Lp.memLp G).eval_piLp i).locallyIntegrable (by norm_num))
      ((hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, hv.weakGrad_memLp.coeFn_toLp] with x hx hg
  change G x = hv.weakGrad_memLp.toLp hv.weakGrad x
  rw [hg]
  exact PiLp.ext hx

private theorem exists_subseq_tendsto_inner_gradient (hΩ : IsOpen Ω)
    {f : ℕ → E → ℝ} {v : E → ℝ}
    (hf : ∀ n, DeGiorgi.MemW01p 2 (f n) Ω)
    (hv : DeGiorgi.MemW1pWitness 2 v Ω) {C : ℝ}
    (hbound : ∀ n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf n).2)‖ ≤ C)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - v x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hv) z)) := by
  obtain ⟨_, σ, G, hσ, _, hw, hG⟩ :=
    exists_weakly_convergent_gradients_of_tendsto_eLpNorm hΩ hf hv.memLp hbound hlim
  rw [gradLpOfWitness_eq_of_hasWeakPartialDeriv hΩ hv hG] at hw
  exact ⟨σ, hσ, hw⟩

private theorem exists_subseq_tendsto_inner_gradients_finset
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    (f : ι → ℕ → E → ℝ) (v : ι → E → ℝ)
    (hf : ∀ i n, DeGiorgi.MemW01p 2 (f i n) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (v i) Ω) (C : ι → ℝ)
    (hbound : ∀ i n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf i n).2)‖ ≤ C i)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun x => f i n x - v i x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf i (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)) := by
  classical
  let S : {i // i ∈ s} → ℕ → WeakBilin (innerₗ Y) := fun i n =>
    show WeakBilin (innerₗ Y) from
      DeGiorgi.gradLpOfWitness (Classical.choose (hf i.1 n).2)
  have hSfix : ∀ (t : {i // i ∈ s}) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (fun n => S t (ψ (σ n))) atTop
          (𝓝 (show WeakBilin (innerₗ Y) from
            DeGiorgi.gradLpOfWitness (hv t.1))) := by
    intro t ψ hψ
    obtain ⟨σ, hσ, hconv⟩ :=
      exists_subseq_tendsto_inner_gradient (f := fun n => f t.1 (ψ n))
        (v := v t.1) hΩ (fun n => hf t.1 (ψ n)) (hv t.1)
        (fun n => hbound t.1 (ψ n)) ((hlim t.1).comp hψ.tendsto_atTop)
    refine ⟨σ, hσ, ?_⟩
    rw [WeakBilin.tendsto_iff_forall_eval_tendsto (innerₗ Y) innerₗ_injective_lp]
    intro z
    simpa only [S, innerₗ_apply_apply] using hconv z
  have hS : ∀ (t : {i // i ∈ s}) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ a : WeakBilin (innerₗ Y),
        Tendsto (fun n => S t (ψ (σ n))) atTop (𝓝 a) := by
    intro t ψ hψ
    obtain ⟨σ, hσ, hconv⟩ := hSfix t ψ hψ
    exact ⟨σ, hσ, show WeakBilin (innerₗ Y) from
      DeGiorgi.gradLpOfWitness (hv t.1), hconv⟩
  obtain ⟨ψ, hψ, hconv⟩ :=
    DifferentialGeometry.exists_strictMono_subseq_forall_tendsto (s := S) hS
  refine ⟨ψ, hψ, ?_⟩
  intro i hi z
  let t : {i // i ∈ s} := ⟨i, hi⟩
  obtain ⟨a, ha⟩ := hconv t
  obtain ⟨τ, hτ, hfixed⟩ := hSfix t ψ hψ
  have ha_comp : Tendsto (fun n => S t (ψ (τ n))) atTop (𝓝 a) :=
    ha.comp hτ.tendsto_atTop
  have ha_eq : a = show WeakBilin (innerₗ Y) from
      DeGiorgi.gradLpOfWitness (hv i) :=
    tendsto_nhds_unique ha_comp hfixed
  have hweak := (WeakBilin.tendsto_iff_forall_eval_tendsto (innerₗ Y)
    innerₗ_injective_lp).mp ha z
  simpa [S, t, ha_eq, innerₗ_apply_apply] using hweak

theorem exists_subseq_tendsto_inner_gradients
    {ι : Type*} [Finite ι] (hΩ : IsOpen Ω)
    (f : ι → ℕ → E → ℝ) (v : ι → E → ℝ)
    (hf : ∀ i n, DeGiorgi.MemW01p 2 (f i n) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (v i) Ω) (C : ι → ℝ)
    (hbound : ∀ i n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf i n).2)‖ ≤ C i)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun x => f i n x - v i x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf i (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨σ, hσ, hlim⟩ := exists_subseq_tendsto_inner_gradients_finset Finset.univ
    hΩ f v hf hv C hbound hlim
  exact ⟨σ, hσ, fun i => hlim i (Finset.mem_univ i)⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
