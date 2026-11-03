module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
public import DifferentialGeometry.Topology.Order.DiagonalExtraction

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma tendsto_toLp_iff_tendsto_eLpNorm
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ n, MemLp (u n) p (volume.restrict Ω))
    (hv : MemLp v p (volume.restrict Ω)) :
    Tendsto (fun n => (hu n).toLp (u n)) atTop
        (𝓝 (hv.toLp v)) ↔
      Tendsto (fun n => eLpNorm (fun x => u n x - v x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  have hnorm_eq : ∀ n,
      ‖(hu n).toLp (u n) - hv.toLp v‖ =
        (eLpNorm (fun x => u n x - v x) p (volume.restrict Ω)).toReal := by
    intro n
    rw [← dist_eq_norm, Lp.dist_edist, Lp.edist_toLp_toLp]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    have hreal : Tendsto
        (fun n => (eLpNorm (fun x => u n x - v x) p
          (volume.restrict Ω)).toReal) atTop (𝓝 0) :=
      Tendsto.congr' (Eventually.of_forall hnorm_eq) h
    have hfin : ∀ n,
        eLpNorm (fun x => u n x - v x) p (volume.restrict Ω) ≠ ∞ :=
      fun n => ((hu n).sub hv).eLpNorm_lt_top.ne
    exact (ENNReal.tendsto_toReal_zero_iff hfin).mp hreal
  · intro h
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact Tendsto.congr' (Eventually.of_forall fun n => (hnorm_eq n).symm) hreal

private theorem rellich_kondrachov_W01p_seq_finset_aux
    {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} [hfact : Fact (1 ≤ p)] (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, MemLp v p (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v x) p
          (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let S : {i // i ∈ s} → ℕ → Lp ℝ p (volume.restrict Ω) := fun i n =>
    (hu_mem i.1 n).1.1.toLp (u i.1 n)
  have hS : ∀ (t : {i // i ∈ s}) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ a : Lp ℝ p (volume.restrict Ω),
        Tendsto (fun n => S t (ψ (σ n))) atTop (𝓝 a) := by
    intro t ψ hψ
    obtain ⟨σ, hσ, v, hv, hlim⟩ :=
      rellich_kondrachov_W01p_seq (d := d) (Ω := Ω) (p := p)
        (u := fun n => u t.1 (ψ n)) (R := R t.1)
        hΩ_open hΩ_bdd hp_one hp_top (fun n => hu_mem t.1 (ψ n))
        (fun n => hu_bdd_fun t.1 (ψ n)) (fun n => hu_bdd_grad t.1 (ψ n))
    refine ⟨σ, hσ, hv.toLp v, ?_⟩
    exact (tendsto_toLp_iff_tendsto_eLpNorm
      (u := fun n => u t.1 (ψ (σ n))) (v := v)
      (fun n => (hu_mem t.1 (ψ (σ n))).1.1) hv).mpr hlim
  obtain ⟨ψ, hψ, hconv⟩ :=
    DifferentialGeometry.exists_strictMono_subseq_forall_tendsto (s := S) hS
  refine ⟨ψ, hψ, ?_⟩
  intro i hi
  let t : {i // i ∈ s} := ⟨i, hi⟩
  obtain ⟨a, ha⟩ := hconv t
  refine ⟨a, Lp.memLp a, ?_⟩
  exact (tendsto_toLp_iff_tendsto_eLpNorm
    (u := fun n => u i (ψ n)) (v := a)
    (fun n => (hu_mem i (ψ n)).1.1) (Lp.memLp a)).mp (by
      simpa [S, t] using ha)

private theorem rellich_kondrachov_W01p_seq_finset
    {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, MemLp v p (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v x) p
          (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  exact rellich_kondrachov_W01p_seq_finset_aux (hfact := ⟨hp_one⟩)
    s hΩ_open hΩ_bdd hp_one hp_top u hu_mem R hu_bdd_fun hu_bdd_grad

theorem rellich_kondrachov_W01p_seq_coordinates
    {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : ι → EuclideanSpace ℝ (Fin d) → ℝ), StrictMono φ ∧
      (∀ i, MemLp (v i) p (volume.restrict Ω)) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v i x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨φ, hφ, h⟩ := rellich_kondrachov_W01p_seq_finset Finset.univ
    hΩ_open hΩ_bdd hp_one hp_top u hu_mem R hu_bdd_fun hu_bdd_grad
  choose v hv ht using fun i => h i (Finset.mem_univ i)
  exact ⟨φ, v, hφ, hv, ht⟩

theorem euclidean_norm_le_sum_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hsum : (∑ i, EuclideanSpace.single i (v i)) = v := by
    ext j
    simp
  calc
    ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := by rw [hsum]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ := by simp only [PiLp.norm_single]

theorem rellich_kondrachov_W01p_seq_euclidean
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (fun x => u n x i) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (fun x => u n x i) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι), StrictMono φ ∧
      MemLp v p (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  obtain ⟨φ, w, hφ, hw, ht⟩ := rellich_kondrachov_W01p_seq_coordinates
    hΩ_open hΩ_bdd hp_one hp_top (fun i n x => u n x i) hu_mem R hu_bdd_fun hu_bdd_grad
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => w i x)
  have hv : MemLp v p (volume.restrict Ω) := MemLp.of_eval_piLp hw
  refine ⟨φ, v, hφ, hv, ?_⟩
  have hbound (n : ℕ) : eLpNorm (fun x => u (φ n) x - v x) p (volume.restrict Ω) ≤
      ∑ i, eLpNorm (fun x => u (φ n) x i - w i x) p (volume.restrict Ω) := by
    have hu : MemLp (u (φ n)) p (volume.restrict Ω) :=
      MemLp.of_eval_piLp (fun i => (hu_mem i (φ n)).1.1)
    have hdiff (i : ι) : AEStronglyMeasurable
        (fun x => u (φ n) x i - w i x) (volume.restrict Ω) :=
      (((hu_mem i (φ n)).1.1).sub (hw i)).aestronglyMeasurable
    calc
      eLpNorm (fun x => u (φ n) x - v x) p (volume.restrict Ω) ≤
          eLpNorm (∑ i, fun x => ‖u (φ n) x i - w i x‖) p (volume.restrict Ω) := by
        apply eLpNorm_mono_real (hu.sub hv).aestronglyMeasurable
        intro x
        simpa only [Finset.sum_apply, Pi.sub_apply, PiLp.sub_apply, v, PiLp.toLp_apply] using
          euclidean_norm_le_sum_norm (u (φ n) x - v x)
      _ ≤ ∑ i, eLpNorm (fun x => ‖u (φ n) x i - w i x‖) p (volume.restrict Ω) :=
        eLpNorm_sum_le hp_one
      _ = _ := by simp only [eLpNorm_norm _ (hdiff _)]
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (fun x => u (φ n) x i - w i x) p
      (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hbound

end DifferentialGeometry.Analysis.Sobolev
