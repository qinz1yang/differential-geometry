module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BallExhaustion
public import DifferentialGeometry.Analysis.Integration.Measure.MetricTargetConvergence
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.ComplexCutoff
public import DifferentialGeometry.Topology.Compactness.CountableSubsequence
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
section

section

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem exists_seq_tendsto_ae_nat
    {A : Type*} {X : ℕ → Type*} [MeasurableSpace A] [∀ i, PseudoEMetricSpace (X i)]
    {μ : Measure A} {f : ℕ → ∀ i, A → X i} {g : ∀ i, A → X i}
    (hfg : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  let N : ℕ → ℕ → ℕ := fun i => ExistsSeqTendstoAe.seqTendstoAeSeq (hfg i)
  let T : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup (fun i => N i n)
  let φ : ℕ → ℕ := Nat.rec (T 0) (fun n k => max (T (n + 1)) (k + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (lt_add_one (φ n)).trans_le (le_max_right _ _)
  have hT : ∀ n, T n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hN : ∀ i n, i ≤ n → N i n ≤ φ n := by
    intro i n hin
    exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans (hT n)
  refine ⟨φ, hφ, ae_all_iff.mpr fun i => ?_⟩
  let S : ℕ → Set A := fun n =>
    {z | (2 : ℝ≥0∞)⁻¹ ^ (n + i) ≤ edist (f (φ (n + i)) i z) (g i z)}
  have hS : ∀ n, μ (S n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hb := ExistsSeqTendstoAe.seqTendstoAeSeq_spec (hfg i) (n + i)
      (φ (n + i)) (hN i (n + i) (Nat.le_add_left i n))
    refine hb.trans ?_
    rw [pow_add]
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by norm_num))
  have hsum : (∑' n, μ (S n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hS)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      ENNReal.ofNat_ne_top (n := 2)
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (n + i)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)).comp
      (tendsto_add_atTop_nat i)
  filter_upwards [ae_eventually_notMem hsum] with z hz
  apply (tendsto_add_atTop_iff_nat i).mp
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz, hpow.eventually (Iio_mem_nhds hε)] with n hn hεn
  exact (lt_of_not_ge hn).trans hεn

theorem MeasureTheory.exists_seq_tendsto_ae_of_countable_tendstoInMeasure
    {A I : Type*} {X : I → Type*} [MeasurableSpace A] [Countable I]
    [∀ i, PseudoEMetricSpace (X i)]
    {μ : Measure A} {f : ℕ → ∀ i, A → X i} {g : ∀ i, A → X i}
    (hfg : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    exact ⟨id, strictMono_id, Filter.Eventually.of_forall fun _ i => isEmptyElim i⟩
  | inr hI =>
    let : Encodable I := Encodable.ofCountable I
    let i₀ : I := Classical.choice hI
    let e : ℕ → I := fun n => (Encodable.decode n).getD i₀
    have he : Function.Surjective e := Encodable.surjective_decode_getD I i₀
    obtain ⟨φ, hφ, hlim⟩ := exists_seq_tendsto_ae_nat (fun n => hfg (e n))
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hlim] with z hz i
    obtain ⟨n, rfl⟩ := he i
    exact hz n

end
end
section

section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

theorem exists_seq_tendsto_ae_of_countable_Lp_subseq
    {A I : Type*} {E : I → Type*} [MeasurableSpace A] [Countable I]
    [∀ i, NormedAddCommGroup (E i)] {μ : Measure A} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : ℕ → ∀ i, A → E i)
    (hf : ∀ n i, MemLp (f n i) p μ)
    (hcompact : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ g : A → E i, MemLp g p μ ∧
        Tendsto (fun n => eLpNorm (f (σ (τ n)) i - g) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : ∀ i, A → E i), StrictMono φ ∧
      (∀ i, MemLp (g i) p μ) ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let F : ℕ → ∀ i, Lp (E i) p μ := fun n i => (hf n i).toLp (f n i)
  have hF : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ v : Lp (E i) p μ,
        Tendsto (fun n => F (σ (τ n)) i) atTop (𝓝 v) := by
    intro i σ hσ
    obtain ⟨τ, hτ, g, hg, hlim⟩ := hcompact i σ hσ
    refine ⟨τ, hτ, hg.toLp g, ?_⟩
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => f (σ (τ n)) i) (fun n => hf (σ (τ n)) i) g hg).mpr hlim
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_tendsto_of_countable_coordinatewise_subseq F hF
  choose v hv using hlim
  let g : ∀ i, A → E i := fun i => v i
  have hraw : ∀ i, TendstoInMeasure μ (fun n => f (φ n) i) atTop (g i) := by
    intro i
    exact TendstoInMeasure.congr
      (fun n => (hf (φ n) i).coeFn_toLp) Filter.EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp (hv i))
  obtain ⟨ψ, hψ, hae⟩ := exists_seq_tendsto_ae_of_countable_tendstoInMeasure hraw
  refine ⟨φ ∘ ψ, g, hφ.comp hψ, fun i => Lp.memLp (v i), ?_⟩
  exact hae

end MeasureTheory

end
end

section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_ae_tendsto_subseq_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → X), StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (v x)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (ball 0 1)
  obtain ⟨η, hη, hηone⟩ := exists_contDiff_cutoff_sequence_ball (0 : ℂ) 1
  let f : ℕ → ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n i x => η i.2 (e x) * dist (U n (e x)) (a i.1)
  have hf : ∀ n i, MemLp (f n i) 2 μ := by
    intro n i
    obtain ⟨K, hK⟩ := hU n i.1
    have hcont : Continuous (f n i) :=
      ((hη i.2).1.continuous.comp e.continuous).mul (hK.continuous.comp e.continuous)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hcont.continuousOn
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx => hC x (ball_subset_closedBall hx))
  have hcompact : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemLp g 2 μ ∧
        Tendsto (fun n => eLpNorm (f (σ (τ n)) i - g) 2 μ) atTop (𝓝 0) := by
    intro i σ _
    obtain ⟨τ, g, hτ, hg, hlim⟩ := rellich_kondrachov_seq_complex_cutoff_of_lipschitz
      (hη i.2).1 (hη i.2).2.1 (hη i.2).2.2.1
      (fun n z => dist (U (σ n) z) (a i.1))
      (fun n => hU (σ n) i.1) (fun n => hA (σ n) i.1) (fun n => hB (σ n) i.1)
    exact ⟨τ, hτ, g, hg, hlim⟩
  obtain ⟨φ, g, hφ, _, hfg⟩ := exists_seq_tendsto_ae_of_countable_Lp_subseq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) f hf hcompact
  have hdist : ∀ i, ∀ᵐ x ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (U (φ n) (e x)) (a i)) atTop (𝓝 r) := by
    intro i
    filter_upwards [hfg, ae_restrict_mem measurableSet_ball] with x hx hxball
    have hex : e x ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball_zero_iff, e.norm_map] using hxball
    obtain ⟨j, hj⟩ := (hηone (e x) hex).exists
    refine ⟨g (i, j) x, ?_⟩
    simpa only [f, hj, one_mul] using hx (i, j)
  obtain ⟨v, hv⟩ := ha.exists_ae_tendsto_of_ae_tendsto_dist μ
    (fun n x => U (φ n) (e x)) hdist
  exact ⟨φ, v, hφ, hv⟩

theorem exists_aemeasurable_ae_tendsto_subseq_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → X), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball 0 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (v x)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨φ, v, hφ, hv⟩ := exists_ae_tendsto_subseq_of_dist_energy_bounded ha U hU hA hB
  have hcont : ∀ n, Continuous (U n) := by
    intro n
    apply continuous_iff_continuousAt.mpr
    intro z
    apply ha.tendsto_of_tendsto_dist
    intro i
    obtain ⟨K, hK⟩ := hU n i
    exact hK.continuous.continuousAt
  have hum : ∀ n, AEMeasurable (fun x => U (φ n) (e x)) (volume.restrict (ball 0 1)) :=
    fun n => ((hcont (φ n)).comp e.continuous).measurable.aemeasurable
  exact ⟨φ, v, hφ, aemeasurable_of_tendsto_metrizable_ae' hum hv, hv⟩

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_aemeasurable_ae_tendsto_subseq_complex_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => U (φ n) z) atTop (𝓝 (v z)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨φ, w, hφ, hwm, hw⟩ :=
    exists_aemeasurable_ae_tendsto_subseq_of_dist_energy_bounded ha U hU hA hB
  have hball : e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, e.symm.norm_map]
  have he : MeasurePreserving e.symm (volume.restrict (ball (0 : ℂ) 1))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    simpa only [hball] using e.symm.measurePreserving.restrict_preimage
      (s := ball (0 : EuclideanSpace ℝ (Fin 2)) 1) measurableSet_ball
  refine ⟨φ, w ∘ e.symm, hφ, hwm.comp_quasiMeasurePreserving he.quasiMeasurePreserving, ?_⟩
  change ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (w x)) at hw
  simpa only [Function.comp_apply, e.apply_symm_apply] using he.quasiMeasurePreserving.ae hw

end DifferentialGeometry.Analysis.Sobolev

end
