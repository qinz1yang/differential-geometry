/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FiniteMassBoundary
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.ProductHomotopy
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.TangentialDifferential
@[expose] public section
namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal _root_.Topology
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
theorem monotone_helly_selection : ∀ (F : ℕ → ℝ → ℝ) (C : ℝ), (∀ j, Monotone (F j)) → (∀ j t, |F j t| ≤ C) → ∃ (ψ : ℕ → ℕ) (E : Set ℝ), StrictMono ψ ∧ E.Countable ∧ ∀ s ∉ E, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < s ∧ s < b ∧ ∀ᶠ j in atTop, F (ψ j) b - F (ψ j) a < ε := by
  intro F C hmono hbound
  have hK : IsCompact (univ.pi fun _ : ℚ => Icc (-C) C) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, hgK, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun j (q : ℚ) => F j q)
    fun j => mem_univ_pi.mpr fun q => abs_le.mp (hbound j q)
  have hconv : ∀ q : ℚ, Tendsto (fun j => F (ψ j) q) atTop (𝓝 (g q)) :=
    fun q => tendsto_pi_nhds.mp hlim q
  have hgC : ∀ q, g q ≤ C := fun q => (mem_univ_pi.mp hgK q).2
  have hgmono : Monotone g := fun q q' h =>
    le_of_tendsto_of_tendsto' (hconv q) (hconv q') fun j => hmono (ψ j) (Rat.cast_le.mpr h)
  obtain ⟨Fm, hFa, hFb⟩ : ∃ Fm : ℝ → ℝ, (∀ (q : ℚ) (t : ℝ), (q : ℝ) < t → g q ≤ Fm t) ∧
      ∀ (q : ℚ) (t : ℝ), t ≤ q → Fm t ≤ g q := by
    refine ⟨fun t => ⨆ q : {q : ℚ // (q : ℝ) < t}, g q, fun q t h => ?_, fun q t h => ?_⟩
    · exact le_ciSup (f := fun q : {q : ℚ // (q : ℝ) < t} => g q)
        ⟨C, by rintro _ ⟨q', rfl⟩; exact hgC q'⟩ ⟨q, h⟩
    · obtain ⟨q₀, hq₀⟩ := exists_rat_lt t
      have : Nonempty {q : ℚ // (q : ℝ) < t} := ⟨⟨q₀, hq₀⟩⟩
      exact ciSup_le fun q' => hgmono (Rat.cast_le.mp (q'.2.le.trans h))
  have hFm : Monotone Fm := by
    intro t t' h
    rcases h.lt_or_eq with h | rfl
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact (hFb q t hq.le).trans (hFa q t' hq')
    · exact le_rfl
  refine ⟨ψ, {s | ¬ContinuousAt Fm s}, hψ, hFm.countable_not_continuousAt, fun s hs ε hε => ?_⟩
  have hcont : ContinuousAt Fm s := not_not.mp hs
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by linarith)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show s - δ < s by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show s < s + δ / 2 by linarith)
  refine ⟨a, b, ha', hb, ?_⟩
  have h1 : g b ≤ Fm (s + δ / 2) := hFa b _ hb'
  have h2 : Fm a ≤ g a := hFb a a le_rfl
  have h3 := @hδs (s + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h4 := @hδs a (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h3 h4
  have hgab : g b - g a < ε := by linarith [h3.2, h4.1]
  exact ((hconv b).sub (hconv a)).eventually (gt_mem_nhds hgab)
theorem testForm_smooth_cutoff : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U k) (C₀ C₁ : Set (EuclideanSpace ℝ (Fin P))), IsClosed C₀ → IsClosed C₁ → Disjoint C₀ C₁ → ∃ ω' : TestFormOn U k, (∃ N₀ : Set (EuclideanSpace ℝ (Fin P)), IsOpen N₀ ∧ C₀ ⊆ N₀ ∧ ∀ x ∈ N₀, (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0) ∧ (∃ N₁ : Set (EuclideanSpace ℝ (Fin P)), IsOpen N₁ ∧ C₁ ⊆ N₁ ∧ ∀ x ∈ N₁, (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∧ tsupport (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∧ ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
  intro P k U ω C₀ C₁ hC₀ hC₁ hd
  obtain ⟨N₁, hN₁, hCN₁, hN₁C₀⟩ :=
    normal_exists_closure_subset hC₁ hC₀.isOpen_compl hd.subset_compl_left
  obtain ⟨N₀, hN₀, hCN₀, hN₀N₁⟩ :=
    normal_exists_closure_subset hC₀ isClosed_closure.isOpen_compl (subset_compl_comm.mp hN₁C₀)
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isClosed_closure isClosed_closure (subset_compl_iff_disjoint_right.mp hN₀N₁)
  have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  let f : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x
  have hfω : tsupport f ⊆ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
    tsupport_smul_subset_right χ _
  have hf : f ∈ TestFormOn U k :=
    ⟨⟨hχ.smul ω.2.1.1, ω.2.1.2.of_isClosed_subset (isClosed_tsupport f) hfω⟩, hfω.trans ω.2.2⟩
  refine ⟨⟨f, hf⟩, ⟨N₀, hN₀, hCN₀, fun x hx => ?_⟩, ⟨N₁, hN₁, hCN₁, fun x hx => ?_⟩, hfω,
    fun x => ?_⟩
  · change χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0
    rw [(hχ0 x).mp (subset_closure hx), zero_smul]
  · change χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x
    rw [(hχ1 x).mp (subset_closure hx), one_smul]
  · obtain ⟨h0, h1⟩ := hχr (mem_range_self x)
    change euclideanCovectorNorm
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ _
    have hsub : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
        (1 - χ x) • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x :=
      ((sub_smul (1 : ℝ) (χ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)).trans (by rw [one_smul])).symm
    rw [hsub, hsmul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (by linarith)
theorem massOn_iUnion_monotone : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U k) (O : ℕ → Set (EuclideanSpace ℝ (Fin P))), (∀ i, IsOpen (O i)) → Monotone O → T.massOn (⋃ i, O i) = ⨆ i, T.massOn (O i) := by
  intro P k U T O hO hmono
  refine le_antisymm ?_ (iSup_le fun i => T.massOn_mono (subset_iUnion O i))
  refine sSup_le ?_
  rintro r ⟨ω, hω, rfl⟩
  obtain ⟨i, hi⟩ := IsCompact.elim_directed_cover ω.property.1.2 O hO hω.1 hmono.directed_le
  exact le_iSup_of_le i (T.le_massOn ⟨hi, hω.2⟩)
private theorem restriction_cutoff_estimate :
    ∀ (P k : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → ℝ) (a s c : ℝ) (Y S : CurrentOn U k)
      (μ : Measure (EuclideanSpace ℝ (Fin P))) (ω ω' : TestFormOn U k), IsOpen W → W ⊆ U → ContinuousOn φ U →
      a < s → IsRestriction Y {x | x ∈ U ∧ φ x < s} S →
      (∀ (A : Set (EuclideanSpace ℝ (Fin P))) (S' : CurrentOn U k), IsRestriction Y A S' →
        ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U → S'.massOn W' = μ (W' ∩ A)) →
      Y.massOn W < ∞ → (∀ x ∈ U, s ≤ φ x → (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0) →
      tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
        {x | x ∈ W ∧ a < φ x} →
      (∀ x, euclideanCovectorNorm
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ c) →
      |S ω - Y ω'| ≤ c * ((Y.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (Y.massOn {x | x ∈ W ∧ φ x < a}).toReal) := by
  intro P k U W φ a s c Y S μ ω ω' hWo hWU hφ has hS hμ hYW hω' hsupp hnorm
  obtain ⟨-, μ₀, v₀, hrep, hSint⟩ := id hS
  have hYmass : ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U → Y.massOn W' = μ W' := by
    intro W' hW'o hW'U
    have hY : IsRestriction Y univ Y :=
      ⟨MeasurableSet.univ, μ₀, v₀, hrep, fun η => by rw [Measure.restrict_univ]; exact (hrep η).2⟩
    rw [hμ univ Y hY W' hW'o hW'U, inter_univ]
  have hφW : ContinuousOn φ W := hφ.mono hWU
  have hWt : ∀ t : ℝ, IsOpen {x | x ∈ W ∧ φ x < t} := fun t =>
    hφW.isOpen_inter_preimage hWo isOpen_Iio
  have hWtU : ∀ t : ℝ, {x | x ∈ W ∧ φ x < t} ⊆ U := fun t x hx => hWU hx.1
  have hW'' : IsOpen {x | x ∈ W ∧ a < φ x} := hφW.isOpen_inter_preimage hWo isOpen_Ioi
  have hW''U : {x | x ∈ W ∧ a < φ x} ⊆ U := fun x hx => hWU hx.1
  rw [hYmass _ (hWt s) (hWtU s), hYmass _ (hWt a) (hWtU a)]
  have hSY : S ω' = Y ω' := by
    rw [hSint ω', (hrep ω').2]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx0 : (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := by
      by_cases hxU : x ∈ U
      · exact hω' x hxU (not_lt.mp fun hxs => hx ⟨hxU, hxs⟩)
      · exact image_eq_zero_of_notMem_tsupport fun hx' => hxU (ω'.2.2 hx')
    rw [hx0, map_zero]
  have hdisj : Disjoint ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})
      {x | x ∈ W ∧ φ x < a} := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨-, hax⟩, -⟩ ⟨-, hxa⟩
    exact lt_asymm hax hxa
  have hadd : μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s}) + μ {x | x ∈ W ∧ φ x < a} ≤
      μ {x | x ∈ W ∧ φ x < s} := by
    rw [← measure_union hdisj (hWt a).measurableSet]
    refine measure_mono ?_
    rintro x (⟨⟨hxW, -⟩, -, hxs⟩ | ⟨hxW, hxa⟩)
    · exact ⟨hxW, hxs⟩
    · exact ⟨hxW, hxa.trans has⟩
  have hfin : ∀ t : ℝ, μ {x | x ∈ W ∧ φ x < t} < ∞ := fun t => by
    rw [← hYmass _ (hWt t) (hWtU t)]
    exact (Y.massOn_mono fun x hx => hx.1).trans_lt hYW
  have hfinD : μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s}) < ∞ :=
    (le_self_add.trans hadd).trans_lt (hfin s)
  have hreal : (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal ≤
      (μ {x | x ∈ W ∧ φ x < s}).toReal - (μ {x | x ∈ W ∧ φ x < a}).toReal := by
    have h := ENNReal.toReal_mono (hfin s).ne hadd
    rw [ENNReal.toReal_add hfinD.ne (hfin a).ne] at h
    linarith
  have hSmass : S.massOn {x | x ∈ W ∧ a < φ x} ≤
      ENNReal.ofReal (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal := by
    rw [hμ _ S hS _ hW'' hW''U, ENNReal.ofReal_toReal hfinD.ne]
  have hc : 0 ≤ c := (euclideanCovectorNorm_nonneg _).trans (hnorm 0)
  have hbound := DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le P k U {x | x ∈ W ∧ a < φ x} S
    (ω - ω') _ c ENNReal.toReal_nonneg hSmass (by simpa using hsupp) (by simpa using hnorm)
  have hlin : S ω - Y ω' = S (ω - ω') := by
    rw [← hSY]
    exact (S.toAlgebraicCurrent.map_sub ω ω').symm
  rw [hlin]
  calc |S (ω - ω')|
      ≤ (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal * c := hbound
    _ = c * (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal := mul_comm _ _
    _ ≤ c * ((μ {x | x ∈ W ∧ φ x < s}).toReal - (μ {x | x ∈ W ∧ φ x < a}).toReal) :=
      mul_le_mul_of_nonneg_left hreal hc
theorem restriction_weak_limit : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Xj : ℕ → CurrentOn U k) (X : CurrentOn U k) (W : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → ℝ), WeaklyConvergesOn Xj X → IsOpen W → W ⊆ U → (⨆ j, (Xj j).massOn W) < ∞ → ContinuousOn φ U → ∃ (ψ : ℕ → ℕ) (E : Set ℝ), StrictMono ψ ∧ E.Countable ∧ ∀ s ∉ E, ∀ (Rj : ℕ → CurrentOn U k) (R : CurrentOn U k), (∀ j, IsRestriction (Xj (ψ j)) {x | x ∈ U ∧ φ x < s} (Rj j)) → IsRestriction X {x | x ∈ U ∧ φ x < s} R → (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W → Tendsto (fun j => Rj j ω) atTop (𝓝 (R ω))) ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ W → {x | x ∈ U ∧ φ x ≤ s} ⊆ K → WeaklyConvergesOn Rj R) := by
  intro P k U hU Xj X W φ hconv hWo hWU hsup hφ
  have hWt : ∀ t : ℝ, IsOpen {x | x ∈ W ∧ φ x < t} := fun t =>
    (hφ.mono hWU).isOpen_inter_preimage hWo isOpen_Iio
  have hWtW : ∀ t : ℝ, {x | x ∈ W ∧ φ x < t} ⊆ W := fun t x hx => hx.1
  have hXjW : ∀ j, (Xj j).massOn W ≤ ⨆ j, (Xj j).massOn W := fun j =>
    le_iSup (fun j => (Xj j).massOn W) j
  have hXW : X.massOn W < ∞ :=
    calc X.massOn W ≤ liminf (fun j => (Xj j).massOn W) atTop := hconv.massOn_le_liminf W
      _ ≤ limsup (fun j => (Xj j).massOn W) atTop := liminf_le_limsup
      _ ≤ ⨆ j, (Xj j).massOn W := limsup_le_iSup
      _ < ∞ := hsup
  have hXfin : ∀ t, X.massOn {x | x ∈ W ∧ φ x < t} ≠ ∞ := fun t =>
    ((X.massOn_mono (hWtW t)).trans_lt hXW).ne
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℝ, ∀ j t, F j t = ((Xj j).massOn {x | x ∈ W ∧ φ x < t}).toReal :=
    ⟨_, fun _ _ => rfl⟩
  have hFmono : ∀ j, Monotone (F j) := fun j t t' htt' => by
    rw [hF, hF]
    exact ENNReal.toReal_mono (((Xj j).massOn_mono (hWtW t')).trans (hXjW j) |>.trans_lt hsup).ne
      ((Xj j).massOn_mono fun x hx => ⟨hx.1, hx.2.trans_le htt'⟩)
  have hFbound : ∀ j t, |F j t| ≤ (⨆ j, (Xj j).massOn W).toReal := fun j t => by
    rw [hF, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hsup.ne (((Xj j).massOn_mono (hWtW t)).trans (hXjW j))
  obtain ⟨ψ, E, hψ, hE, hHelly⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.monotone_helly_selection F _ hFmono hFbound
  refine ⟨ψ, E, hψ, hE, fun s hs Rj R hRj hR => ?_⟩
  have hmeas : ∀ (Y S : CurrentOn U k) (A : Set (EuclideanSpace ℝ (Fin P))), IsRestriction Y A S →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), ∀ (A' : Set (EuclideanSpace ℝ (Fin P))) (S' : CurrentOn U k),
        IsRestriction Y A' S' → ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U →
          S'.massOn W' = μ (W' ∩ A') := by
    intro Y S A hYS
    obtain ⟨-, μ, v, hrep, -⟩ := hYS
    obtain ⟨μ', -, -, hmass⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction P k U hU Y
      (DifferentialGeometry.Analysis.GeometricMeasure.Currents.massOn_lt_top_of_isMeasureRepresentation P k U hU Y μ v hrep)
    exact ⟨μ', hmass⟩
  have hA : ∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
      Tendsto (fun j => Rj j ω) atTop (𝓝 (R ω)) := by
    intro ω hωW
    obtain ⟨c, hc, hωc⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.TestFormOn.exists_covectorEuclideanNorm_le P k U ω
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2c : 0 < 2 * c + 1 := by linarith
    obtain ⟨δ, hδ, hεδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (2 * c + 1) * δ = ε :=
      ⟨ε / (2 * c + 1), div_pos hε h2c, mul_div_cancel₀ ε h2c.ne'⟩
    obtain ⟨a₀, b₀, ha₀, hb₀, hev⟩ := hHelly s hs δ hδ
    obtain ⟨a₁, ha₁, hXa₁⟩ : ∃ a₁ < s, (X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a₁}).toReal < δ := by
      have hOmono : Monotone fun i : ℕ => {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)} := by
        intro i i' hii' x hx
        refine ⟨hx.1, hx.2.trans_le ?_⟩
        have h0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have h1 : (i : ℝ) ≤ (i' : ℝ) := Nat.cast_le.mpr hii'
        have := one_div_le_one_div_of_le h0 (by linarith : (i : ℝ) + 1 ≤ (i' : ℝ) + 1)
        linarith
      have hUnion : (⋃ i : ℕ, {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) =
          {x | x ∈ W ∧ φ x < s} := by
        ext x
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨i, hxW, hxi⟩
          have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
          exact ⟨hxW, by linarith⟩
        · rintro ⟨hxW, hxs⟩
          obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr hxs)
          exact ⟨i, hxW, by linarith⟩
      have hiU : X.massOn (⋃ i : ℕ, {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) =
          ⨆ i : ℕ, X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)} :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.massOn_iUnion_monotone P k U X
          (fun i : ℕ => {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) (fun i => hWt _) hOmono
      have hreal : (X.massOn {x | x ∈ W ∧ φ x < s}).toReal =
          ⨆ i : ℕ, (X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}).toReal := by
        rw [← hUnion, hiU, ENNReal.toReal_iSup fun i => hXfin _]
      obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show (X.massOn {x | x ∈ W ∧ φ x < s}).toReal - δ <
          ⨆ i : ℕ, (X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}).toReal by
        rw [← hreal]; linarith)
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      exact ⟨s - 1 / ((i : ℝ) + 1), by linarith, by linarith⟩
    obtain ⟨a, ha₀a, ha₁a, has⟩ : ∃ a, a₀ ≤ a ∧ a₁ ≤ a ∧ a < s :=
      ⟨max a₀ a₁, le_max_left _ _, le_max_right _ _, max_lt ha₀ ha₁⟩
    have hφK : ContinuousOn φ (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) :=
      hφ.mono (hωW.trans hWU)
    obtain ⟨ω', ⟨N₀, -, hCN₀, hω'0⟩, ⟨N₁, hN₁, hCN₁, hω'1⟩, hω'supp, hω'norm⟩ :=
      DifferentialGeometry.Analysis.GeometricMeasure.Currents.testForm_smooth_cutoff P k U ω
        (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ φ ⁻¹' Ici s)
        (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ φ ⁻¹' Iic a)
        (hφK.preimage_isClosed_of_isClosed (isClosed_tsupport _) isClosed_Ici)
        (hφK.preimage_isClosed_of_isClosed (isClosed_tsupport _) isClosed_Iic)
        (Set.disjoint_left.mpr fun x hx₀ hx₁ => by
          have h₀ : s ≤ φ x := hx₀.2
          have h₁ : φ x ≤ a := hx₁.2
          linarith)
    have hω'zero : ∀ x ∈ U, s ≤ φ x → (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := by
      intro x _ hx
      by_cases hxK : x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)
      · exact hω'0 x (hCN₀ ⟨hxK, hx⟩)
      · exact image_eq_zero_of_notMem_tsupport fun h => hxK (hω'supp h)
    have hdiff : tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
        {x | x ∈ W ∧ a < φ x} := by
      have h1 : tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
          tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ N₁ᶜ := by
        refine closure_minimal (fun x hx => ⟨?_, fun hxN => hx ?_⟩)
          ((isClosed_tsupport _).inter hN₁.isClosed_compl)
        · by_contra hxK
          apply hx
          rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport hxK,
            image_eq_zero_of_notMem_tsupport fun h => hxK (hω'supp h), sub_zero]
        · rw [Pi.sub_apply, hω'1 x hxN, sub_self]
      intro x hx
      obtain ⟨hxK, hxN⟩ := h1 hx
      exact ⟨hωW hxK, not_le.mp fun hxa => hxN (hCN₁ ⟨hxK, hxa⟩)⟩
    have hnorm : ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
        (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ c := fun x => (hω'norm x).trans (hωc x)
    have hestj : ∀ j, |Rj j ω - Xj (ψ j) ω'| ≤ c * (F (ψ j) s - F (ψ j) a) := by
      intro j
      obtain ⟨μ, hμ⟩ := hmeas _ _ _ (hRj j)
      rw [hF, hF]
      exact restriction_cutoff_estimate P k U W φ a s c (Xj (ψ j)) (Rj j) μ ω ω'
        hWo hWU hφ has (hRj j) hμ ((hXjW (ψ j)).trans_lt hsup) hω'zero hdiff hnorm
    have hest : |R ω - X ω'| ≤ c * ((X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal) := by
      obtain ⟨μ, hμ⟩ := hmeas _ _ _ hR
      exact restriction_cutoff_estimate P k U W φ a s c X R μ ω ω'
        hWo hWU hφ has hR hμ hXW hω'zero hdiff hnorm
    have hXa : (X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal < δ := by
      have : (X.massOn {x | x ∈ W ∧ φ x < a₁}).toReal ≤
          (X.massOn {x | x ∈ W ∧ φ x < a}).toReal :=
        ENNReal.toReal_mono (hXfin a) (X.massOn_mono fun x hx => ⟨hx.1, hx.2.trans_le ha₁a⟩)
      linarith
    have hconvω' : Tendsto (fun j => Xj (ψ j) ω') atTop (𝓝 (X ω')) :=
      (hconv ω').comp hψ.tendsto_atTop
    have hev' : ∀ᶠ j in atTop, |Xj (ψ j) ω' - X ω'| < δ := by
      filter_upwards [Metric.tendsto_nhds.mp hconvω' δ hδ] with j hj
      rwa [Real.dist_eq] at hj
    filter_upwards [hev, hev'] with j hj₁ hj₂
    have hFa : F (ψ j) a₀ ≤ F (ψ j) a := hFmono _ ha₀a
    have hFs : F (ψ j) s ≤ F (ψ j) b₀ := hFmono _ hb₀.le
    have e₁ : c * (F (ψ j) s - F (ψ j) a) ≤ c * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have e₃ : c * ((X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal) ≤ c * δ :=
      mul_le_mul_of_nonneg_left hXa.le hc.le
    have t₁ := abs_sub_le (Rj j ω) (Xj (ψ j) ω') (R ω)
    have t₂ := abs_sub_le (Xj (ψ j) ω') (X ω') (R ω)
    have t₃ : |X ω' - R ω| = |R ω - X ω'| := abs_sub_comm _ _
    rw [Real.dist_eq]
    linarith [hestj j, hest]
  refine ⟨hA, fun K hK hKW hsK => ?_⟩
  intro ω
  obtain ⟨ω'', ⟨N₀, hN₀, hCN₀, hω''0⟩, ⟨N₁, -, hCN₁, hω''1⟩, -, -⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.testForm_smooth_cutoff P k U ω Wᶜ K hWo.isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr hKW)
  have hω''W : tsupport (ω'' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W := by
    refine (closure_minimal ?_ hN₀.isClosed_compl).trans (compl_subset_comm.mp hCN₀)
    intro x hx hxN
    exact hx (hω''0 x hxN)
  have hsame : ∀ (Y S : CurrentOn U k), IsRestriction Y {x | x ∈ U ∧ φ x < s} S →
      S ω'' = S ω := by
    rintro Y S ⟨hAm, μ, v, -, hS⟩
    rw [hS ω, hS ω'']
    exact setIntegral_congr_fun hAm fun x hx =>
      congrArg (v x) (hω''1 x (hCN₁ (hsK ⟨hx.1, hx.2.le⟩)))
  have h := (hA ω'' hω''W).congr fun j => hsame _ _ (hRj j)
  rwa [hsame X R hR] at h
private theorem lipschitzPushforward_apply_eq : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (X : CurrentOn U n) (S : CurrentOn V n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), Differentiable ℝ f → IsLipschitzPushforward X f S → ∀ (ω : TestFormOn V n) (η : TestFormOn U n), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η := by
  intro P Q n U V X S f hf hpush ω η hN
  obtain ⟨M, θ, ξ, L, hT, hX, hL, hS⟩ := hpush
  obtain ⟨N, -, hXN, hη⟩ := hN
  rw [hS, hX η, rectifiableCurrentIntegral]
  refine integral_congr_ae ?_
  have hspt : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ X.support := by
    rw [ae_restrict_iff'₀ hT.nullMeasurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.rectifiable_support_null P n U X M θ ξ hT hX)] with x hx hxM
    by_contra hxX
    exact hx ⟨hxM, hxX⟩
  filter_upwards [hspt, hL, hT.orients] with x hxX hLx hor
  obtain ⟨τ, -, htan, hξ⟩ := hor
  have hτ : L x ∘ τ = fderiv ℝ f x ∘ τ := by
    funext i
    have hline : HasDerivAt (fun t : ℝ => x + t • τ i) (τ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (τ i)).const_add x
    have hDf : HasDerivAt (fun t : ℝ => f (x + t • τ i)) (fderiv ℝ f x (τ i)) 0 :=
      (hf x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact (hLx _ htan (τ i) (Submodule.subset_span ⟨i, rfl⟩)).unique hDf
  rw [hη x (hXN hxX)]
  rcases hξ with hξ | hξ <;> simp [hξ, nVectorPushforward, hτ]
private theorem massOn_le_of_compatible : ∀ (P Q j : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (A : Set (EuclideanSpace ℝ (Fin P))) (Y : CurrentOn V j) (Z : CurrentOn U j) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (c : ℝ), IsOpen U → A ⊆ U → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ A)) → (∀ (ω : TestFormOn V j) (η : TestFormOn U j), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ A ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → Y ω = Z η) → 0 ≤ c → (∀ x, ‖fderiv ℝ f x‖ ≤ c) → ∀ W : Set (EuclideanSpace ℝ (Fin Q)), Y.massOn W ≤ ENNReal.ofReal (c ^ j) * Z.massOn (f ⁻¹' W ∩ U) := by
  intro P Q j U V A Y Z f c hU hAU hf hprop hcompat hc hDf W
  have hsmul : ∀ (t : ℝ) (β : Covector (EuclideanSpace ℝ (Fin P)) j),
      euclideanCovectorNorm (t • β) = |t| * euclideanCovectorNorm β := by
    intro t β
    simp only [euclideanCovectorNorm, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun I _ => by rw [mul_ite, mul_zero]
  apply sSup_le
  rintro _ ⟨ω, hω, rfl⟩
  change ENNReal.ofReal (Y ω) ≤ _
  obtain ⟨η, ζ, N, hN, hAN, hζ, hηζ, hηN, hηsupp⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm P Q j U V A f hU hAU hf hprop ω
  rw [hcompat ω η ⟨N, hN, hAN, hηN⟩]
  have hsupp : tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ⊆ f ⁻¹' W ∩ U :=
    subset_inter (hηsupp.trans (preimage_mono hω.1)) η.property.2
  have hbound : ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ≤ c ^ j := by
    intro x
    rw [hηζ x, hsmul, abs_of_nonneg (hζ x).1]
    calc ζ x * euclideanCovectorNorm
          (((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x))
        ≤ euclideanCovectorNorm
          (((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)) :=
          mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (hζ x).2
      _ ≤ ‖fderiv ℝ f x‖ ^ j * euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)) :=
          DifferentialGeometry.Analysis.GeometricMeasure.Currents.euclideanCovectorNorm_pullback_le P Q j _ _
      _ ≤ c ^ j * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDf x) j) (hω.2 (f x))
            (euclideanCovectorNorm_nonneg _) (pow_nonneg hc j)
      _ = c ^ j := mul_one _
  rcases (pow_nonneg hc j).eq_or_lt with h0 | hpos
  · have hj : j ≠ 0 := by
      rintro rfl
      simp at h0
    have hc0 : c = 0 := (pow_eq_zero_iff hj).mp h0.symm
    have hη0 : η = 0 := by
      apply Subtype.ext
      funext x
      change (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x = 0
      have hpb0 : ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap
          (fderiv ℝ f x) = 0 := by
        ext v
        rw [norm_le_zero_iff.mp ((hDf x).trans hc0.le),
          ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        exact ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).map_coord_zero
          ⟨0, Nat.pos_of_ne_zero hj⟩ rfl
      rw [hηζ x, hpb0, smul_zero]
    rw [hη0, map_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hη₁ : ((c ^ j)⁻¹ • η : TestFormOn U j) ∈ massAdmissibleOn U j (f ⁻¹' W ∩ U) := by
      refine ⟨(tsupport_smul_subset_right (fun _ => (c ^ j)⁻¹)
        (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j)).trans hsupp, fun x => ?_⟩
      change euclideanCovectorNorm ((c ^ j)⁻¹ • (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ≤ 1
      rw [hsmul, abs_of_pos (inv_pos.mpr hpos)]
      calc (c ^ j)⁻¹ * euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x)
          ≤ (c ^ j)⁻¹ * c ^ j := mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    rw [← smul_inv_smul₀ hpos.ne' η, map_smul, smul_eq_mul,
      ENNReal.ofReal_mul (pow_nonneg hc j)]
    gcongr
    exact Z.le_massOn hη₁
private theorem boundary_apply_eq_of_compatible : ∀ (P Q k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (X : CurrentOn U (k + 1)) (S : CurrentOn V (k + 1)) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ (ω : TestFormOn V (k + 1)) (η : TestFormOn U (k + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (k + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) (k + 1)) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η) → ∀ (ω : TestFormOn V k) (η : TestFormOn U k), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S.boundary ω = X.boundary η := by
  intro P Q k U V X S f hf hS ω η ⟨N, hN, hXN, hηN⟩
  rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply]
  refine hS _ _ ⟨N, hN, hXN, fun x hx => ?_⟩
  change extDeriv (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
    (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)
  have hloc : (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =ᶠ[𝓝 x] fun y =>
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f y)).compContinuousLinearMap (fderiv ℝ f y) :=
    Filter.eventually_of_mem (hN.mem_nhds hx) hηN
  rw [hloc.extDeriv_eq]
  exact extDeriv_pullback (ω.property.1.1.differentiable (by simp)).differentiableAt
    hf.contDiffAt (by simp)
theorem smooth_pushforward : ∀ (P Q k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))), IsOpen U → IsOpen V → ∀ (X : CurrentOn U (k + 1)) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), IsIntegerMultiplicity X → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → MapsTo f U V → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn V (k + 1), IsIntegerMultiplicity S ∧ (∀ (ω : TestFormOn V (k + 1)) (η : TestFormOn U (k + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (k + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) (k + 1)) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η) ∧ (∀ (ω : TestFormOn V k) (η : TestFormOn U k), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S.boundary ω = X.boundary η) ∧ ∀ c : ℝ, 0 ≤ c → (∀ x, ‖fderiv ℝ f x‖ ≤ c) → ∀ W : Set (EuclideanSpace ℝ (Fin Q)), S.massOn W ≤ ENNReal.ofReal (c ^ (k + 1)) * X.massOn (f ⁻¹' W ∩ U) ∧ S.boundary.massOn W ≤ ENNReal.ofReal (c ^ k) * X.boundary.massOn (f ⁻¹' W ∩ U) := by
  intro P Q k U V hU hV X f hX hf hfUV hprop
  obtain ⟨S, hSX, hS⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.lipschitz_pushforward_isIntegerMultiplicity P Q (k + 1) U V hU hV X f hX
    (hf.of_le (m := 1) (by exact_mod_cast le_top)).locallyLipschitz.locallyLipschitzOn hfUV hprop
  have h₁ := lipschitzPushforward_apply_eq P Q (k + 1) U V X S f
    (hf.differentiable (by simp)) hSX
  have h₂ := boundary_apply_eq_of_compatible P Q k U V X S f hf h₁
  exact ⟨S, hS, h₁, h₂, fun c hc hDf W =>
    ⟨massOn_le_of_compatible P Q (k + 1) U V X.support S X f c hU
        X.support_subset_domain hf hprop h₁ hc hDf W,
      massOn_le_of_compatible P Q k U V X.support S.boundary X.boundary f c hU
        X.support_subset_domain hf hprop h₂ hc hDf W⟩⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
