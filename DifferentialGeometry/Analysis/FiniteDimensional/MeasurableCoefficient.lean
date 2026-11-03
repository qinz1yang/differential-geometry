module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def normingSet (x : H) : Set (StrongDual ℂ H) :=
  {g | g x = (‖x‖ : ℂ) ∧ ‖g‖ ≤ 1}

private lemma normingSet_nonempty (x : H) : (normingSet x).Nonempty := by
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℂ x
  exact ⟨g, hx, hg⟩

private lemma normingSet_closed (x : H) : IsClosed (normingSet x) := by
  have h1 : IsClosed {g : StrongDual ℂ H | g x = (‖x‖ : ℂ)} :=
    isClosed_eq (ContinuousLinearMap.apply ℂ ℂ x).continuous continuous_const
  have h2 : IsClosed {g : StrongDual ℂ H | ‖g‖ ≤ 1} :=
    isClosed_le continuous_norm continuous_const
  exact h1.inter h2

section
variable [ProperSpace (StrongDual ℂ H)]

private lemma normingSet_compact (x : H) : IsCompact (normingSet x) := by
  refine (isCompact_closedBall (0 : StrongDual ℂ H) 1).of_isClosed_subset
    (normingSet_closed x) ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hg.2

private lemma isClosed_exists_norming_close (c : StrongDual ℂ H) (ε : ℝ) :
    IsClosed {x : H | ∃ g ∈ normingSet x, ‖c - g‖ ≤ ε} := by
  apply IsSeqClosed.isClosed
  intro xs x hxs hx
  choose gs hgs hdist using hxs
  have hgs_ball : ∀ n, gs n ∈ Metric.closedBall (0 : StrongDual ℂ H) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hgs n).2
  obtain ⟨g, hgball, φ, hφ, hglim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℂ H) 1).tendsto_subseq hgs_ball
  have hxφ : Tendsto (fun n => xs (φ n)) atTop (𝓝 x) := hx.comp hφ.tendsto_atTop
  have hgxlim : Tendsto (fun n => gs (φ n) (xs (φ n))) atTop (𝓝 (g x)) := by
    have h1 : Tendsto (fun n => ‖gs (φ n) - g‖) atTop (𝓝 0) := by
      simpa using (hglim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (𝓝 g))).norm
    have h2 : Tendsto (fun n => ‖xs (φ n)‖) atTop (𝓝 ‖x‖) := hxφ.norm
    have h3 : Tendsto (fun n => ‖xs (φ n) - x‖) atTop (𝓝 0) := by
      simpa using (hxφ.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))).norm
    have hb : Tendsto (fun n => ‖gs (φ n) - g‖ * ‖xs (φ n)‖ +
        ‖g‖ * ‖xs (φ n) - x‖) atTop (𝓝 0) := by
      simpa using (h1.mul h2).add (tendsto_const_nhds.mul h3)
    have hbound : ∀ n, ‖gs (φ n) (xs (φ n)) - g x‖ ≤
        ‖gs (φ n) - g‖ * ‖xs (φ n)‖ + ‖g‖ * ‖xs (φ n) - x‖ := by
      intro n
      calc
        ‖gs (φ n) (xs (φ n)) - g x‖ =
            ‖(gs (φ n) - g) (xs (φ n)) + g (xs (φ n) - x)‖ := by
          simp [map_sub]
        _ ≤ ‖gs (φ n) - g‖ * ‖xs (φ n)‖ + ‖g‖ * ‖xs (φ n) - x‖ :=
          (norm_add_le _ _).trans (add_le_add ((gs (φ n) - g).le_opNorm _) (g.le_opNorm _))
    have hsqueeze : Tendsto (fun n => ‖gs (φ n) (xs (φ n)) - g x‖) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_zero] using
        (squeeze_zero_norm hbound hb).norm
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [dist_eq_norm] using hsqueeze
  have hnormlim : Tendsto (fun n => ((‖xs (φ n)‖ : ℝ) : ℂ)) atTop
      (𝓝 ((‖x‖ : ℝ) : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto _).comp hxφ.norm
  have hgx : g x = (‖x‖ : ℂ) := by
    apply tendsto_nhds_unique hgxlim
    convert hnormlim using 1
    · ext n
      exact (hgs (φ n)).1
  have hnormg : ‖g‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hgball
  have hdistlim : Tendsto (fun n => ‖c - gs (φ n)‖) atTop (𝓝 ‖c - g‖) :=
    (tendsto_const_nhds.sub hglim).norm
  have hdistg : ‖c - g‖ ≤ ε :=
    le_of_tendsto hdistlim (Eventually.of_forall fun n => hdist (φ n))
  exact ⟨g, ⟨hgx, hnormg⟩, hdistg⟩


end

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

section Selection

private lemma exists_center_zero (u : ℕ → StrongDual ℂ H) (hu : DenseRange u) : ∀ x : H, ∃ m, ∃ g ∈ normingSet x, ‖u m - g‖ ≤ 1 := by
  intro x
  obtain ⟨g, hg⟩ := normingSet_nonempty x
  obtain ⟨m, hm⟩ := DenseRange.exists_dist_lt hu g (by norm_num : (0 : ℝ) < 1 / 2)
  have hm' : ‖u m - g‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using hm.le
  exact ⟨m, g, hg, hm'.trans (by norm_num)⟩

private lemma exists_center_step (u : ℕ → StrongDual ℂ H) (hu : DenseRange u) (n : ℕ) {f : H → ℕ}
    (hf : ∀ x, ∃ g ∈ normingSet x, ‖u (f x) - g‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ x, ∃ m, ∃ g ∈ normingSet x,
      ‖u m - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      ‖u m - u (f x)‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
  intro x
  obtain ⟨g, hg, hdist⟩ := hf x
  obtain ⟨m, hm⟩ := DenseRange.exists_dist_lt hu g (show (0 : ℝ) < (1 / 2) ^ (n + 1) by positivity)
  have hm' : ‖u m - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using hm.le
  refine ⟨m, g, hg, hm', ?_⟩
  calc
    ‖u m - u (f x)‖ ≤ ‖u m - g‖ + ‖g - u (f x)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u m - g) (g - u (f x))
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := by
      exact add_le_add hm' (by simpa [norm_sub_rev] using hdist)
    _ ≤ 3 * (1 / 2 : ℝ) ^ n := by
      have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
      rw [pow_succ]
      nlinarith

end Selection

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

variable {H : Type*} [MeasurableSpace H] [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H] [BorelSpace H]
local instance : ProperSpace H := FiniteDimensional.proper ℂ H
local instance : ProperSpace (StrongDual ℂ H) := FiniteDimensional.proper ℂ (StrongDual ℂ H)
local instance : CompleteSpace (StrongDual ℂ H) := FiniteDimensional.complete ℂ (StrongDual ℂ H)

open scoped Topology

private lemma exists_measurable_norming :
    ∃ g : H → StrongDual ℂ H, Measurable g ∧ ∀ x, g x ∈ normingSet x := by
  classical
  let u : ℕ → StrongDual ℂ H := TopologicalSpace.denseSeq (StrongDual ℂ H)
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq (StrongDual ℂ H)
  let kaux : ∀ n, {f : H → ℕ // ∀ x, ∃ g ∈ normingSet x,
      ‖u (f x) - g‖ ≤ (1 / 2 : ℝ) ^ n} :=
    Nat.rec (motive := fun n => {f : H → ℕ // ∀ x, ∃ g ∈ normingSet x,
        ‖u (f x) - g‖ ≤ (1 / 2 : ℝ) ^ n})
      (let f : H → ℕ := fun x => Nat.find (exists_center_zero u hu x)
       ⟨f, fun x => Nat.find_spec (exists_center_zero u hu x)⟩)
      (fun n ih =>
        let f : H → ℕ := fun x => Nat.find (exists_center_step u hu n ih.2 x)
        ⟨f, fun x => by
          change ∃ g ∈ normingSet x,
            ‖u (Nat.find (exists_center_step u hu n ih.2 x)) - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1)
          obtain ⟨g, hg, hdist, -⟩ := Nat.find_spec (exists_center_step u hu n ih.2 x)
          exact ⟨g, hg, hdist⟩⟩)
  let k : ℕ → H → ℕ := fun n => (kaux n).1
  have hk : ∀ n, Measurable (k n) := by
    intro n
    induction n with
    | zero =>
        have hk0 : k 0 = fun x => Nat.find (exists_center_zero u hu x) := by
          rfl
        rw [hk0]
        exact Measurable.find (f := fun (m : ℕ) (_ : H) => m)
          (fun m => measurable_const)
          (fun m => (isClosed_exists_norming_close (u m) 1).measurableSet)
          (exists_center_zero u hu)
    | succ n ih =>
        have hks : k (n + 1) = fun x =>
            Nat.find (exists_center_step u hu n (kaux n).2 x) := by
          rfl
        rw [hks]
        refine Measurable.find (f := fun (m : ℕ) (_ : H) => m)
          (fun m => measurable_const) (fun m => ?_)
          (exists_center_step u hu n (kaux n).2)
        have h1 : MeasurableSet {x : H | ∃ g ∈ normingSet x,
            ‖u m - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1)} :=
          (isClosed_exists_norming_close (u m) ((1 / 2 : ℝ) ^ (n + 1))).measurableSet
        have hcirc : Measurable fun x : H => u ((kaux n).1 x) :=
          (Measurable.of_discrete (f := u)).comp ih
        have h2 : MeasurableSet {x : H | ‖u m - u ((kaux n).1 x)‖ ≤ 3 * (1 / 2 : ℝ) ^ n} :=
          (measurable_const.sub hcirc).norm measurableSet_Iic
        rw [show {x : H | ∃ g ∈ normingSet x,
              ‖u m - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
              ‖u m - u ((kaux n).1 x)‖ ≤ 3 * (1 / 2 : ℝ) ^ n} =
            {x : H | ∃ g ∈ normingSet x,
              ‖u m - g‖ ≤ (1 / 2 : ℝ) ^ (n + 1)} ∩
            {x : H | ‖u m - u ((kaux n).1 x)‖ ≤ 3 * (1 / 2 : ℝ) ^ n} by
          ext x
          constructor
          · rintro ⟨g, hg, hp, hq⟩
            exact ⟨⟨g, hg, hp⟩, hq⟩
          · rintro ⟨⟨g, hg, hp⟩, hq⟩
            exact ⟨g, hg, hp, hq⟩]
        exact h1.inter h2
  let c : ℕ → H → StrongDual ℂ H := fun n x => u (k n x)
  have hc : ∀ n, Measurable (c n) := by
    intro n
    exact (Measurable.of_discrete (f := u)).comp (hk n)
  have happrox : ∀ n x, ∃ g ∈ normingSet x, ‖c n x - g‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n x
    simpa only [c, k] using (kaux n).2 x
  have hstep : ∀ n x, dist (c n x) (c (n + 1) x) ≤ 3 * (1 / 2 : ℝ) ^ n := by
    intro n x
    have hks : k (n + 1) x =
        Nat.find (exists_center_step u hu n (kaux n).2 x) := rfl
    have hs := Nat.find_spec (exists_center_step u hu n (kaux n).2 x)
    obtain ⟨g, hg, hrest⟩ := hs
    obtain ⟨hclose, hdist⟩ := hrest
    change dist (u (k n x)) (u (k (n + 1) x)) ≤ 3 * (1 / 2 : ℝ) ^ n
    rw [hks, dist_eq_norm, norm_sub_rev]
    exact hdist
  have hcauchy : ∀ x, CauchySeq (fun n => c n x) := by
    intro x
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 3 (by norm_num) (fun n => ?_)
    simpa only [mul_comm] using hstep n x
  have hlim : ∀ x, ∃ y, Tendsto (fun n => c n x) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  let g : H → StrongDual ℂ H := fun x => Classical.choose (hlim x)
  have hglim : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (g x)) :=
    fun x => Classical.choose_spec (hlim x)
  have hgmeas : Measurable g := by
    exact measurable_of_tendsto_metrizable (fun n => hc n)
      (tendsto_pi_nhds.mpr hglim)
  refine ⟨g, hgmeas, ?_⟩
  intro x
  have happrox' : ∀ n, ∃ h ∈ normingSet x, ‖c n x - h‖ ≤ (1 / 2 : ℝ) ^ n :=
    fun n => happrox n x
  choose h hG hdist using happrox'
  have hhlim : Tendsto h atTop (𝓝 (g x)) := by
    have h0 : Tendsto (fun n => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun n => dist (h n) (c n x)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
      simpa only [dist_eq_norm, norm_sub_rev] using hdist n
    have h2 : Tendsto (fun n => dist (c n x) (g x)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hglim x)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h3 : Tendsto (fun n => dist (h n) (c n x) + dist (c n x) (g x)) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact squeeze_zero (fun n => dist_nonneg) (fun n => dist_triangle _ _ _) h3
  exact (normingSet_closed x).mem_of_tendsto hhlim (Eventually.of_forall hG)

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

variable {α H : Type*} [MeasurableSpace α] [MeasurableSpace H]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H] [BorelSpace H]
local instance : ProperSpace H := FiniteDimensional.proper ℂ H
local instance : ProperSpace (H →L[ℂ] H) := FiniteDimensional.proper ℂ (H →L[ℂ] H)

private lemma continuous_eval_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Continuous fun p : (E →L[ℂ] F) × E => p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  have hb : Continuous fun q : (E →L[ℂ] F) × E =>
      ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖ := by fun_prop
  have hb0 : Tendsto (fun q : (E →L[ℂ] F) × E =>
      ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    have h1 : Tendsto (fun q : (E →L[ℂ] F) × E => ‖q.1 - p.1‖) (𝓝 p) (𝓝 0) := by
      simpa using
        ((continuous_fst.sub (continuous_const : Continuous fun _ : (E →L[ℂ] F) × E => p.1)).norm).tendsto p
    have h2 : Continuous fun q : (E →L[ℂ] F) × E => ‖q.2‖ := continuous_snd.norm
    have h3 : Tendsto (fun q : (E →L[ℂ] F) × E => ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using
        ((continuous_snd.sub (continuous_const : Continuous fun _ : (E →L[ℂ] F) × E => p.2)).norm).tendsto p
    simpa using (h1.mul h2.continuousAt).add (tendsto_const_nhds.mul h3)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_) hb0
  calc
    dist (q.1 q.2) (p.1 p.2) = ‖q.1 q.2 - p.1 p.2‖ := dist_eq_norm _ _
    _ = ‖(q.1 - p.1) q.2 + p.1 (q.2 - p.2)‖ := by simp [map_sub]
    _ ≤ ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖ :=
      (norm_add_le _ _).trans (add_le_add ((q.1 - p.1).le_opNorm _) (p.1.le_opNorm _))


theorem exists_measurable_bounded_coefficient
    {α : Type*} [MeasurableSpace α] {ξ w : α → H}
    (hξ : Measurable ξ) (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z, ‖w z‖ ≤ C * ‖ξ z‖) :
    ∃ A : α → H →L[ℂ] H, Measurable A ∧
      (∀ z, A z (ξ z) = w z) ∧ ∀ z, ‖A z‖ ≤ C := by
  classical
  obtain ⟨g, hg, hgm⟩ := exists_measurable_norming (H := H)
  let A : α → H →L[ℂ] H := fun z =>
    (((‖ξ z‖ : ℝ) : ℂ)⁻¹) • (g (ξ z)).smulRight (w z)
  have hAmeas : Measurable A := by
    have hscalar : Measurable fun z => (((‖ξ z‖ : ℝ) : ℂ)⁻¹) := by
      exact (Complex.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp hξ)).inv
    have hsm : Measurable fun z => (g (ξ z)).smulRight (w z) := by
      have hsmL : Measurable fun z =>
          ContinuousLinearMap.smulRightL ℂ H H (g (ξ z)) :=
        (ContinuousLinearMap.smulRightL ℂ H H).measurable.comp (hg.comp hξ)
      have hjoint : Measurable fun p : (H →L[ℂ] (H →L[ℂ] H)) × H => p.1 p.2 :=
        continuous_eval_clm.measurable
      have hpair : Measurable fun z =>
          (ContinuousLinearMap.smulRightL ℂ H H (g (ξ z)), w z) :=
        hsmL.prodMk hw
      change Measurable fun z =>
        (ContinuousLinearMap.smulRightL ℂ H H (g (ξ z))) (w z)
      exact hjoint.comp hpair
    change Measurable ((fun z => (((‖ξ z‖ : ℝ) : ℂ)⁻¹)) •
      fun z => (g (ξ z)).smulRight (w z))
    exact hscalar.smul hsm
  refine ⟨A, hAmeas, ?_, ?_⟩
  · intro z
    by_cases hx : ξ z = 0
    · have hw0 : w z = 0 := by
        have h := hbound z
        rw [hx, norm_zero, mul_zero] at h
        exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      simp [A, hx, hw0]
    · have hxnorm : (((‖ξ z‖ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hx
      calc
        A z (ξ z) = (((‖ξ z‖ : ℝ) : ℂ)⁻¹) •
            ((g (ξ z) (ξ z)) • w z) := by
          simp [A, smul_apply, ContinuousLinearMap.smulRight_apply]
        _ = ((((‖ξ z‖ : ℝ) : ℂ)⁻¹) * ((‖ξ z‖ : ℝ) : ℂ)) • w z := by
          rw [(hgm (ξ z)).1, smul_smul]
        _ = w z := by
          rw [inv_mul_cancel₀ hxnorm, one_smul]
  · intro z
    by_cases hx : ξ z = 0
    · have hw0 : w z = 0 := by
        have h := hbound z
        rw [hx, norm_zero, mul_zero] at h
        exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      simp [A, hx, hw0, hC]
    · have hxnorm : (((‖ξ z‖ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hx
      have hgx : ‖g (ξ z)‖ ≤ 1 := (hgm (ξ z)).2
      calc
        ‖A z‖ = ‖(((‖ξ z‖ : ℝ) : ℂ)⁻¹) •
            (g (ξ z)).smulRight (w z)‖ := rfl
        _ = ‖(((‖ξ z‖ : ℝ) : ℂ)⁻¹)‖ *
            ‖(g (ξ z)).smulRight (w z)‖ := norm_smul _ _
        _ = (‖ξ z‖)⁻¹ * (‖g (ξ z)‖ * ‖w z‖) := by
          rw [norm_inv, ContinuousLinearMap.norm_smulRight_apply]
          simp only [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _)]
        _ ≤ (‖ξ z‖)⁻¹ * (1 * (C * ‖ξ z‖)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hgx (hbound z) (norm_nonneg _) (by norm_num))
            (inv_nonneg.mpr (norm_nonneg _))
        _ = C := by
          have hxnorm' : ‖ξ z‖ ≠ 0 := norm_ne_zero_iff.mpr hx
          field_simp [hxnorm']

end DifferentialGeometry.Analysis
