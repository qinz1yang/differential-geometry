module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.InverseGram.IteratedJetLipschitz

@[expose] public section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def HasChartJetContDiff
    (α : M) (F : SmoothRiemannianMetric I M → E → ℝ) : Prop :=
  ∀ g : SmoothRiemannianMetric I M,
    ContDiffOn ℝ ∞ (F g) (interior (extChartAt I α).target)

def HasChartJetBound
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (K : Set E)
    (F : SmoothRiemannianMetric I M → E → ℝ) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ m : ℕ, m ≤ N →
    ‖iteratedFDerivWithin ℝ m (F g₁) (interior (extChartAt I α).target) y‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ m (F g₂) (interior (extChartAt I α).target) y‖ ≤ B

def HasChartJetLip
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (K : Set E)
    (F : SmoothRiemannianMetric I M → E → ℝ) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
    ‖iteratedFDerivWithin ℝ N (fun z => F g₁ z - F g₂ z)
        (interior (extChartAt I α).target) y‖ ≤
      C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α
        (interior (extChartAt I α).target) y

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.congr
    {α : M} {F F' : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetContDiff (I := I) (M := M) α F)
    (hFF' : ∀ g, F g = F' g) :
    HasChartJetContDiff (I := I) (M := M) α F' := by
  intro g
  rw [← hFF' g]
  exact hF g

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.congr
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F F' : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetBound g₁ g₂ α K F)
    (hFF' : ∀ g, F g = F' g) :
    HasChartJetBound g₁ g₂ α K F' := by
  intro N
  obtain ⟨B, hB_nn, hB⟩ := hF N
  refine ⟨B, hB_nn, fun y hy m hm => ?_⟩
  rw [← hFF' g₁, ← hFF' g₂]
  exact hB y hy m hm

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.congr
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F F' : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : HasChartJetLip g₁ g₂ α K F d)
    (hFF' : ∀ g, F g = F' g) :
    HasChartJetLip g₁ g₂ α K F' d := by
  intro N
  obtain ⟨C, hC_pos, hC⟩ := hF N
  refine ⟨C, hC_pos, fun y hy => ?_⟩
  rw [← hFF' g₁, ← hFF' g₂]
  exact hC y hy

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.of_le
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d d' : ℕ} (hd : d ≤ d')
    (hF : HasChartJetLip g₁ g₂ α K F d) :
    HasChartJetLip g₁ g₂ α K F d' := by
  intro N
  obtain ⟨C, hC_pos, hC⟩ := hF N
  refine ⟨C, hC_pos, fun y hy => (hC y hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
  exact InverseGram.chartGramJetDiffSeminormSum_mono (I := I) (M := M) (by omega) g₁ g₂ α _ y

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.const_smul
    {α : M} {F : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetContDiff (I := I) (M := M) α F) (c : ℝ) :
    HasChartJetContDiff (I := I) (M := M) α (fun g => fun z => c * F g z) := by
  intro g
  exact contDiffOn_const.mul (hF g)

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.const_smul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ}
    (hcont : HasChartJetContDiff (I := I) (M := M) α F)
    (hF : HasChartJetBound g₁ g₂ α K F) (c : ℝ) :
    HasChartJetBound g₁ g₂ α K (fun g => fun z => c * F g z) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  have hsmul : ∀ (g : SmoothRiemannianMetric I M) (m : ℕ) {y : E}, y ∈ s →
      iteratedFDerivWithin ℝ m (fun z => c * F g z) s y =
        c • iteratedFDerivWithin ℝ m (F g) s y := by
    intro g m y hy
    have hfun : (fun z => c * F g z) = (c • F g) := by funext z; rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact iteratedFDerivWithin_const_smul_apply
      (((hcont g).contDiffWithinAt hy).of_le (by exact_mod_cast le_top))
      hs_open.uniqueDiffOn hy
  intro N
  obtain ⟨B, hB_nn, hB⟩ := hF N
  refine ⟨|c| * B, mul_nonneg (abs_nonneg _) hB_nn, fun y hy m hm => ?_⟩
  have hyS : y ∈ s := hKsub hy
  obtain ⟨hB1, hB2⟩ := hB y hy m hm
  constructor
  · rw [hsmul g₁ m hyS]
    refine (norm_smul_le c _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hB1 (abs_nonneg _)
  · rw [hsmul g₂ m hyS]
    refine (norm_smul_le c _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hB2 (abs_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.const_smul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hcont : HasChartJetContDiff (I := I) (M := M) α F)
    (hF : HasChartJetLip g₁ g₂ α K F d) (c : ℝ) :
    HasChartJetLip g₁ g₂ α K (fun g => fun z => c * F g z) d := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  have hsmul : ∀ (g : SmoothRiemannianMetric I M) (m : ℕ) {y : E}, y ∈ s →
      iteratedFDerivWithin ℝ m (fun z => c * F g z) s y =
        c • iteratedFDerivWithin ℝ m (F g) s y := by
    intro g m y hy
    have hfun : (fun z => c * F g z) = (c • F g) := by funext z; rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact iteratedFDerivWithin_const_smul_apply
      (((hcont g).contDiffWithinAt hy).of_le (by exact_mod_cast le_top))
      hs_open.uniqueDiffOn hy
  intro N
  obtain ⟨C, hC_pos, hC⟩ := hF N
  refine ⟨|c| * C + 1, by positivity, fun y hy => ?_⟩
  have hyS : y ∈ s := hKsub hy
  have hdiff : (fun z => c * F g₁ z - c * F g₂ z) =
      (c • (fun w => F g₁ w - F g₂ w)) := by
    funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff,
    iteratedFDerivWithin_const_smul_apply
      ((((hcont g₁).sub (hcont g₂)).contDiffWithinAt hyS).of_le
        (by exact_mod_cast le_top)) hs_open.uniqueDiffOn hyS]
  refine (norm_smul_le c _).trans ?_
  rw [Real.norm_eq_abs]
  have hsem_nn : 0 ≤ InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y :=
    InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + d) g₁ g₂ α s y
  calc |c| * ‖iteratedFDerivWithin ℝ N (fun w => F g₁ w - F g₂ w) s y‖
      ≤ |c| * (C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y) :=
        mul_le_mul_of_nonneg_left (hC y hy) (abs_nonneg _)
    _ = (|c| * C) * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y := by ring
    _ ≤ (|c| * C + 1) *
          InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y := by
        refine mul_le_mul_of_nonneg_right ?_ hsem_nn; linarith

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.add
    {α : M} {F G : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetContDiff (I := I) (M := M) α F)
    (hG : HasChartJetContDiff (I := I) (M := M) α G) :
    HasChartJetContDiff (I := I) (M := M) α (fun g => fun z => F g z + G g z) := by
  intro g
  exact (hF g).add (hG g)

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.add
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F G : SmoothRiemannianMetric I M → E → ℝ}
    (hcontF : HasChartJetContDiff (I := I) (M := M) α F)
    (hcontG : HasChartJetContDiff (I := I) (M := M) α G)
    (hF : HasChartJetBound g₁ g₂ α K F) (hG : HasChartJetBound g₁ g₂ α K G) :
    HasChartJetBound g₁ g₂ α K (fun g => fun z => F g z + G g z) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨BF, hBF_nn, hBF⟩ := hF N
  obtain ⟨BG, hBG_nn, hBG⟩ := hG N
  refine ⟨BF + BG, by linarith, fun y hy m hm => ?_⟩
  have hyS : y ∈ s := hKsub hy
  obtain ⟨hBF1, hBF2⟩ := hBF y hy m hm
  obtain ⟨hBG1, hBG2⟩ := hBG y hy m hm
  have haddF : iteratedFDerivWithin ℝ m (fun z => F g₁ z + G g₁ z) s y =
      iteratedFDerivWithin ℝ m (F g₁) s y + iteratedFDerivWithin ℝ m (G g₁) s y :=
    iteratedFDerivWithin_add_apply (((hcontF g₁).contDiffWithinAt hyS).of_le
      (by exact_mod_cast le_top)) (((hcontG g₁).contDiffWithinAt hyS).of_le
      (by exact_mod_cast le_top)) hs_open.uniqueDiffOn hyS
  have haddG : iteratedFDerivWithin ℝ m (fun z => F g₂ z + G g₂ z) s y =
      iteratedFDerivWithin ℝ m (F g₂) s y + iteratedFDerivWithin ℝ m (G g₂) s y :=
    iteratedFDerivWithin_add_apply (((hcontF g₂).contDiffWithinAt hyS).of_le
      (by exact_mod_cast le_top)) (((hcontG g₂).contDiffWithinAt hyS).of_le
      (by exact_mod_cast le_top)) hs_open.uniqueDiffOn hyS
  refine ⟨?_, ?_⟩
  · rw [haddF]; exact (norm_add_le _ _).trans (add_le_add hBF1 hBG1)
  · rw [haddG]; exact (norm_add_le _ _).trans (add_le_add hBF2 hBG2)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.add
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F G : SmoothRiemannianMetric I M → E → ℝ} {dF dG : ℕ}
    (hcontF : HasChartJetContDiff (I := I) (M := M) α F)
    (hcontG : HasChartJetContDiff (I := I) (M := M) α G)
    (hF : HasChartJetLip g₁ g₂ α K F dF) (hG : HasChartJetLip g₁ g₂ α K G dG) :
    HasChartJetLip g₁ g₂ α K (fun g => fun z => F g z + G g z) (max dF dG) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  have hF' := hF.of_le (le_max_left dF dG)
  have hG' := hG.of_le (le_max_right dF dG)
  intro N
  obtain ⟨CF, hCF_pos, hCF⟩ := hF' N
  obtain ⟨CG, hCG_pos, hCG⟩ := hG' N
  refine ⟨CF + CG, by linarith, fun y hy => ?_⟩
  have hyS : y ∈ s := hKsub hy
  have hdiff : (fun z => (F g₁ z + G g₁ z) - (F g₂ z + G g₂ z)) =
      (fun z => (fun w => F g₁ w - F g₂ w) z + (fun w => G g₁ w - G g₂ w) z) := by
    funext z; ring
  rw [hdiff]
  have hadd : iteratedFDerivWithin ℝ N
        (fun z => (fun w => F g₁ w - F g₂ w) z + (fun w => G g₁ w - G g₂ w) z) s y =
      iteratedFDerivWithin ℝ N (fun w => F g₁ w - F g₂ w) s y +
        iteratedFDerivWithin ℝ N (fun w => G g₁ w - G g₂ w) s y :=
    iteratedFDerivWithin_add_apply
      ((((hcontF g₁).sub (hcontF g₂)).contDiffWithinAt hyS).of_le
        (by exact_mod_cast le_top))
      ((((hcontG g₁).sub (hcontG g₂)).contDiffWithinAt hyS).of_le
        (by exact_mod_cast le_top)) hs_open.uniqueDiffOn hyS
  rw [hadd]
  have hsem_nn : 0 ≤
      InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y :=
    InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (hCF y hy) (hCG y hy)).trans ?_
  rw [← add_mul]

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.mul
    {α : M} {F G : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetContDiff (I := I) (M := M) α F)
    (hG : HasChartJetContDiff (I := I) (M := M) α G) :
    HasChartJetContDiff (I := I) (M := M) α (fun g => fun z => F g z * G g z) := by
  intro g
  exact (hF g).mul (hG g)

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.mul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F G : SmoothRiemannianMetric I M → E → ℝ}
    (hcontF : HasChartJetContDiff (I := I) (M := M) α F)
    (hcontG : HasChartJetContDiff (I := I) (M := M) α G)
    (hF : HasChartJetBound g₁ g₂ α K F) (hG : HasChartJetBound g₁ g₂ α K G) :
    HasChartJetBound g₁ g₂ α K (fun g => fun z => F g z * G g z) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨BF, hBF_nn, hBF⟩ := hF N
  obtain ⟨BG, hBG_nn, hBG⟩ := hG N
  refine ⟨2 ^ N * (BF * BG), by positivity, fun y hy m hm => ?_⟩
  have hyS : y ∈ s := hKsub hy
  have hprod : ∀ g : SmoothRiemannianMetric I M,
      (∀ k, k ≤ m → ‖iteratedFDerivWithin ℝ k (F g) s y‖ ≤ BF) →
      (∀ k, k ≤ m → ‖iteratedFDerivWithin ℝ k (G g) s y‖ ≤ BG) →
      ‖iteratedFDerivWithin ℝ m (fun z => F g z * G g z) s y‖ ≤ 2 ^ N * (BF * BG) := by
    intro g hFb hGb
    refine (norm_iteratedFDerivWithin_mul_le (hcontF g) (hcontG g)
      hs_open.uniqueDiffOn hyS (by exact_mod_cast le_top)).trans ?_
    refine (Finset.sum_le_sum (g := fun k => (m.choose k : ℝ) * BF * BG)
      (fun k hk => ?_)).trans ?_
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hFb k hkm) (by positivity))
        (hGb (m - k) (Nat.sub_le m k)) (norm_nonneg _) ?_
      exact mul_nonneg (by positivity) hBF_nn
    · rw [← Finset.sum_mul]
      have hsum : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * BF) =
          2 ^ m * BF := by
        rw [← Finset.sum_mul]
        congr 1
        calc (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ))
            = ((∑ k ∈ Finset.range (m + 1), m.choose k : ℕ) : ℝ) := by push_cast; rfl
          _ = ((2 ^ m : ℕ) : ℝ) := by rw [Nat.sum_range_choose]
          _ = 2 ^ m := by push_cast; ring
      rw [hsum]
      have h2m : (2 : ℝ) ^ m ≤ 2 ^ N := by
        refine pow_le_pow_right₀ (by norm_num) hm
      have : 2 ^ m * BF * BG ≤ 2 ^ N * (BF * BG) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2m (mul_nonneg hBF_nn hBG_nn)
      exact this
  constructor
  · exact hprod g₁ (fun k hk => (hBF y hy k (hk.trans hm)).1)
      (fun k hk => (hBG y hy k (hk.trans hm)).1)
  · exact hprod g₂ (fun k hk => (hBF y hy k (hk.trans hm)).2)
      (fun k hk => (hBG y hy k (hk.trans hm)).2)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.seminorm_le
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : HasChartJetLip g₁ g₂ α K F d) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      iteratedFDerivSeminorm N (fun z => F g₁ z - F g₂ z)
          (interior (extChartAt I α).target) y ≤
        C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hper : ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ l (fun z => F g₁ z - F g₂ z) s y‖ ≤
        C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (l + d) g₁ g₂ α s y :=
    fun l => hF l
  choose Cl hCl_pos hCl using hper
  refine ⟨∑ l ∈ Finset.range (N + 1), Cl l, ?_, fun y hy => ?_⟩
  · refine Finset.sum_pos (fun l _ => hCl_pos l) ⟨0, Finset.mem_range.mpr (by omega)⟩
  · have hsem_nn : 0 ≤ InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y :=
      InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + d) g₁ g₂ α s y
    unfold iteratedFDerivSeminorm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine (hCl l y hy).trans ?_
    have hmono : InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (l + d) g₁ g₂ α s y ≤
        InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α s y :=
      InverseGram.chartGramJetDiffSeminormSum_mono (I := I) (M := M) (by omega) g₁ g₂ α s y
    exact mul_le_mul_of_nonneg_left hmono (hCl_pos l).le

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.mul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F G : SmoothRiemannianMetric I M → E → ℝ} {dF dG : ℕ}
    (hcontF : HasChartJetContDiff (I := I) (M := M) α F)
    (hcontG : HasChartJetContDiff (I := I) (M := M) α G)
    (hboundF : HasChartJetBound g₁ g₂ α K F)
    (hboundG : HasChartJetBound g₁ g₂ α K G)
    (hF : HasChartJetLip g₁ g₂ α K F dF) (hG : HasChartJetLip g₁ g₂ α K G dG) :
    HasChartJetLip g₁ g₂ α K (fun g => fun z => F g z * G g z) (max dF dG) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  have hF' := hF.of_le (le_max_left dF dG)
  have hG' := hG.of_le (le_max_right dF dG)
  intro N
  obtain ⟨BF, hBF_nn, hBF⟩ := hboundF N
  obtain ⟨BG, hBG_nn, hBG⟩ := hboundG N
  set B : ℝ := max BF BG with hB_def
  have hB_nn : 0 ≤ B := le_max_of_le_left hBF_nn
  obtain ⟨CF, hCF_pos, hCF⟩ := hF'.seminorm_le N
  obtain ⟨CG, hCG_pos, hCG⟩ := hG'.seminorm_le N
  refine ⟨2 ^ N * B * (CF + CG) + 1, by positivity, fun y hy => ?_⟩
  have hyS : y ∈ s := hKsub hy
  have hbnd := norm_iteratedFDerivWithin_two_prod_sub_le (s := s) hs_open
    (hcontF g₁) (hcontG g₁) (hcontF g₂) (hcontG g₂)
    hKsub N
    (fun y' hy' m hm => le_trans (hBG y' hy' m hm).1 (le_max_right _ _))
    (fun y' hy' m hm => le_trans (hBF y' hy' m hm).2 (le_max_left _ _))
    hy
  refine hbnd.trans ?_
  have hsem_nn : 0 ≤
      InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y :=
    InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y
  have hF_le : iteratedFDerivSeminorm N (fun z => F g₁ z - F g₂ z) s y ≤
      CF * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y := by
    refine (hCF y hy).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCF_pos.le
    exact InverseGram.chartGramJetDiffSeminormSum_mono (I := I) (M := M)
      (by omega) g₁ g₂ α s y
  have hG_le : iteratedFDerivSeminorm N (fun z => G g₁ z - G g₂ z) s y ≤
      CG * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y := by
    refine (hCG y hy).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCG_pos.le
    exact InverseGram.chartGramJetDiffSeminormSum_mono (I := I) (M := M)
      (by omega) g₁ g₂ α s y
  calc 2 ^ N * B *
        (iteratedFDerivSeminorm N (fun z => F g₁ z - F g₂ z) s y +
          iteratedFDerivSeminorm N (fun z => G g₁ z - G g₂ z) s y)
      ≤ 2 ^ N * B *
          (CF * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y +
            CG * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y) :=
        mul_le_mul_of_nonneg_left (add_le_add hF_le hG_le) (by positivity)
    _ = (2 ^ N * B * (CF + CG)) *
          InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y := by ring
    _ ≤ (2 ^ N * B * (CF + CG) + 1) *
          InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + max dF dG) g₁ g₂ α s y := by
        refine mul_le_mul_of_nonneg_right ?_ hsem_nn; linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.partialDeriv
    {α : M} {F : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetContDiff (I := I) (M := M) α F)
    (i : Fin (Module.finrank ℝ E)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g)) := by
  intro g
  exact partialDeriv_contDiffOn_of_isOpen isOpen_interior (hF g) i

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.partialDeriv
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ}
    (hcont : HasChartJetContDiff (I := I) (M := M) α F)
    (hF : HasChartJetBound g₁ g₂ α K F)
    (i : Fin (Module.finrank ℝ E)) :
    HasChartJetBound g₁ g₂ α K
      (fun g => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g)) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨B, hB_nn, hB⟩ := hF (N + 1)
  refine ⟨‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * B,
    mul_nonneg (norm_nonneg _) hB_nn, fun y hy m hm => ?_⟩
  have hyS : y ∈ s := hKsub hy
  obtain ⟨hB1, hB2⟩ := hB y hy (m + 1) (by omega)
  refine ⟨?_, ?_⟩
  · refine (norm_iteratedFDerivWithin_partialDeriv_le hs_open (hcont g₁) i m hyS).trans ?_
    exact mul_le_mul_of_nonneg_left hB1 (norm_nonneg _)
  · refine (norm_iteratedFDerivWithin_partialDeriv_le hs_open (hcont g₂) i m hyS).trans ?_
    exact mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.partialDeriv
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hcont : HasChartJetContDiff (I := I) (M := M) α F)
    (hF : HasChartJetLip g₁ g₂ α K F d)
    (i : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K
      (fun g => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g))
      (d + 1) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨C, hC_pos, hC⟩ := hF (N + 1)
  refine ⟨‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * C + 1, by positivity, fun y hy => ?_⟩
  have hyS : y ∈ s := hKsub hy
  have hEqOn : EqOn
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g₁) z -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g₂) z)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
        (fun z => F g₁ z - F g₂ z)) s :=
    partialDeriv_sub_eqOn hs_open (hcont g₁) (hcont g₂) i
  rw [iteratedFDerivWithin_congr hEqOn hyS N]
  refine (norm_iteratedFDerivWithin_partialDeriv_le hs_open
    ((hcont g₁).sub (hcont g₂)) i N hyS).trans ?_
  have hsem_nn : 0 ≤
      InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + (d + 1)) g₁ g₂ α s y :=
    InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + (d + 1)) g₁ g₂ α s y
  have hN1d : N + 1 + d = N + (d + 1) := by omega
  calc ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ *
          ‖iteratedFDerivWithin ℝ (N + 1) (fun z => F g₁ z - F g₂ z) s y‖
      ≤ ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ *
          (C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 1 + d) g₁ g₂ α s y) :=
        mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)
    _ = (‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * C) *
          InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + (d + 1)) g₁ g₂ α s y := by
        rw [hN1d]; ring
    _ ≤ (‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ * C + 1) *
          InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + (d + 1)) g₁ g₂ α s y := by
        refine mul_le_mul_of_nonneg_right ?_ hsem_nn; linarith

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetContDiff.sum
    {α : M} {ι : Type*} (u : Finset ι)
    {F : ι → SmoothRiemannianMetric I M → E → ℝ}
    (hF : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => fun z => ∑ j ∈ u, F j g z) := by
  classical
  induction u using Finset.induction with
  | empty =>
    intro g
    simpa only [Finset.sum_empty] using
      (contDiffOn_const (c := (0 : ℝ)) :
        ContDiffOn ℝ ∞ (fun _ : E => (0 : ℝ)) (interior (extChartAt I α).target))
  | insert a u ha ih =>
    have hhead : HasChartJetContDiff (I := I) (M := M) α (F a) :=
      hF a (Finset.mem_insert_self a u)
    have htail : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j) :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hsum := hhead.add (ih htail)
    have hsumeq : (fun g => fun z => ∑ j ∈ insert a u, F j g z) =
        (fun g => fun z => F a g z + (∑ j ∈ u, F j g z)) := by
      funext g z; rw [Finset.sum_insert ha]
    rw [hsumeq]
    exact hsum

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetBound.sum
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {ι : Type*} (u : Finset ι)
    {F : ι → SmoothRiemannianMetric I M → E → ℝ}
    (hcont : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j))
    (hF : ∀ j ∈ u, HasChartJetBound g₁ g₂ α K (F j)) :
    HasChartJetBound g₁ g₂ α K (fun g => fun z => ∑ j ∈ u, F j g z) := by
  classical
  induction u using Finset.induction with
  | empty =>
    intro N
    refine ⟨0, le_rfl, fun y hy m hm => ?_⟩
    simp only [Finset.sum_empty]
    constructor <;>
      · rw [iteratedFDerivWithin_fun_zero]; simp
  | insert a u ha ih =>
    have hheadcont : HasChartJetContDiff (I := I) (M := M) α (F a) :=
      hcont a (Finset.mem_insert_self a u)
    have htailcont : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j) :=
      fun j hj => hcont j (Finset.mem_insert_of_mem hj)
    have hheadbound : HasChartJetBound g₁ g₂ α K (F a) :=
      hF a (Finset.mem_insert_self a u)
    have htailbound : ∀ j ∈ u, HasChartJetBound g₁ g₂ α K (F j) :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have htail := ih htailcont htailbound
    have htailcont' : HasChartJetContDiff (I := I) (M := M) α
        (fun g => fun z => ∑ j ∈ u, F j g z) := HasChartJetContDiff.sum u htailcont
    have hsum := HasChartJetBound.add hKsub hheadcont htailcont' hheadbound htail
    have hsumeq : (fun g => fun z => ∑ j ∈ insert a u, F j g z) =
        (fun g => fun z => F a g z + (∑ j ∈ u, F j g z)) := by
      funext g z; rw [Finset.sum_insert ha]
    rw [hsumeq]
    exact hsum

omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.sum
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {ι : Type*} (u : Finset ι)
    {F : ι → SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hcont : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j))
    (hF : ∀ j ∈ u, HasChartJetLip g₁ g₂ α K (F j) d) :
    HasChartJetLip g₁ g₂ α K (fun g => fun z => ∑ j ∈ u, F j g z) d := by
  classical
  induction u using Finset.induction with
  | empty =>
    intro N
    refine ⟨1, one_pos, fun y hy => ?_⟩
    simp only [Finset.sum_empty, sub_self]
    rw [iteratedFDerivWithin_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg one_pos.le
      (InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + d) g₁ g₂ α _ y)
  | insert a u ha ih =>
    have hheadcont : HasChartJetContDiff (I := I) (M := M) α (F a) :=
      hcont a (Finset.mem_insert_self a u)
    have htailcont : ∀ j ∈ u, HasChartJetContDiff (I := I) (M := M) α (F j) :=
      fun j hj => hcont j (Finset.mem_insert_of_mem hj)
    have hheadlip : HasChartJetLip g₁ g₂ α K (F a) d :=
      hF a (Finset.mem_insert_self a u)
    have htaillip : ∀ j ∈ u, HasChartJetLip g₁ g₂ α K (F j) d :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have htail := ih htailcont htaillip
    have htailcont' : HasChartJetContDiff (I := I) (M := M) α
        (fun g => fun z => ∑ j ∈ u, F j g z) := HasChartJetContDiff.sum u htailcont
    have hsum := HasChartJetLip.add hKsub hheadcont htailcont' hheadlip htail
    have hsumeq : (fun g => fun z => ∑ j ∈ insert a u, F j g z) =
        (fun g => fun z => F a g z + (∑ j ∈ u, F j g z)) := by
      funext g z; rw [Finset.sum_insert ha]
    rw [hsumeq]
    simpa only [max_self] using hsum

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem HasChartJetLip.uniformBound
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ}
    (hF : HasChartJetBound g₁ g₂ α K F) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : SmoothRiemannianMetric I M),
      (g = g₁ ∨ g = g₂) → ∀ y ∈ K, ∀ m : ℕ, m ≤ N →
        ‖iteratedFDerivWithin ℝ m (F g) (interior (extChartAt I α).target) y‖ ≤ B := by
  obtain ⟨B, hB_nn, hB⟩ := hF N
  refine ⟨B, hB_nn, fun g hg y hy m hm => ?_⟩
  rcases hg with rfl | rfl
  · exact (hB y hy m hm).1
  · exact (hB y hy m hm).2

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetContDiff_const
    {α : M} {F : SmoothRiemannianMetric I M → E → ℝ} {f₀ : E → ℝ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ (interior (extChartAt I α).target))
    (hFconst : ∀ g, F g = f₀) :
    HasChartJetContDiff (I := I) (M := M) α F := by
  intro g
  rw [hFconst g]
  exact hf₀

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetBound_const
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ} {f₀ : E → ℝ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ (interior (extChartAt I α).target))
    (hFconst : ∀ g, F g = f₀) :
    HasChartJetBound g₁ g₂ α K F := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    hs_open hf₀ hK hKsub N
  refine ⟨B, hB_nn, fun y hy m hm => ?_⟩
  rw [hFconst g₁, hFconst g₂]
  exact ⟨hB y hy m hm, hB y hy m hm⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_const
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {f₀ : E → ℝ}
    (hFconst : ∀ g, F g = f₀) :
    HasChartJetLip g₁ g₂ α K F 0 := by
  intro N
  refine ⟨1, one_pos, fun y hy => ?_⟩
  have hzero : (fun z => F g₁ z - F g₂ z) = (fun _ : E => (0 : ℝ)) := by
    funext z; rw [hFconst g₁, hFconst g₂, sub_self]
  rw [hzero, iteratedFDerivWithin_fun_zero]
  simp only [Pi.zero_apply, norm_zero]
  exact mul_nonneg one_pos.le
    (InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + 0) g₁ g₂ α _ y)

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetContDiff_chartGramOnE
    (α : M) (a b : Fin (Module.finrank ℝ E)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) := by
  intro g
  exact InverseGram.chartGramOnE_contDiffOn_int (I := I) g α a b

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetBound_chartGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (a b : Fin (Module.finrank ℝ E)) :
    HasChartJetBound g₁ g₂ α K (fun g => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨B1, hB1_nn, hB1⟩ := exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    hs_open (InverseGram.chartGramOnE_contDiffOn_int (I := I) g₁ α a b) hK hKsub N
  obtain ⟨B2, hB2_nn, hB2⟩ := exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    hs_open (InverseGram.chartGramOnE_contDiffOn_int (I := I) g₂ α a b) hK hKsub N
  refine ⟨max B1 B2, le_max_of_le_left hB1_nn, fun y hy m hm => ?_⟩
  exact ⟨(hB1 y hy m hm).trans (le_max_left _ _), (hB2 y hy m hm).trans (le_max_right _ _)⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E}
    (a b : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) 0 := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  intro N
  refine ⟨1, one_pos, fun y hy => ?_⟩
  rw [one_mul, add_zero]
  have h1 : ‖iteratedFDerivWithin ℝ N
      (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a b z - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b z) s y‖ ≤
      iteratedFDerivSeminorm N
        (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a b z - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b z) s y :=
    Finset.single_le_sum
      (f := fun l => ‖iteratedFDerivWithin ℝ l
        (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a b z - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b z) s y‖)
      (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_refl N)))
  exact h1.trans (InverseGram.iteratedFDerivSeminorm_gramDiff_le_sum (I := I) (M := M) N g₁ g₂ α s y a b)

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetContDiff_chartInvGramOnE
    (α : M) (k l : Fin (Module.finrank ℝ E)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => chartInvGramOnE (I := I) g α k l) := by
  intro g
  exact InverseGram.chartInvGramOnE_contDiffOn_int (I := I) g α k l

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetBound_chartInvGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (k l : Fin (Module.finrank ℝ E)) :
    HasChartJetBound g₁ g₂ α K (fun g => chartInvGramOnE (I := I) g α k l) := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  have hs_open : IsOpen s := isOpen_interior
  intro N
  obtain ⟨B1, hB1_nn, hB1⟩ := exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    hs_open (InverseGram.chartInvGramOnE_contDiffOn_int (I := I) g₁ α k l) hK hKsub N
  obtain ⟨B2, hB2_nn, hB2⟩ := exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    hs_open (InverseGram.chartInvGramOnE_contDiffOn_int (I := I) g₂ α k l) hK hKsub N
  refine ⟨max B1 B2, le_max_of_le_left hB1_nn, fun y hy m hm => ?_⟩
  exact ⟨(hB1 y hy m hm).trans (le_max_left _ _), (hB2 y hy m hm).trans (le_max_right _ _)⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartInvGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (k l : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => chartInvGramOnE (I := I) g α k l) 0 := by
  classical
  set s : Set E := interior (extChartAt I α).target with hs_def
  intro N
  obtain ⟨C, hC_pos, hC⟩ :=
    InverseGram.exists_chartInvGramOnE_iteratedFDeriv_lipschitz_on_compact
      (I := I) (M := M) g₁ g₂ α hK hKsub N
  refine ⟨C, hC_pos, fun y hy => ?_⟩
  rw [add_zero]
  exact hC y hy k l




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

end
