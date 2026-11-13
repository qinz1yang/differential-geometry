module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.NoSheetCoincidence
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.DegreeOneRigidity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.TrimmedSeed

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Metric Manifold DifferentialGeometry MeasureTheory ComplexConjugate
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

theorem eq_on_closedDisk_of_eq_on_ball {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : closedDisk → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → f z = g z) : ∀ z : closedDisk, f z = g z := by
  intro z
  have hmem : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • (z : ℂ) ∈ closedDisk := by
    intro n
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [abs_of_pos (by linarith)]
    calc (1 - 1 / ((n : ℝ) + 2)) * ‖(z : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith) (mem_closedBall_zero_iff.mp z.property) (norm_nonneg _)
            zero_le_one
      _ = 1 := by norm_num
  let x : ℕ → closedDisk := fun n => ⟨_, hmem n⟩
  have hx : Tendsto x atTop (𝓝 z) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ) • (z : ℂ)) atTop
        (𝓝 ((1 : ℝ) • (z : ℂ))) := h1.smul_const _
    rw [one_smul] at h2
    exact h2
  have hxn : ∀ n, ‖((x n : closedDisk) : ℂ)‖ < 1 := by
    intro n
    change ‖((1 - 1 / ((n : ℝ) + 2)) : ℝ) • (z : ℂ)‖ < 1
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [abs_of_pos (by linarith)]
    calc (1 - 1 / ((n : ℝ) + 2)) * ‖(z : ℂ)‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.property) (by linarith)
      _ < 1 := by linarith
  exact tendsto_nhds_unique (((hf.tendsto z).comp hx).congr fun n => h (x n) (hxn n))
    ((hg.tendsto z).comp hx)

theorem continuousOn_diskMobius {a : ℂ} (ha : ‖a‖ < 1) (c : ℂ) :
    ContinuousOn (diskMobius a c) (closedBall 0 1) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold diskMobius
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact Complex.diskMoebius_denominator_ne_zero ha (mem_closedBall_zero_iff.mp hz)

theorem diskMobius_mem_closedBall {a c z : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) : diskMobius a c z ∈ closedBall (0 : ℂ) 1 := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
  · exact ball_subset_closedBall (mem_ball_zero_iff.mpr (norm_diskMobius_lt_one ha hc h))
  · exact mem_closedBall_zero_iff.mpr (norm_diskMobius ha hc h).le

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem trimmed_morrey_disk_unique_up_to_mobius [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hdim : Module.finrank ℝ E = 3) {γ : freeLoop M}
    {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    {ρ₀ r₂ : ℝ} (hρ₀ : 0 < ρ₀) (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : ρ₀ < r₂) (hr1 : r₂ < 1)
    {u : C(closedDisk, M)} (hu : IsMorreyDisk g (diskTrace (affineSubdisk q 0 r₂)) u) :
    (∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      ((∀ z : closedDisk, u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a c z)) ∨
        (∀ z : closedDisk,
          u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a c (conj (z : ℂ)))))) ∧
      ∀ θ : Fin 3 → loopCircle, Function.Injective θ →
        (∀ j, diskTrace u (θ j) = diskTrace (affineSubdisk q 0 r₂) (θ j)) →
        u = affineSubdisk q 0 r₂ := by
  have hr0 : 0 < r₂ := hρ₀.trans hr
  obtain ⟨hbdry, hsep, hfiber, htrinj⟩ := collar_consequences hcol hr hr1 hr0
  have hcoin : coincidentGermPairs (q : closedDisk → M) = ∅ :=
    coincidentGermPairs_eq_empty_confHarm hdim hQ hrank hq.conformal hq.harmonic hbdry hsep
  have hVrank := diskExtension_rank_of_closed_rank hQ hrank
  have hfin : ∀ p : M, ((q : closedDisk → M) ⁻¹' {p}).Finite := fun p =>
    finite_fiber_of_isLocallyInjective q.continuous (hQ.isLocallyInjective hrank) p
  obtain ⟨Lq, hqLip⟩ := hQ.lipschitz g
  have hVLip := diskExtension_lipschitz_of_closedDisk_lipschitz g hqLip
  have hΓ₂ := trimmed_trace_embedded hq hQ hrank hcol hr hr0 hr1
  obtain ⟨A, -, La, hLa⟩ := morrey_disk_closed_extension_lipschitz g hΓ₂ hu
  have hULip := diskExtension_lipschitz_of_closedDisk_lipschitz g hLa
  obtain ⟨hareaEq, a, b, ha, hb, hval, hgerm⟩ := exists_trimmed_seed hdim hq hQ hr0 hr1 hΓ₂ hu
  have hArea : riemannianArea g (diskExtension u) (ball 0 1) ≤
      riemannianArea g (diskExtension q) (ball 0 r₂) := by
    rw [riemannianArea_ball_eq_closedBall, riemannianArea_ball_eq_closedBall]
    exact hareaEq.le
  have hr0' : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set W₀ : ℂ := (r₂ : ℂ) * a with hW₀def
  have hW₀ : ‖W₀‖ < r₂ := by
    rw [hW₀def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    calc r₂ * ‖a‖ < r₂ * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ha) hr0
      _ = r₂ := mul_one _
  have haK : a ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall ha
  have hval₀ : diskExtension u b = diskExtension q W₀ := by
    rw [← hval, diskExtension_affineSubdisk q r₂ haK]
  have hgerm₀ : Filter.map (diskExtension u) (𝓝 b) = Filter.map (diskExtension q) (𝓝 W₀) := by
    rw [← hgerm]
    have heq : diskExtension (affineSubdisk q 0 r₂) =ᶠ[𝓝 a]
        diskExtension q ∘ (Homeomorph.mulLeft₀ (r₂ : ℂ) hr0') := by
      filter_upwards [isOpen_ball.mem_nhds ha] with z hz
      exact diskExtension_affineSubdisk q r₂ (ball_subset_closedBall hz)
    rw [Filter.map_congr heq, ← Filter.map_map, Homeomorph.map_nhds_eq]
    rfl
  obtain ⟨φ, han, hmaps, hfac⟩ := proper_sheet_continuation hdim hq hVrank hcoin hfin hVLip hr1
    hfiber hu hΓ₂ hULip hArea hb hW₀ hval₀ hgerm₀.le
  obtain ⟨a', c', ha', hc', hφeq⟩ := degree_one_factor_rigidity hq hVrank hVLip hr0 hr1 hfiber
    hu hΓ₂ hULip hArea han hmaps hfac
  have hq₂c : Continuous (diskExtension (affineSubdisk q 0 r₂)) :=
    (affineSubdisk q 0 r₂).continuous.comp diskRetraction_lipschitz.continuous
  have hmob : ∀ z : closedDisk, diskMobius a' c' (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    diskMobius_mem_closedBall ha' hc' z.property
  have hmobc : ∀ z : closedDisk, diskMobius a' c' (conj (z : ℂ)) ∈ closedBall (0 : ℂ) 1 :=
    fun z => diskMobius_mem_closedBall ha' hc'
      (by rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.2)
  have hmain : (∀ z : closedDisk,
        u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a' c' z)) ∨
      (∀ z : closedDisk,
        u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a' c' (conj (z : ℂ)))) := by
    rcases hφeq with h | h
    · left
      refine eq_on_closedDisk_of_eq_on_ball u.continuous
        (hq₂c.comp ((continuousOn_diskMobius ha' c').comp_continuous continuous_subtype_val
          fun z => z.property)) ?_
      intro z hz
      have hzB : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
      change u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a' c' z)
      rw [diskExtension_affineSubdisk q r₂ (hmob z), ← h z hzB, ← hfac z hzB,
        diskExtension_coe]
    · right
      have hcc : Continuous fun z : closedDisk => diskMobius a' c' (conj (z : ℂ)) :=
        (continuousOn_diskMobius ha' c').comp_continuous
          (Complex.continuous_conj.comp continuous_subtype_val)
          (fun z => by
            rw [mem_closedBall_zero_iff, Complex.norm_conj]
            exact mem_closedBall_zero_iff.mp z.property)
      refine eq_on_closedDisk_of_eq_on_ball u.continuous (hq₂c.comp hcc) ?_
      intro z hz
      have hzB : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
      change u z = diskExtension (affineSubdisk q 0 r₂) (diskMobius a' c' (conj (z : ℂ)))
      rw [diskExtension_affineSubdisk q r₂ (hmobc z), ← h z hzB, ← hfac z hzB,
        diskExtension_coe]
  exact ⟨⟨a', c', ha', hc', hmain⟩, fun θ hθ hmark =>
    normalized_uniqueness_of_unique_up_to_mobius htrinj ⟨a', c', ha', hc', hmain⟩ θ hθ hmark⟩

theorem trimmed_morrey_disk_normalized_unique [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hdim : Module.finrank ℝ E = 3) {γ : freeLoop M}
    {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    {ρ₀ r₂ : ℝ} (hρ₀ : 0 < ρ₀) (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : ρ₀ < r₂) (hr1 : r₂ < 1) (θ : Fin 3 → loopCircle) (hθ : Function.Injective θ) :
    ∀ u : C(closedDisk, M), IsMorreyDisk g (diskTrace (affineSubdisk q 0 r₂)) u →
      (∀ j, diskTrace u (θ j) = diskTrace (affineSubdisk q 0 r₂) (θ j)) →
      u = affineSubdisk q 0 r₂ :=
  fun _ hu hθu => (trimmed_morrey_disk_unique_up_to_mobius hdim hq hQ hrank hρ₀ hcol hr hr1
    hu).2 θ hθ hθu

end DifferentialGeometry.Geometry
