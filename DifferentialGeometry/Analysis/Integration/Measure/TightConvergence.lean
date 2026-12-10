module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

noncomputable section

open Filter MeasureTheory Set
open scoped CompactlySupported Topology

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem tendsto_mass_of_integral_tendsto_of_tight
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [T2Space X] [LocallyCompactSpace X]
    {F : Filter ι} {mus : ι → FiniteMeasure X} {mu : FiniteMeasure X}
    (hlocal : ∀ f : C_c(X, ℝ),
      Tendsto (fun i ↦ ∫ x, f x ∂(mus i : Measure X)) F
        (𝓝 (∫ x, f x ∂(mu : Measure X))))
    (htail : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧
        (∀ᶠ i in F, ((mus i) Kᶜ : ℝ) ≤ ε) ∧
        (mu Kᶜ : ℝ) ≤ ε) :
    Tendsto (fun i ↦ (mus i).mass) F (𝓝 mu.mass) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_nhds]
  intro ε hε
  have hεhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK, htail_mus, htail_mu⟩ := htail (ε / 2) hεhalf
  obtain ⟨f, hfK, hfrange⟩ :
      ∃ f : C_c(X, ℝ), EqOn (⇑f) 1 K ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨f, hfK, hfsupp, -, hfrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        hK isOpen_univ K.subset_univ
    exact ⟨⟨f, hasCompactSupport_def.mpr hfsupp⟩, hfK, hfrange⟩
  have hKle (x : X) : K.indicator 1 x ≤ f x := by
    by_cases hx : x ∈ K
    · simp [hx, hfK hx]
    · simp [hx, (hfrange x).1]
  have hlow (nu : FiniteMeasure X) :
      (nu K : ℝ) ≤ ∫ x, f x ∂(nu : Measure X) := by
    calc
      (nu K : ℝ) = (nu : Measure X).real K := by simp
      _ = ∫ x, K.indicator 1 x ∂(nu : Measure X) :=
        (integral_indicator_one hK.measurableSet).symm
      _ ≤ ∫ x, f x ∂(nu : Measure X) := by
        refine integral_mono ?_ f.integrable hKle
        exact (continuousOn_const.integrableOn_compact hK).integrable_indicator
          hK.measurableSet
  have hhigh (nu : FiniteMeasure X) :
      ∫ x, f x ∂(nu : Measure X) ≤ (nu.mass : ℝ) := by
    calc
      (∫ x, f x ∂(nu : Measure X)) ≤ ∫ _ : X, (1 : ℝ) ∂(nu : Measure X) := by
        exact integral_mono f.integrable (integrable_const 1) fun x ↦ (hfrange x).2
      _ = (nu.mass : ℝ) := by simp [FiniteMeasure.mass]
  have hmass_le (nu : FiniteMeasure X) :
      (nu.mass : ℝ) ≤ ∫ x, f x ∂(nu : Measure X) + (nu Kᶜ : ℝ) := by
    have hsplit : (nu.mass : ℝ) = (nu K : ℝ) + (nu Kᶜ : ℝ) := by
      simpa [FiniteMeasure.mass] using
        (measureReal_add_measureReal_compl
          (μ := (nu : Measure X)) hK.measurableSet).symm
    rw [hsplit]
    exact add_le_add (hlow nu) le_rfl
  have hlocal_f :
      ∀ᶠ i in F,
        dist (∫ x, f x ∂(mus i : Measure X))
          (∫ x, f x ∂(mu : Measure X)) < ε / 2 :=
    (Metric.tendsto_nhds.1 (hlocal f)) (ε / 2) hεhalf
  filter_upwards [htail_mus, hlocal_f] with i htail_i hlocal_i
  rw [Real.dist_eq] at hlocal_i ⊢
  apply abs_lt.2
  constructor
  · have hlocal_lower := (abs_lt.1 hlocal_i).1
    linarith [hmass_le mu, hhigh (mus i), htail_mu]
  · have hlocal_upper := (abs_lt.1 hlocal_i).2
    linarith [hmass_le (mus i), hhigh mu, htail_i]

end DifferentialGeometry.Analysis.Integration.Measure

end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_restrict_compl_le_of_mapsTo
    (mu : Measure Y) {F : Y → X} {T B : Set Y} {K : Set X}
    (hK : MeasurableSet K)
    (hF : AEMeasurable F (mu.restrict T)) (hBK : MapsTo F (B ∩ T) K) :
    Measure.map F (mu.restrict T) Kᶜ ≤ mu Bᶜ := by
  rw [Measure.map_apply_of_aemeasurable hF hK.compl,
    Measure.restrict_apply₀ (hF.nullMeasurable hK.compl)]
  apply measure_mono
  intro y hy hyB
  exact hy.1 (hBK ⟨hyB, hy.2⟩)

theorem measure_univ_le_map_restrict_univ_add_compl
    (mu : Measure Y) {F : Y → X} {T B : Set Y}
    (hF : AEMeasurable F (mu.restrict T)) (hBT : B ⊆ T) :
    mu Set.univ ≤ Measure.map F (mu.restrict T) Set.univ + mu Bᶜ := by
  rw [Measure.map_apply_of_aemeasurable hF MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  calc
    mu Set.univ ≤ mu (T ∪ Bᶜ) := by
      apply measure_mono
      intro y _
      by_cases hy : y ∈ B
      · exact Or.inl (hBT hy)
      · exact Or.inr hy
    _ ≤ mu T + mu Bᶜ := measure_union_le T Bᶜ

theorem lintegral_le_lintegral_mul_add_compl
    (mu : Measure Y) (density cutoff : Y → ℝ≥0∞) {B : Set Y}
    (hB : MeasurableSet B) (hone : EqOn cutoff 1 B) :
    (∫⁻ y, density y ∂mu) ≤
      (∫⁻ y, cutoff y * density y ∂mu) + ∫⁻ y in Bᶜ, density y ∂mu := by
  have hBint : (∫⁻ y in B, density y ∂mu) ≤
      ∫⁻ y, cutoff y * density y ∂mu := by
    calc
      (∫⁻ y in B, density y ∂mu) = ∫⁻ y in B, cutoff y * density y ∂mu := by
        apply setLIntegral_congr_fun hB
        intro y hy
        simp only [hone hy, Pi.one_apply, one_mul]
      _ ≤ _ := setLIntegral_le_lintegral B _
  calc
    (∫⁻ y, density y ∂mu) = (∫⁻ y in B, density y ∂mu) +
        ∫⁻ y in Bᶜ, density y ∂mu := (lintegral_add_compl density hB).symm
    _ ≤ _ := add_le_add hBint le_rfl

end DifferentialGeometry.Analysis.Integration.Measure

end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem tendsto_measure_univ_of_map_restrict_and_compl
    {ι X : Type*} {Y : ι → Type*} [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]
    {l : Filter ι} (mu : ∀ i, Measure (Y i)) (f : ∀ i, Y i → X)
    (T B : ∀ i, Set (Y i)) {mass : ℝ≥0∞}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) ((mu i).restrict (T i)))
    (hBT : ∀ᶠ i in l, B i ⊆ T i)
    (hmap : Tendsto (fun i => Measure.map (f i) ((mu i).restrict (T i)) Set.univ)
      l (𝓝 mass))
    (htail : Tendsto (fun i => (mu i) (B i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => (mu i) Set.univ) l (𝓝 mass) := by
  have hupper : Tendsto
      (fun i => Measure.map (f i) ((mu i).restrict (T i)) Set.univ + (mu i) (B i)ᶜ)
      l (𝓝 mass) := by
    simpa only [add_zero] using hmap.add htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmap hupper
  · filter_upwards [hf] with i hi
    rw [Measure.map_apply_of_aemeasurable hi MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ _)
  · filter_upwards [hf, hBT] with i hi hBi
    exact measure_univ_le_map_restrict_univ_add_compl (mu i) hi hBi

end DifferentialGeometry.Analysis.Integration.Measure

end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem exists_isCompact_map_restrict_compl_le_of_ball_tails
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] (mu : ℕ → Measure Y) (e : ℕ → Y → X) (z : X)
    (he : ∀ᶠ k in atTop, AEMeasurable (e k) (mu k))
    (hball : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ k in atTop,
      mu k {y | r < dist (e k y) z} ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ k in atTop, Measure.map (e k) (mu k) Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨r, hr, htail⟩ := hball ε hε
  refine ⟨Metric.closedBall z r, isCompact_closedBall z r, ?_⟩
  filter_upwards [he, htail] with k hk hktail
  rw [Measure.map_apply_of_aemeasurable hk
    (isCompact_closedBall z r).isClosed.measurableSet.compl]
  apply le_trans (measure_mono ?_) hktail
  intro y hy
  have hy' : e k y ∉ Metric.closedBall z r := hy
  have hle : ¬ dist (e k y) z ≤ r := by
    intro h
    exact hy' (Metric.mem_closedBall.mpr h)
  exact lt_of_not_ge hle

end DifferentialGeometry.Analysis.Integration.Measure

end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem exists_isCompact_map_restrict_compl_le_of_tails
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (mu : ∀ k, Measure (Y k)) (e : ∀ k, Y k → X) (T : ∀ k, Set (Y k))
    (he : ∀ᶠ k in atTop, AEMeasurable (e k) ((mu k).restrict (T k)))
    (hcap : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ᶠ k in atTop,
      ∃ B : Set (Y k), MapsTo (e k) (B ∩ T k) K ∧ mu k Bᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ᶠ k in atTop,
      Measure.map (e k) ((mu k).restrict (T k)) Kᶜ ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, hKtail⟩ := hcap ε hε
  refine ⟨K, hK, ?_⟩
  filter_upwards [hKtail, he] with k hk hkmeas
  obtain ⟨B, hBK, hB⟩ := hk
  exact (map_restrict_compl_le_of_mapsTo (mu k) hK.measurableSet hkmeas hBK).trans hB

end DifferentialGeometry.Analysis.Integration.Measure

end
