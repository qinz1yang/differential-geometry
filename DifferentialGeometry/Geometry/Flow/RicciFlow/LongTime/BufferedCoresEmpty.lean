module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedCores
public import DifferentialGeometry.Analysis.Asymptotics.DiagonalAccuracy
public import DifferentialGeometry.Analysis.Asymptotics.AntitoneAccuracy
public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Analysis.Calculus
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u v
namespace DifferentialGeometry.RicciFlow.LongTime

def BufferedPersistentCores.ofEmpty
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hempty : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht : 0 < t), T ≤ t →
      ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p =
          ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p r →
        False) :
    BufferedPersistentCores F K :=
  let T : ℝ → ℝ := fun w => if h : 0 < w then Classical.choose (hempty w h) else 0
  let hD := DifferentialGeometry.Analysis.exists_antitone_tendsto_zero_le T
  let start := Classical.choose hD
  let acc := Classical.choose (Classical.choose_spec hD)
  have hstart : 0 < start := (Classical.choose_spec (Classical.choose_spec hD)).1
  have hpos : ∀ t, start ≤ t → 0 < acc t := (Classical.choose_spec (Classical.choose_spec hD)).2.1
  have hanti : AntitoneOn acc (Ici start) := (Classical.choose_spec (Classical.choose_spec hD)).2.2.1
  have hpass : ∀ t, start ≤ t → T (acc t) ≤ t :=
    (Classical.choose_spec (Classical.choose_spec hD)).2.2.2.2
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ t : ℝ, T' ≤ t → acc t < ε := by
    intro ε hε
    obtain ⟨T', hT'⟩ := Filter.eventually_atTop.1
      (((Classical.choose_spec (Classical.choose_spec hD)).2.2.2.1).eventually
        (eventually_lt_nhds hε))
    exact ⟨T', hT'⟩
  { count := 0
    model := fun i => i.elim0
    start := start
    start_pos := hstart
    accuracy := acc
    accuracy_pos := hpos
    accuracy_antitone := hanti
    accuracy_decay := hdec
    domain := fun i => i.elim0
    map := fun i => i.elim0
    smooth := fun i => i.elim0
    embedding := fun i => i.elim0
    advertised_ball := fun i => i.elim0
    exhausts := fun i => i.elim0
    disjoint := fun t ht i => i.elim0
    metric_error := fun i => i.elim0
    thick_covered := by
      intro t ht p r hr hcr hvol
      have hst := hpass t ht
      have hpt := hpos t ht
      have ht0 : 0 < t := hstart.trans_le ht
      have hT : T (acc t) = Classical.choose (hempty _ hpt) := by simp [T, hpt]
      exact (Classical.choose_spec (hempty _ hpt) t ht0 (hT ▸ hst) p r hr hcr hvol).elim
    static_patches := fun i => i.elim0
    buffer_domain := fun i => i.elim0
    buffer_error := fun i => i.elim0 }

theorem BufferedPersistentCores.ofEmpty_count
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hempty : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht : 0 < t), T ≤ t →
      ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p =
          ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p r →
        False) :
    (LongTime.BufferedPersistentCores.ofEmpty F K hempty).count = 0 := rfl

section TimeSmoothingAccuracy

def commonThreshold {ι : Type*} [Fintype ι] (T : ι → ℝ) : ℝ := by
  classical
  exact (insert 0 (Finset.univ.image T)).max' (by simp)

def commonTolerance {ι : Type*} [Fintype ι] (ε : ι → ℝ) : ℝ := by
  classical
  exact (insert 1 (Finset.univ.image ε)).min' (by simp)

theorem le_commonThreshold {ι : Type*} [Fintype ι] (T : ι → ℝ) (i : ι) :
    T i ≤ commonThreshold T := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))

theorem commonTolerance_le {ι : Type*} [Fintype ι] (ε : ι → ℝ) (i : ι) :
    commonTolerance ε ≤ ε i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))

theorem commonTolerance_pos {ι : Type*} [Fintype ι] {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i) : 0 < commonTolerance ε := by
  classical
  have hm : commonTolerance ε ∈ insert 1 (Finset.univ.image ε) :=
    Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with h | h
  · rw [h]; norm_num
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    rw [← hi]
    exact hε i

theorem finiteWindowChoice {ι : Type*} [Fintype ι] (T ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) :
    0 < commonTolerance ε ∧
      ∀ i (t δ : ℝ), commonThreshold T ≤ t → δ ≤ commonTolerance ε →
        T i ≤ t ∧ δ ≤ ε i :=
  ⟨commonTolerance_pos hε, fun i _ _ ht hδ =>
    ⟨(le_commonThreshold T i).trans ht, hδ.trans (commonTolerance_le ε i)⟩⟩

theorem commonSpeedAccuracy {ι : Type*} [Finite ι] {T : ℝ} (hT : 0 < T)
    (B : ℝ) (η : ι → ℕ → ℝ) (hη : ∀ i, Tendsto (η i) atTop (𝓝 0)) :
    ∃ (start : ℝ) (α : ℝ → ℝ), T < start ∧
      (∀ t, start ≤ t → 0 < α t ∧ α t < 1) ∧ AntitoneOn α (Ici start) ∧
      (∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ t : ℝ, S ≤ t → α t < ε) ∧
      ∀ i t, start ≤ t → 4 * B * η i (dyadicIndex T t) < α t := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let limits (ε : ℝ) (i : ι) : ℝ :=
    if h : 0 < ε then
      (eventually_dyadic_speed_margin hT B (η i) (hη i) (half_pos h)).choose
    else T + 1
  let S (ε : ℝ) := max (T + 1) (commonThreshold (limits ε))
  obtain ⟨s, α, _, hpos, hmono, htend, hpass⟩ :=
    DifferentialGeometry.Analysis.exists_antitone_tendsto_zero_le S
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ S' : ℝ, ∀ t : ℝ, S' ≤ t → α t < ε := by
    intro ε hε
    obtain ⟨S', hS'⟩ := eventually_atTop.1 (htend.eventually (eventually_lt_nhds hε))
    exact ⟨S', hS'⟩
  have hsT : T < s := by
    have hb := (le_max_left (T + 1) _).trans (hpass s le_rfl)
    linarith
  obtain ⟨s1, hs1⟩ := hdec 1 zero_lt_one
  refine ⟨max s s1, α, hsT.trans_le (le_max_left _ _), ?_, ?_, hdec, ?_⟩
  · intro t ht
    exact ⟨hpos t ((le_max_left _ _).trans ht), hs1 t ((le_max_right _ _).trans ht)⟩
  · intro t ht r hr htr
    exact hmono (show s ≤ t from (le_max_left s s1).trans ht)
      (show s ≤ r from (le_max_left s s1).trans hr) htr
  · intro i t ht
    have hst : s ≤ t := (le_max_left _ _).trans ht
    have ha := hpos t hst
    have hi : limits (α t) i ≤ t :=
      (le_commonThreshold (limits (α t)) i).trans
        ((le_max_right (T + 1) _).trans (hpass t hst))
    have hb := (eventually_dyadic_speed_margin hT B (η i) (hη i) (half_pos ha)).choose_spec.2 t
      (by simpa only [limits, dite_eq_left ha] using hi)
    exact hb.trans (half_lt_self ha)

theorem commonAccuracy_physical
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    {ι : Type v} [Finite ι] (H : ι → FiniteVolumeHyperbolicModel.{u}) (K : ℕ) (T₀ : ℝ)
    (domain : ∀ i, ℝ → Set (H i).Carrier)
    (f : ∀ i (t : ℝ), T₀ ≤ t → (H i).Carrier → (postStage F.observation t).Carrier)
    (velocity : ∀ i (t : ℝ) (ht : T₀ ≤ t) (p : (H i).Carrier),
      TangentSpace (𝓡 3) (f i t ht p))
    (error : ∀ i, ℝ → ℕ → (H i).Carrier → ℝ)
    (hfinite : ∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ (t : ℝ) (hbase : T₀ ≤ t), T ≤ t →
      riemannianBallOf (H i).metric (H i).basepoint (2 * ε⁻¹) ⊆ domain i t ∧
      (∀ k : ℕ, k ≤ max K ⌈ε⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (H i).metric (H i).basepoint (2 * ε⁻¹),
          error i t k p < ε / 2) ∧
      (∀ p ∈ riemannianBallOf (H i).metric (H i).basepoint (2 * ε⁻¹),
        (postMetric F.observation t).inner (f i t hbase p) (velocity i t hbase p) (velocity i t hbase p) <
          (ε / 2) ^ 2 / t)) :
    ∃ (start : ℝ) (α : ℝ → ℝ), 0 < start ∧ ∃ hstart : T₀ ≤ start,
      (∀ t, start ≤ t → 0 < α t ∧ α t < 1) ∧ AntitoneOn α (Ici start) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → α t < ε) ∧
      ∀ i t (ht : start ≤ t),
        riemannianBallOf (H i).metric (H i).basepoint (2 * (α t)⁻¹) ⊆ domain i t ∧
        (∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf (H i).metric (H i).basepoint (2 * (α t)⁻¹),
            error i t k p < α t) ∧
        (∀ p ∈ riemannianBallOf (H i).metric (H i).basepoint (2 * (α t)⁻¹),
          (postMetric F.observation t).inner (f i t (hstart.trans ht) p)
            (velocity i t (hstart.trans ht) p) (velocity i t (hstart.trans ht) p) <
            α t ^ 2 / t) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let thresholds (ε : ℝ) (i : ι) : ℝ :=
    if h : 0 < ε then (hfinite i ε h).choose else 1
  let T (ε : ℝ) := max T₀ (max 1 (commonThreshold (thresholds ε)))
  obtain ⟨s, α, hs, hαpos, hmono, htend, hpass⟩ :=
    DifferentialGeometry.Analysis.exists_antitone_tendsto_zero_le T
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ t : ℝ, T' ≤ t → α t < ε := by
    intro ε hε
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (htend.eventually (eventually_lt_nhds hε))
    exact ⟨T', hT'⟩
  obtain ⟨s1, hs1⟩ := hdec 1 zero_lt_one
  have hbase : T₀ ≤ max s s1 :=
    ((le_max_left T₀ _).trans (hpass s le_rfl)).trans (le_max_left _ _)
  refine ⟨max s s1, α, hs.trans_le (le_max_left _ _), hbase, ?_, ?_, hdec, ?_⟩
  · intro t ht
    exact ⟨hαpos t ((le_max_left _ _).trans ht), hs1 t ((le_max_right _ _).trans ht)⟩
  · intro t ht r hr htr
    exact hmono (show s ≤ t from (le_max_left s s1).trans ht)
      (show s ≤ r from (le_max_left s s1).trans hr) htr
  · intro i t ht
    have hst : s ≤ t := (le_max_left _ _).trans ht
    have ha := hαpos t hst
    have htpos : 0 < t := hs.trans_le hst
    have hi : thresholds (α t) i ≤ t :=
      (le_commonThreshold (thresholds (α t)) i).trans
        ((le_max_right 1 _).trans ((le_max_right T₀ _).trans (hpass t hst)))
    have hbound := (hfinite i (α t) ha).choose_spec t (hbase.trans ht)
      (by simpa only [thresholds, dite_eq_left ha] using hi)
    refine ⟨hbound.1, ?_, ?_⟩
    · intro k hk p hp
      exact (hbound.2.1 k hk p hp).trans (half_lt_self ha)
    · intro p hp
      refine (hbound.2.2 p hp).trans (div_lt_div_of_pos_right ?_ htpos)
      nlinarith [sq_pos_of_pos ha]

end TimeSmoothingAccuracy

end DifferentialGeometry.RicciFlow.LongTime
