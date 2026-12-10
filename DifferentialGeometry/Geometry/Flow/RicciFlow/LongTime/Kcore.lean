module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KcoreEscapePos
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroZeroOrder
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KcoreRecentre

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hKcan_of_branchesA (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (capPt : ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop)
    (hcore : ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → ¬ capPt A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (hcap : ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → capPt A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y := by
  intro A hA
  obtain ⟨Q₁, Λ₁, T₁, hQ₁, hΛ₁, h₁⟩ := hcore A hA
  obtain ⟨Q₂, Λ₂, T₂, hQ₂, hΛ₂, h₂⟩ := hcap A hA
  refine ⟨max Q₁ Q₂, max Λ₁ Λ₂, max T₁ T₂, le_trans hQ₁ (le_max_left _ _),
    le_trans hΛ₁ (le_max_left _ _), ?_⟩
  intro s hs y hy hΛy z hz
  have hR0 : 0 ≤ metricScalarAt s.metric y := by
    have : (0 : ℝ) < max Λ₁ Λ₂ := lt_of_lt_of_le one_pos (le_trans hΛ₁ (le_max_left _ _))
    linarith
  by_cases hc : capPt A s y
  · exact (h₂ s (le_trans (le_max_right _ _) hs) y hy
      (le_trans (le_max_right _ _) hΛy) hc z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0)
  · exact (h₁ s (le_trans (le_max_left _ _) hs) y hy
      (le_trans (le_max_left _ _) hΛy) hc z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0)

theorem micro_zero_order_doubled (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hZ1 : ∀ w : ℝ, 0 < w → ∃ D : ℝ, 1 ≤ D ∧
      ∀ s : RegularSlice F.observation, ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        ρ ≤ Hp.parameters.neckRadius s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
        ∃ y ∈ riemannianBallOf s.metric p (ρ / 8), metricScalarAt s.metric y ≤ D / ρ ^ 2)
    (hKcan : ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y) :
    ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ T : ℝ, 0 < C₀ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
          ρ < Λ * (Hp.records n i).nominalRadius h) →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
        ∀ q ∈ riemannianBallOf s.metric p (2 * ρ), metricScalarAt s.metric q ≤ C₀ / ρ ^ 2 := by
  intro w hw Λ hΛ
  obtain ⟨D, T₁, hD, -, hlow⟩ := micro_low_point Hp hZ1 w hw Λ hΛ
  have hD0 : 0 < D := by linarith
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  obtain ⟨Q, Λk, T₃, hQ, hΛk, hker⟩ := hKcan (4 * Real.sqrt D) (by positivity)
  have hr₀ : 0 < Hp.parameters.neckRadius 0 := Hp.parameters.neckRadius_pos 0 le_rfl
  set c : ℝ := min 1 (Real.sqrt (D / Λk) / Hp.parameters.neckRadius 0) with hcdef
  have hc : 0 < c :=
    lt_min one_pos (div_pos (Real.sqrt_pos.mpr (div_pos hD0 (by linarith))) hr₀)
  have hcr : c * Hp.parameters.neckRadius 0 ≤ Real.sqrt (D / Λk) := by
    have := min_le_right 1 (Real.sqrt (D / Λk) / Hp.parameters.neckRadius 0)
    rw [← hcdef] at this
    calc c * Hp.parameters.neckRadius 0
        ≤ Real.sqrt (D / Λk) / Hp.parameters.neckRadius 0 * Hp.parameters.neckRadius 0 :=
          mul_le_mul_of_nonneg_right this hr₀.le
      _ = Real.sqrt (D / Λk) := by field_simp
  obtain ⟨T₂, -, hsc⟩ := micro_scale_le_neckRadius Hp Λ c (by linarith) hc
  refine ⟨Q * D, max T₁ (max (max T₂ 0) T₃), by positivity, ?_⟩
  intro s hs p ρ hρ hmic hneg hsec hvol q hq
  have hs1 : T₁ ≤ s.time := le_trans (le_max_left _ _) hs
  have hs2 : T₂ ≤ s.time :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hs
  have hs0 : (0 : ℝ) ≤ s.time :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hs
  have hs3 : T₃ ≤ s.time := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h2ρ : 0 < 2 * ρ := by positivity
  obtain ⟨y₀, hy₀, hRy₀⟩ := hlow s hs1 p ρ hρ hmic hneg hsec hvol
  by_cases hq' : metricScalarAt s.metric q ≤ D / ρ ^ 2
  · calc metricScalarAt s.metric q ≤ D / ρ ^ 2 := hq'
      _ ≤ Q * D / ρ ^ 2 := by
          apply div_le_div_of_nonneg_right _ hρ2.le
          exact le_mul_of_one_le_left hD0.le hQ
  · push Not at hq'
    have hy₀' : y₀ ∈ riemannianBallOf s.metric p (2 * ρ) := by
      change riemannianEDistOf s.metric p y₀ < ENNReal.ofReal (2 * ρ)
      exact lt_of_lt_of_le hy₀ (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨z, hz, hRz⟩ := exists_metricScalarAt_eq_of_lt_of_ge s.metric p h2ρ hy₀' hq hRy₀ hq'.le
    have hρc : ρ ≤ c * Hp.parameters.neckRadius s.time := hsc s hs2 ρ hmic
    have hanti : Hp.parameters.neckRadius s.time ≤ Hp.parameters.neckRadius 0 :=
      Hp.radius_antitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs0) hs0
    have hrad : ρ ≤ Hp.parameters.neckRadius s.time := by
      have hN0 := (Hp.parameters.neckRadius_pos s.time hs0).le
      have hc1 : c ≤ 1 := min_le_left _ _
      exact hρc.trans (mul_le_of_le_one_left hN0 hc1)
    have hρΛ : ρ ≤ Real.sqrt (D / Λk) :=
      hρc.trans ((mul_le_mul_of_nonneg_left hanti hc.le).trans hcr)
    have hΛz : Λk ≤ metricScalarAt s.metric z := by
      rw [hRz]
      have h1 : ρ ^ 2 ≤ D / Λk := by
        have := pow_le_pow_left₀ hρ.le hρΛ 2
        rwa [Real.sq_sqrt (div_nonneg hD0.le (by linarith))] at this
      have hΛ0 : 0 < Λk := by linarith
      rw [le_div_iff₀ hρ2]
      rw [le_div_iff₀ hΛ0] at h1
      linarith
    have hthr : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric z := by
      rw [hRz]
      have h1 : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
        inv_anti₀ hρ2 (pow_le_pow_left₀ hρ.le hrad 2)
      have h2 : (ρ ^ 2)⁻¹ ≤ D / ρ ^ 2 := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (inv_nonneg.mpr hρ2.le) hD
      exact h1.trans h2
    have hrad4 : 4 * Real.sqrt D / Real.sqrt (metricScalarAt s.metric z) = 4 * ρ := by
      rw [hRz, Real.sqrt_div' _ hρ2.le, Real.sqrt_sq hρ.le]
      field_simp
    have hqz : q ∈ riemannianBallOf s.metric z
        (4 * Real.sqrt D / Real.sqrt (metricScalarAt s.metric z)) := by
      rw [hrad4]
      change riemannianEDistOf s.metric z q < ENNReal.ofReal (4 * ρ)
      have hzp : riemannianEDistOf s.metric z p < ENNReal.ofReal (2 * ρ) := by
        rw [riemannianEDistOf_comm]; exact hz
      have hpq : riemannianEDistOf s.metric p q < ENNReal.ofReal (2 * ρ) := hq
      calc riemannianEDistOf s.metric z q
          ≤ riemannianEDistOf s.metric z p + riemannianEDistOf s.metric p q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hzp hpq
        _ = ENNReal.ofReal (4 * ρ) := by
            rw [← ENNReal.ofReal_add h2ρ.le h2ρ.le]; ring_nf
    have hb := hker s hs3 z hthr hΛz q hqz
    rw [hRz] at hb
    calc metricScalarAt s.metric q ≤ Q * (D / ρ ^ 2) := hb
      _ = Q * D / ρ ^ 2 := by ring

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hcore_of_noEscape (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (capPt : ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop)
    (hNoEsc : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPt A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      False) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → ¬ capPt A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y := by
  intro A hA
  by_contra hfail
  have key : ∀ n : ℕ, ∃ s : RegularSlice F.observation, (n : ℝ) + 1 ≤ s.time ∧
      ∃ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y ∧
        (n : ℝ) + 1 ≤ metricScalarAt s.metric y ∧ ¬ capPt A s y ∧
        ∃ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          ((n : ℝ) + 1) * metricScalarAt s.metric y < metricScalarAt s.metric z := by
    intro n
    by_contra hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine hfail ⟨(n : ℝ) + 1, (n : ℝ) + 1, (n : ℝ) + 1, h1, h1, ?_⟩
    intro s hs y hy hΛ hc z hz
    by_contra hlt
    exact hn ⟨s, hs, y, hy, hΛ, hc, z, hz, lt_of_not_ge hlt⟩
  choose s hs y hy hΛ hc z0 hz0 hR using key
  set Rn : ℕ → ℝ := fun n => metricScalarAt (s n).metric (y n) with hRn
  have hRpos : ∀ n, 0 < Rn n := fun n =>
    lt_of_lt_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (hΛ n)
  set E : Set ℝ := {r | 0 ≤ r ∧ ∀ C : ℝ, ∃ᶠ n in atTop,
    ∃ w ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (Rn n)),
      C * Rn n < metricScalarAt (s n).metric w} with hE
  have hAE : A ∈ E := by
    refine ⟨hA.le, fun C => ?_⟩
    refine (eventually_ge_atTop ⌈C⌉₊).frequently.mono fun n hn => ⟨z0 n, hz0 n, ?_⟩
    have hCn : C ≤ (n : ℝ) + 1 := by
      have := Nat.le_ceil C
      have h2 : (⌈C⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCn (hRpos n).le) (hR n)
  have hup : ∀ r r', r ∈ E → r ≤ r' → r' ∈ E := by
    intro r r' hr hrr
    refine ⟨hr.1.trans hrr, fun C => (hr.2 C).mono fun n ⟨w, hw, hlt⟩ => ⟨w, ?_, hlt⟩⟩
    exact riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right hrr (Real.sqrt_nonneg _)) hw
  have hbdd : BddBelow E := ⟨0, fun r hr => hr.1⟩
  set ρ : ℝ := sInf E with hρ
  have hρ0 : 0 ≤ ρ := le_csInf ⟨A, hAE⟩ fun r hr => hr.1
  have hρA : ρ ≤ A := csInf_le hbdd hAE
  have hgt : ∀ r, ρ < r → r ∈ E := by
    intro r hr
    obtain ⟨r₀, hr₀, hlt⟩ := exists_lt_of_csInf_lt ⟨A, hAE⟩ hr
    exact hup r₀ r hr₀ hlt.le
  set rk : ℕ → ℝ := fun k => min A (ρ + 1 / ((k : ℝ) + 1)) with hrk
  have hεpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hrkE : ∀ k, rk k ∈ E := by
    intro k
    rcases lt_or_eq_of_le hρA with hlt | heq
    · exact hgt _ (lt_min hlt (by linarith [hεpos k]))
    · have : rk k = A := by
        simp only [hrk]
        rw [← heq]
        exact min_eq_left (by linarith [hεpos k])
      rw [this]
      exact hAE
  have hpick : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
      ∃ w ∈ riemannianBallOf (s n).metric (y n) (rk k / Real.sqrt (Rn n)),
        ((k : ℝ) + 1) * Rn n < metricScalarAt (s n).metric w := by
    intro k
    obtain ⟨n, hn, hk⟩ := (((hrkE k).2 ((k : ℝ) + 1)).and_eventually
      (eventually_ge_atTop k)).exists
    exact ⟨n, hk, hn⟩
  choose φ hφ w hw hwR using hpick
  have hφt : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hcast : ∀ k : ℕ, (k : ℝ) ≤ (φ k : ℝ) + 1 := fun k => by
    have : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ k
    linarith
  refine hNoEsc A hA (fun k => s (φ k)) (fun k => y (φ k)) w ρ ?_ (fun k => hy (φ k)) ?_
    (fun k => hc (φ k)) hρ0 hρA ?_ ?_ ?_ ?_
  · exact tendsto_atTop_mono (fun k => (hcast k).trans (hs (φ k))) tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono (fun k => (hcast k).trans (hΛ (φ k))) tendsto_natCast_atTop_atTop
  · intro k
    exact riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) (hw k)
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have h1 := hwR k
    rw [le_div_iff₀ (hRpos (φ k))]
    have : (k : ℝ) * Rn (φ k) ≤ ((k : ℝ) + 1) * Rn (φ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (hRpos (φ k)).le
    exact (this.trans h1.le)
  · intro r hr
    rcases le_or_gt r 0 with hr0 | hr0
    · refine ⟨0, Eventually.of_forall fun k v hv => ?_⟩
      exact absurd hv (not_mem_riemannianBallOf_of_nonpos _ _ _
        (div_nonpos_of_nonpos_of_nonneg hr0 (Real.sqrt_nonneg _)))
    · have hrE : r ∉ E := fun h => absurd (csInf_le hbdd h) (not_le.mpr hr)
      have : ¬ ∀ C : ℝ, ∃ᶠ n in atTop,
          ∃ w ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (Rn n)),
            C * Rn n < metricScalarAt (s n).metric w := fun h => hrE ⟨hr0.le, h⟩
      obtain ⟨C, hC⟩ := not_forall.mp this
      refine ⟨C, (hφt.eventually (Filter.not_frequently.mp hC)).mono fun k hk v hv => ?_⟩
      by_contra hlt
      exact hk ⟨v, hv, lt_of_not_ge hlt⟩
  · intro r hr
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
    refine (eventually_ge_atTop k₀).mono fun k hk => ?_
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by
      have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    have hrkr : rk k ≤ r := (min_le_right _ _).trans (by linarith)
    exact riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right hrkr (Real.sqrt_nonneg _)) (hw k)

theorem hKcan_of_noEscape (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (capPt : ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop)
    (hNoEsc : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPt A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      False)
    (hcap : ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → capPt A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y :=
  hKcan_of_branchesA Hp capPt (hcore_of_noEscape Hp capPt hNoEsc) hcap

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hNoEscPos (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (capPt : ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨x, hxU⟩ s.time))
    (hKL : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPt A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∃ κ : ℝ, 0 < κ ∧ ∀ lam : ℝ, 1 < lam → ∀ r : ℝ, ρ < r → ∀ᶠ n in atTop,
          ∃ w : (s n).stage.Carrier,
            w ∈ riemannianBallOf (s n).metric (y n)
              (r / Real.sqrt (metricScalarAt (s n).metric (y n))) ∧
            metricScalarAt (s n).metric w = lam * metricScalarAt (s n).metric (y n) ∧
            ∃ hR : (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ < metricScalarAt (s n).metric w,
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s n).metric Hp.epsilon Hp.C1 Hp.C2 w,
              W.capTubeHasNeckChart Hp.epsilon ∧
              (W.alternative.requiresVolume → ∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
                ENNReal.ofReal (κ * b ^ 3) ≤
                  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier
                    (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric)
                    (riemannianBallOf
                      (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric) w b)) ∧
              ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
                ∃ (U : TopologicalSpace.Opens (s n).stage.Carrier) (hxU : w ∈ U)
                  (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
                  IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric (s n).time = (s n).metric.restrictOpen U ∧
                  Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨w, hxU⟩ (s n).time)) →
      False) :
    ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPt A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      False := by
  intro A hA s y z ρ htime hneck hRy hcap hρ0 hρA hzA hratio hbdd hesc hρ
  obtain ⟨κ, hκ, hsup⟩ := exists_recentred_witness Hp hStrong
  exact hKL A hA s y z ρ htime hneck hRy hcap hρ0 hρA hzA hratio hbdd hesc hρ
    ⟨κ, hκ, hsup s y z ρ htime hneck hRy hratio hesc⟩

theorem exists_metricScalarAt_bound_of_recentred_witness (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (capPt : ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨x, hxU⟩ s.time))
    (hKL : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPt A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∃ κ : ℝ, 0 < κ ∧ ∀ lam : ℝ, 1 < lam → ∀ r : ℝ, ρ < r → ∀ᶠ n in atTop,
          ∃ w : (s n).stage.Carrier,
            w ∈ riemannianBallOf (s n).metric (y n)
              (r / Real.sqrt (metricScalarAt (s n).metric (y n))) ∧
            metricScalarAt (s n).metric w = lam * metricScalarAt (s n).metric (y n) ∧
            ∃ hR : (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ < metricScalarAt (s n).metric w,
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s n).metric Hp.epsilon Hp.C1 Hp.C2 w,
              W.capTubeHasNeckChart Hp.epsilon ∧
              (W.alternative.requiresVolume → ∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
                ENNReal.ofReal (κ * b ^ 3) ≤
                  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier
                    (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric)
                    (riemannianBallOf
                      (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric) w b)) ∧
              ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
                ∃ (U : TopologicalSpace.Opens (s n).stage.Carrier) (hxU : w ∈ U)
                  (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
                  IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric (s n).time = (s n).metric.restrictOpen U ∧
                  Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨w, hxU⟩ (s n).time)) →
      False) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → ¬ capPt A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y :=
  hcore_of_noEscape Hp capPt
    (hNoEsc_of_pos Hp capPt hStrong (hNoEscPos Hp capPt hStrong hKL))

end DifferentialGeometry.RicciFlow.LongTime
