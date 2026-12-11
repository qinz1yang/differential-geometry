module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationRadius

public section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_late_recenter {q : Surgery.Topology.CutoffParameters}
    (hdelta : Tendsto q.delta atTop (𝓝 0)) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → q.recenterConstant * q.delta t ≤ 1 / 2 := by
  have hlim : Tendsto (fun t => q.recenterConstant * q.delta t) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdelta
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨max 1 T, lt_max_of_lt_left one_pos,
    fun t ht => (hT t ((le_max_right 1 T).trans ht)).le⟩

theorem eventually_recenter_on_late_windows {q : Surgery.Topology.CutoffParameters}
    (hdelta : Tendsto q.delta atTop (𝓝 0)) {Tno : ℕ → ℝ}
    (hTno : Tendsto Tno atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, Tno n / 2 ≤ t →
      q.recenterConstant * q.delta t ≤ 1 / 2 := by
  obtain ⟨T, _hT, hlate⟩ := exists_late_recenter hdelta
  filter_upwards [hTno.eventually_ge_atTop (2 * T)] with n hn
  intro t ht
  exact hlate t (by linarith)

theorem j6_eventually_of_accuracy_delta
    {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {q : Surgery.Topology.CutoffParameters}
    {T₀ c σ L R Tno Tn : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i q)
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n)
    (h2 : ∀ n, 2 * c n < Tno n) (hNT : ∀ n : ℕ, (n : ℝ) + 1 ≤ Tno n)
    (hR1 : ∀ n, 1 ≤ R n) (hL : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hacc : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1))
    (hdelta : Tendsto q.delta atTop (𝓝 0))
    (hρc : ∀ n : ℕ, q.neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ i hi b,
      ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n)
        (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := by
  have hTno : Tendsto Tno atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hNT n]) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_recenter_on_late_windows hdelta hTno] with n hn
  intro i hi b
  rw [← max_assoc, max_self]
  have hTno0 : 0 ≤ Tno n := by linarith [hc n, h2 n]
  have hlate : Tno n ≤ 2 * max (T₀ n) (c n * (σ n - L n / R n)) := by
    have hh := late_of_Ldomain (hc n) (hTn n) (h2 n) (hR1 n) (hL n)
      (le_max_right (T₀ n) (c n * (σ n - L n / R n)))
    linarith
  apply neck_scale_lower_bound_of_accuracy (recordsK n) hanti hTno0 (Nat.cast_add_one_pos n)
    (hc n) (hρc n) hlate (hNT n) hacc ?_ i hi b
  intro j hj
  exact hn ((Ho n).time j.succ) (by linarith)

theorem j6_on_tail_of_accuracy_delta
    {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {q : Surgery.Topology.CutoffParameters}
    {T₀ c σ L R Tno Tn : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i q)
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n)
    (h2 : ∀ n, 2 * c n < Tno n) (hNT : ∀ n : ℕ, (n : ℝ) + 1 ≤ Tno n)
    (hR1 : ∀ n, 1 ≤ R n) (hL : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hacc : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1))
    (hdelta : Tendsto q.delta atTop (𝓝 0))
    (hρc : ∀ n : ℕ, q.neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c (φ n))
        (max (((n : ℝ) + 1) / c (φ n)) (q.neckRadius (Tno (φ n)) ^ 2)⁻¹) ≤
      ((recordsK (φ n) i hi).static b).neck.scale := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (j6_eventually_of_accuracy_delta recordsK hc hTn h2 hNT hR1 hL hanti hacc hdelta hρc)
  let φ : ℕ → ℕ := fun n => n + N
  refine ⟨φ, fun i j hij => Nat.add_lt_add_right hij N, ?_⟩
  intro n i hi b
  have hpaid := hN (n + N) (Nat.le_add_left N n) i hi b
  have hm : (n : ℝ) + 1 ≤ ((φ n : ℕ) : ℝ) + 1 := by
    dsimp only [φ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hcpos := hc (φ n)
  have hd := div_le_div_of_nonneg_right hm hcpos.le
  have hmax := max_le_max hd
    (max_le_max hd (le_refl (q.neckRadius (Tno (φ n)) ^ 2)⁻¹))
  exact (mul_le_mul hm hmax (by positivity) (by positivity)).trans hpaid

end DifferentialGeometry.RicciFlow.LongTime
