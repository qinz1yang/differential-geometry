module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

section

set_option autoImplicit false

open Set Filter

open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Topology.EMetricSpace.Cauchy


private theorem exists_nnreal_mul_ofReal_lt {C : ℝ≥0} {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal ((C : ℝ) * δ) < ε := by
  obtain ⟨δ₀, hδ₀_nonneg, hδ₀_pos, hδ₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ₀_real : 0 < δ₀ := ENNReal.ofReal_pos.mp hδ₀_pos
  set c : ℝ := (C : ℝ) with hc_def
  have hc_nonneg : 0 ≤ c := C.2
  have hc1_pos : 0 < c + 1 := by linarith
  refine ⟨δ₀ / (c + 1), div_pos hδ₀_real hc1_pos, ?_⟩
  have hmul : c * (δ₀ / (c + 1)) < δ₀ := by
    have hfrac : c / (c + 1) < 1 := by
      rw [div_lt_one hc1_pos]
      linarith
    calc
      c * (δ₀ / (c + 1)) = δ₀ * (c / (c + 1)) := by ring
      _ < δ₀ * 1 := mul_lt_mul_of_pos_left hfrac hδ₀_real
      _ = δ₀ := mul_one δ₀
  rw [hc_def]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ₀_real).mpr hmul |>.trans hδ₀_lt

theorem map_of_lipschitzOnWith {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {s : Set ℝ} {C : ℝ≥0} (hγ : LipschitzOnWith C γ s)
    {l : Filter ℝ} (hl : _root_.Cauchy l) (hls : l ≤ 𝓟 s) :
    _root_.Cauchy (Filter.map γ l) := by
  rw [EMetric.cauchy_iff] at hl ⊢
  refine ⟨((Filter.map_neBot_iff γ).mpr (Filter.neBot_iff.mpr hl.1)).ne', ?_⟩
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_nnreal_mul_ofReal_lt (C := C) hε
  obtain ⟨t, ht, hdiam⟩ := hl.2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  refine ⟨γ '' (t ∩ s), Filter.image_mem_map (inter_mem ht (hls (mem_principal_self s))), ?_⟩
  rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩ _ ⟨y, ⟨hy, hys⟩, rfl⟩
  have hxy := hdiam x hx y hy
  rw [edist_dist, Real.dist_eq] at hxy
  have hreal : |x - y| < δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hxy
  have hparam : edist x y = ENNReal.ofReal |x - y| := by
    rw [edist_dist, Real.dist_eq]
  calc
    edist (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y := hγ hxs hys
    _ = (C : ℝ≥0∞) * ENNReal.ofReal |x - y| := by rw [hparam]
    _ = ENNReal.ofReal ((C : ℝ) * |x - y|) := by
      rw [show (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) by
        rw [ENNReal.ofReal_coe_nnreal]]
      exact (ENNReal.ofReal_mul C.2).symm
    _ ≤ ENNReal.ofReal ((C : ℝ) * δ) := by
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreal.le C.2)
    _ < ε := hδ_lt

theorem map_nhdsLT_of_lipschitzOnWith {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hab : a < b) {C : ℝ≥0}
    (hγ : LipschitzOnWith C γ (Set.Ioo a b)) :
    _root_.Cauchy (Filter.map γ (nhdsWithin b (Set.Iio b))) := by
  refine map_of_lipschitzOnWith hγ ?_ ?_
  · exact cauchy_nhds.mono (nhdsWithin_le_nhds)
  · rw [le_principal_iff]
    exact Ioo_mem_nhdsLT hab

theorem cauchySeq_comp_of_lipschitzOnWith {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {s : Set ℝ} {C : ℝ≥0} (hγ : LipschitzOnWith C γ s)
    {t : ℕ → ℝ} {T : ℝ} (ht : Tendsto t atTop (𝓝 T)) (hs : s ∈ 𝓝 T) :
    CauchySeq (fun n => γ (t n)) := by
  have hl : _root_.Cauchy (Filter.map t atTop) := ht.cauchySeq
  have hls : Filter.map t atTop ≤ 𝓟 s := by
    rw [le_principal_iff]
    exact ht.eventually hs
  change _root_.Cauchy (Filter.map (fun n => γ (t n)) atTop)
  have h := map_of_lipschitzOnWith hγ hl hls
  rw [Filter.map_map] at h
  exact h


end DifferentialGeometry.Topology.EMetricSpace.Cauchy

end
