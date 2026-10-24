import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExtPortCuspsXPI

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExtPortXPI

def radClamp (r : ℝ) : ℝ := max (1 / 2) (min 3 r)

theorem radClamp_bounds (r : ℝ) : 1 / 2 ≤ radClamp r ∧ radClamp r ≤ 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem radClamp_of_mem {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3) : radClamp r = r := by
  rw [radClamp, min_eq_right h2, max_eq_right h1]

theorem continuous_radClamp : Continuous radClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem norm_scaled (x : carrierW.Carrier) (r : ℝ) :
    ‖(radClamp r / rad x) • x.val.1.down‖ = radClamp r := by
  have hx := rad_pos x
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [(radClamp_bounds r).1])
    hx.le)]
  exact div_mul_cancel₀ _ hx.ne'

def scalePt (x : carrierW.Carrier) (r : ℝ) : carrierW.Carrier :=
  ⟨(ULift.up ((radClamp r / rad x) • x.val.1.down), x.val.2), by
    apply (mem_planarSet_iff (Or.inl rfl) _).mpr
    apply (mem_planarModel_two _).mpr
    change ‖(radClamp r / rad x) • x.val.1.down‖ ≤ 3 ∧
      1 / 2 ≤ ‖(radClamp r / rad x) • x.val.1.down‖
    rw [norm_scaled]
    exact ⟨(radClamp_bounds r).2, (radClamp_bounds r).1⟩⟩

theorem rad_scalePt (x : carrierW.Carrier) (r : ℝ) :
    rad (scalePt x r) = radClamp r :=
  norm_scaled x r

theorem rad_scalePt_of_mem (x : carrierW.Carrier) {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3) :
    rad (scalePt x r) = r := by
  rw [rad_scalePt, radClamp_of_mem h1 h2]

theorem scalePt_rad (x : carrierW.Carrier) : scalePt x (rad x) = x := by
  have hb := rad_bounds x
  have hx := rad_pos x
  apply Subtype.ext
  change ((ULift.up ((radClamp (rad x) / rad x) • x.val.1.down), x.val.2) :
    PlaneLift.{0} × Circle) = x.val
  rw [radClamp_of_mem hb.1 hb.2, div_self hx.ne', one_smul]

theorem scalePt_snd (x : carrierW.Carrier) (r : ℝ) :
    (scalePt x r).val.2 = x.val.2 :=
  rfl

theorem continuous_scalePt (x : carrierW.Carrier) : Continuous (scalePt x) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ continuous_const
  exact continuous_uliftUp.comp
    (((continuous_radClamp.div_const _).smul continuous_const))

theorem tendsto_scalePt (x : carrierW.Carrier) :
    Tendsto (scalePt x) (𝓝 (rad x)) (𝓝 x) := by
  have h := (continuous_scalePt x).tendsto (rad x)
  rwa [scalePt_rad] at h

theorem exists_scale_above (x : carrierW.Carrier) (hx : rad x < 3)
    {U : Set carrierW.Carrier} (hU : U ∈ 𝓝 x) {b : ℝ} (hb : rad x < b) :
    ∃ r, rad x < r ∧ r < b ∧ r ≤ 3 ∧ scalePt x r ∈ U := by
  have h1 : ∀ᶠ r in 𝓝[>] (rad x), scalePt x r ∈ U :=
    ((tendsto_scalePt x).mono_left nhdsWithin_le_nhds) hU
  have h2 : ∀ᶠ r in 𝓝[>] (rad x), r ∈ Ioo (rad x) (min b 3) :=
    Ioo_mem_nhdsGT (lt_min hb hx)
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  exact ⟨r, hr2.1, lt_of_lt_of_le hr2.2 (min_le_left _ _),
    (lt_of_lt_of_le hr2.2 (min_le_right _ _)).le, hr1⟩

theorem exists_scale_below (x : carrierW.Carrier) (hx : 1 / 2 < rad x)
    {U : Set carrierW.Carrier} (hU : U ∈ 𝓝 x) {a : ℝ} (ha : a < rad x) :
    ∃ r, a < r ∧ r < rad x ∧ 1 / 2 ≤ r ∧ scalePt x r ∈ U := by
  have h1 : ∀ᶠ r in 𝓝[<] (rad x), scalePt x r ∈ U :=
    ((tendsto_scalePt x).mono_left nhdsWithin_le_nhds) hU
  have h2 : ∀ᶠ r in 𝓝[<] (rad x), r ∈ Ioo (max a (1 / 2)) (rad x) :=
    Ioo_mem_nhdsLT (max_lt ha hx)
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  exact ⟨r, lt_of_le_of_lt (le_max_left _ _) hr2.1, hr2.2,
    (lt_of_le_of_lt (le_max_right _ _) hr2.1).le, hr1⟩

theorem interior_rad_le {c : ℝ} (hc : c < 3) :
    interior {y : carrierW.Carrier | rad y ≤ c} ⊆ {y | rad y < c} := by
  intro x hx
  have hxc : rad x ≤ c :=
    (interior_subset hx : x ∈ {y : carrierW.Carrier | rad y ≤ c})
  rcases lt_or_eq_of_le hxc with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr1, -, hr3, hr4⟩ :=
      exists_scale_above x (h ▸ hc) (isOpen_interior.mem_nhds hx) (lt_add_one (rad x))
    have hy := interior_subset hr4
    change rad (scalePt x r) ≤ c at hy
    rw [rad_scalePt_of_mem x (by linarith [(rad_bounds x).1]) hr3] at hy
    linarith

theorem interior_le_rad {c : ℝ} (hc : 1 / 2 < c) :
    interior {y : carrierW.Carrier | c ≤ rad y} ⊆ {y | c < rad y} := by
  intro x hx
  have hxc : c ≤ rad x :=
    (interior_subset hx : x ∈ {y : carrierW.Carrier | c ≤ rad y})
  rcases lt_or_eq_of_le hxc with h | h
  · exact h
  · exfalso
    obtain ⟨r, -, hr2, hr3, hr4⟩ :=
      exists_scale_below x (h ▸ hc) (isOpen_interior.mem_nhds hx) (sub_one_lt (rad x))
    have hy := interior_subset hr4
    change c ≤ rad (scalePt x r) at hy
    rw [rad_scalePt_of_mem x hr3 (by linarith [(rad_bounds x).2])] at hy
    linarith

theorem not_mem_relInt {A S : Set carrierW.Carrier} {x : carrierW.Carrier}
    (h : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ A ∧ y ∉ S) : x ∉ relInt A S := by
  rintro ⟨x', hx', rfl⟩
  rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hx'
  obtain ⟨u, hu, hus⟩ := hx'
  obtain ⟨y, hyu, hyA, hyS⟩ := h u hu
  exact hyS (hus (show (⟨y, hyA⟩ : A) ∈ Subtype.val ⁻¹' u from hyu))

theorem mem_relInt_of_isOpen {A S O : Set carrierW.Carrier} (hO : IsOpen O)
    (hOS : A ∩ O ⊆ S) {x : carrierW.Carrier} (hxA : x ∈ A) (hxO : x ∈ O) :
    x ∈ relInt A S := by
  refine ⟨⟨x, hxA⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO) ?_
  intro y hy
  exact hOS ⟨y.2, hy⟩

theorem relInt_subset (A S : Set carrierW.Carrier) : relInt A S ⊆ A ∩ S := by
  rintro _ ⟨x', hx', rfl⟩
  exact ⟨x'.2, (interior_subset hx' : x' ∈ Subtype.val ⁻¹' S)⟩

theorem relInt_empty (A : Set carrierW.Carrier) : relInt A ∅ = ∅ :=
  Set.eq_empty_of_subset_empty ((relInt_subset A ∅).trans inter_subset_right)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExtPortXPI
