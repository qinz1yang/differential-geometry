module

public import DifferentialGeometry.Topology.MetricSpace.SegmentExtension
public import DifferentialGeometry.Topology.MetricSpace.Geodesic

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped NNReal

namespace Metric

structure GeodesicRepresentative {X : Type*} [MetricSpace X] (p : X) where
  length : ℝ
  length_pos : 0 < length
  curve : Icc (0 : ℝ) length → X
  isometry : Isometry curve
  start : curve ⟨0, le_rfl, length_pos.le⟩ = p

namespace GeodesicRepresentative

variable {X : Type*} [MetricSpace X] {p : X}

noncomputable def path (σ : GeodesicRepresentative p) : ℝ → X :=
  IccExtend σ.length_pos.le σ.curve

theorem path_of_mem (σ : GeodesicRepresentative p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) σ.length) : σ.path t = σ.curve ⟨t, ht⟩ :=
  IccExtend_of_mem σ.length_pos.le σ.curve ht

theorem path_zero (σ : GeodesicRepresentative p) : σ.path 0 = p := by
  rw [σ.path_of_mem ⟨le_rfl, σ.length_pos.le⟩, σ.start]

theorem dist_path (σ : GeodesicRepresentative p) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) σ.length) (ht : t ∈ Icc (0 : ℝ) σ.length) :
    dist (σ.path s) (σ.path t) = |s - t| := by
  let L : ℝ≥0 := ⟨σ.length, σ.length_pos.le⟩
  let γ : ℝ → X := fun u => σ.path (u * σ.length)
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      u * σ.length ∈ Icc (0 : ℝ) σ.length :=
    ⟨mul_nonneg hu.1 σ.length_pos.le, by nlinarith [hu.2, σ.length_pos.le]⟩
  have hγeq (u v : Icc (0 : ℝ) 1) :
      dist (γ u) (γ v) = (L : ℝ) * dist u v := by
    dsimp only [γ, path]
    rw [σ.isometry.dist_IccExtend σ.length_pos.le (hmem u u.property) (hmem v v.property)]
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [← sub_mul, abs_mul, abs_of_nonneg σ.length_pos.le]
    exact mul_comm _ _
  have hγ : LipschitzOnWith L γ (Icc (0 : ℝ) 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun u hu v hv => by
      rw [hγeq ⟨u, hu⟩ ⟨v, hv⟩, Subtype.dist_eq])
  have hxy : dist (γ 0) (γ 1) = (L : ℝ) := by
    simpa [L, Subtype.dist_eq] using hγeq ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have hmin : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ 0) (γ t) = t * dist (γ 0) (γ 1) ∧
      dist (γ t) (γ 1) = (1 - t) * dist (γ 0) (γ 1) := by
    intro t ht
    constructor
    · rw [hγeq ⟨0, by norm_num⟩ ⟨t, ht⟩, hxy]
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
      ring
    · rw [hγeq ⟨t, ht⟩ ⟨1, by norm_num⟩, hxy]
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring
  have hcore := dist_of_minimizing_geodesic (x := γ 0) (y := γ 1) (L := L)
    hxy hγ rfl rfl hmin
  let u : ℝ := s / σ.length
  let v : ℝ := t / σ.length
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [u]
    exact ⟨div_nonneg hs.1 σ.length_pos.le, (div_le_one σ.length_pos).mpr hs.2⟩
  have hv : v ∈ Icc (0 : ℝ) 1 := by
    dsimp only [v]
    exact ⟨div_nonneg ht.1 σ.length_pos.le, (div_le_one σ.length_pos).mpr ht.2⟩
  have hus : u * σ.length = s := by
    dsimp only [u]
    field_simp [σ.length_pos.ne']
  have hvt : v * σ.length = t := by
    dsimp only [v]
    field_simp [σ.length_pos.ne']
  have hmain := hcore u hu v hv
  dsimp only [γ] at hmain
  rw [hus, hvt, hxy] at hmain
  rw [hmain]
  have hL : (L : ℝ) = σ.length := rfl
  rw [hL]
  dsimp only [u, v]
  rw [← sub_div, abs_div, abs_of_pos σ.length_pos]
  exact div_mul_cancel₀ _ σ.length_pos.ne'

theorem dist_base_path (σ : GeodesicRepresentative p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) σ.length) : dist p (σ.path t) = t := by
  simpa only [σ.path_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] using
    σ.dist_path ⟨le_rfl, σ.length_pos.le⟩ ht

def shorten (σ : GeodesicRepresentative p) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ σ.length) : GeodesicRepresentative p where
  length := r
  length_pos := hr
  curve := fun t => σ.curve ⟨t, t.property.1, t.property.2.trans hle⟩
  isometry := by
    apply Isometry.of_dist_eq
    intro s t
    rw [σ.isometry.dist_eq]
    rfl
  start := σ.start

theorem shorten_path (σ : GeodesicRepresentative p) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ σ.length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) r) :
    (σ.shorten hr hle).path t = σ.path t := by
  rw [(σ.shorten hr hle).path_of_mem ht,
    σ.path_of_mem ⟨ht.1, ht.2.trans hle⟩]
  rfl

instance [Subsingleton X] : IsEmpty (GeodesicRepresentative p) := by
  refine ⟨fun σ => ?_⟩
  have h := σ.dist_base_path ⟨σ.length_pos.le, le_rfl⟩
  have hz : dist p (σ.path σ.length) = 0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
  exact σ.length_pos.ne (hz.symm.trans h)

end GeodesicRepresentative

end Metric
