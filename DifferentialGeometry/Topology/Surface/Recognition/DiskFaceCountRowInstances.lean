module

public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRow
public import DifferentialGeometry.Topology.Surface.Recognition.SolidTorusSphereFacePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem localTrivialization_of_homeomorph_prod {B C F : Type*} [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace F] (Θ : B ≃ₜ C × F) :
    ∀ c : C, ∃ U ∈ 𝓝 c, ∃ e : (fun b => (Θ b).1) ⁻¹' U ≃ₜ U × F,
      ∀ x : (fun b => (Θ b).1) ⁻¹' U, ((e x).1 : C) = (Θ x.1).1 := fun c => by
  refine ⟨univ, Filter.univ_mem, (Homeomorph.setCongr (preimage_univ (f := fun b => (Θ b).1))).trans
    ((Homeomorph.Set.univ B).trans (Θ.trans
      ((Homeomorph.Set.univ C).symm.prodCongr (Homeomorph.refl F)))), fun x => rfl⟩

def bandPoint (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) : (sphereBand : Set SphereTwo) :=
  ⟨bandParam q, by rw [← range_bandParam]; exact mem_range_self q⟩

theorem continuous_bandPoint : Continuous bandPoint :=
  continuous_bandParam.subtype_mk _

theorem bijective_bandPoint : Bijective bandPoint :=
  ⟨fun a b h => injective_bandParam (congrArg Subtype.val h), fun p => by
    have hp : p.1 ∈ range bandParam := by
      rw [range_bandParam]
      exact p.2
    obtain ⟨q, hq⟩ := hp
    exact ⟨q, Subtype.ext hq⟩⟩

def bandHomeo : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 ≃ₜ (sphereBand : Set SphereTwo) :=
  (continuous_bandPoint).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective bandPoint bijective_bandPoint)

theorem bandHomeo_apply (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) :
    bandHomeo q = bandPoint q := rfl

def bandTriv : (sphereBand : Set SphereTwo) ≃ₜ Icc (0 : ℝ) 1 × Circle :=
  bandHomeo.symm.trans (Homeomorph.prodComm _ _ |>.trans
    ((Homeomorph.refl _).prodCongr sphereTwoCircleHomeomorph))

def bandProj (b : (sphereBand : Set SphereTwo)) : Icc (0 : ℝ) 1 :=
  (bandTriv b).1

theorem continuous_bandProj : Continuous bandProj :=
  continuous_fst.comp bandTriv.continuous

theorem bandProj_bandPoint (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) :
    bandProj (bandPoint q) = q.2 := by
  change (bandTriv (bandHomeo q)).1 = q.2
  simp [bandTriv]

theorem bandProj_locallyTrivial :
    ∀ c : Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 c, ∃ e : bandProj ⁻¹' U ≃ₜ U × Circle,
      ∀ x : bandProj ⁻¹' U, ((e x).1 : Icc (0 : ℝ) 1) = bandProj x.1 :=
  localTrivialization_of_homeomorph_prod bandTriv

theorem isCompact_sphereBand : IsCompact (sphereBand : Set SphereTwo) := by
  rw [← range_bandParam]
  exact isCompact_range continuous_bandParam

theorem capParam_disjoint : Pairwise (Disjoint on fun i : Fin 2 => range (capParam i)) := by
  intro i j hij
  have h : Disjoint (sphereCap i) (sphereCap j) :=
    solidTorusSphereFace.disk_disjoint hij
  simpa only [Function.onFun, range_capParam] using h

theorem capParam_cover :
    (⋃ i : Fin 2, range (capParam i)) ∪ sphereBand = univ := by
  have h := solidTorusSphereFace.cover
  simpa only [solidTorusSphereFace, iUnion_const, range_capParam] using h

theorem capParam_inter_band :
    (⋃ i : Fin 2, range (capParam i)) ∩ sphereBand =
      ⋃ i : Fin 2, capParam i '' diskSphere 2 := by
  rw [iUnion_inter]
  refine iUnion_congr fun i => ?_
  rw [range_capParam, capParam_diskSphere]

theorem capParam_boundary :
    ⋃ i : Fin 2, capParam i '' diskSphere 2 =
      Subtype.val '' (bandProj ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) := by
  ext p
  simp only [mem_iUnion, capParam_diskSphere, cap_inter_band_eq]
  rw [boundary_Icc]
  constructor
  · rintro ⟨i, q, hq, rfl⟩
    refine ⟨bandPoint q, ?_, rfl⟩
    rw [mem_preimage, bandProj_bandPoint]
    rcases capEndT_cases i with h | h
    · left
      exact Subtype.ext (hq.trans h)
    · right
      exact Subtype.ext (hq.trans h)
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨q, rfl⟩ := bijective_bandPoint.2 b
    rw [mem_preimage, bandProj_bandPoint] at hb
    rcases hb with h | h
    · refine ⟨0, q, ?_, rfl⟩
      have h0 : (q.2 : ℝ) = 0 := congrArg Subtype.val h
      show (q.2 : ℝ) = capEndT 0
      rw [h0]
      norm_num [capEndT, capSign]
    · refine ⟨1, q, ?_, rfl⟩
      have h1 : (q.2 : ℝ) = 1 := congrArg Subtype.val (mem_singleton_iff.mp h)
      show (q.2 : ℝ) = capEndT 1
      rw [h1]
      norm_num [capEndT, capSign]

theorem sphere_band_card : Fintype.card (Fin 2) = 2 :=
  (disk_face_count_row (C := Icc (0 : ℝ) 1) capParam continuous_capParam
    injective_capParam capParam_disjoint sphereBand isCompact_sphereBand
    bandProj continuous_bandProj bandProj_locallyTrivial capParam_cover
    capParam_inter_band capParam_boundary).1 ⟨Homeomorph.refl _⟩

theorem sphere_band_unique {ι : Type*} [Fintype ι] (h : ι → Disk 2 → SphereTwo)
    (hh : ∀ i, Continuous (h i)) (hinj : ∀ i, Injective (h i))
    (hdisj : Pairwise (Disjoint on fun i => range (h i)))
    (hcover : (⋃ i, range (h i)) ∪ sphereBand = univ)
    (hAB : (⋃ i, range (h i)) ∩ sphereBand = ⋃ i, h i '' diskSphere 2)
    (hbd : ⋃ i, h i '' diskSphere 2 =
      Subtype.val '' (bandProj ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1))) :
    Fintype.card ι = 2 :=
  (disk_face_count_row (C := Icc (0 : ℝ) 1) h hh hinj hdisj sphereBand isCompact_sphereBand
    bandProj continuous_bandProj bandProj_locallyTrivial hcover hAB hbd).1
    ⟨Homeomorph.refl _⟩

end DifferentialGeometry.Topology.Surface
