module

public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartitionSphereAndTorus
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Metric

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem norm_sq_three (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem mem_sphere_three_iff {v : E3} :
    v ∈ sphere (0 : E3) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_three]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).symm

theorem mem_sphere_two_iff {v : E2} :
    v ∈ sphere (0 : E2) 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).symm

theorem ext_three {v w : E3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i
  fin_cases i <;> assumption

theorem ext_two {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i <;> assumption

def sphereHeight (p : SphereTwo) : ℝ :=
  (p : E3) 2

theorem continuous_sphereHeight : Continuous sphereHeight :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val

def capSign (i : Fin 2) : ℝ :=
  if i = 0 then -1 else 1

theorem capSign_sq (i : Fin 2) : capSign i ^ 2 = 1 := by
  unfold capSign
  split_ifs <;> norm_num

theorem capSign_mul_self (i : Fin 2) : capSign i * capSign i = 1 := by
  rw [← sq, capSign_sq]

def sphereCap (i : Fin 2) : Set SphereTwo :=
  {p | 1 / 2 ≤ capSign i * sphereHeight p}

def sphereBand : Set SphereTwo :=
  {p | |sphereHeight p| ≤ 1 / 2}

def capVec (i : Fin 2) (v : E2) : E3 :=
  !₂[Real.sqrt 3 / 2 * v 0, Real.sqrt 3 / 2 * v 1,
    capSign i * Real.sqrt (1 - 3 / 4 * (v 0 ^ 2 + v 1 ^ 2))]

theorem sqrt_three_half_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem capVec_apply (i : Fin 2) (v : E2) :
    capVec i v 0 = Real.sqrt 3 / 2 * v 0 ∧ capVec i v 1 = Real.sqrt 3 / 2 * v 1 ∧
      capVec i v 2 = capSign i * Real.sqrt (1 - 3 / 4 * (v 0 ^ 2 + v 1 ^ 2)) := by
  simp [capVec]

theorem capVec_mem (i : Fin 2) (v : Disk 2) :
    capVec i (v : E2) ∈ sphere (0 : E3) 1 := by
  have hv : (v : E2) 0 ^ 2 + (v : E2) 1 ^ 2 ≤ 1 := by
    rw [← DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]
    have := mem_closedBall_zero_iff.mp v.2
    nlinarith [norm_nonneg (v : E2)]
  rw [mem_sphere_three_iff]
  obtain ⟨a0, a1, a2⟩ := capVec_apply i (v : E2)
  rw [a0, a1, a2, mul_pow, mul_pow, mul_pow, sqrt_three_half_sq, capSign_sq,
    Real.sq_sqrt (by nlinarith)]
  ring

def capParam (i : Fin 2) (v : Disk 2) : SphereTwo :=
  ⟨capVec i v, capVec_mem i v⟩

theorem continuous_capParam (i : Fin 2) : Continuous (capParam i) := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous fun v : Disk 2 => (v : E2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous fun v : Disk 2 => (v : E2) 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  simp only [capVec]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun k => by
      fin_cases k
      · exact continuous_const.mul h0
      · exact continuous_const.mul h1
      · exact continuous_const.mul
          ((continuous_const.sub (continuous_const.mul ((h0.pow 2).add (h1.pow 2)))).sqrt))

theorem sqrt_three_half_ne_zero : Real.sqrt 3 / 2 ≠ 0 := by
  positivity

theorem injective_capParam (i : Fin 2) : Injective (capParam i) := by
  intro v w h
  have h' : capVec i v = capVec i w := congrArg Subtype.val h
  obtain ⟨a0, a1, -⟩ := capVec_apply i v
  obtain ⟨b0, b1, -⟩ := capVec_apply i w
  apply Subtype.ext
  apply ext_two
  · have := congrFun (congrArg (fun x : E3 => (x : Fin 3 → ℝ)) h') 0
    simp only at this
    rw [a0, b0] at this
    exact mul_left_cancel₀ sqrt_three_half_ne_zero this
  · have := congrFun (congrArg (fun x : E3 => (x : Fin 3 → ℝ)) h') 1
    simp only at this
    rw [a1, b1] at this
    exact mul_left_cancel₀ sqrt_three_half_ne_zero this

theorem half_eq_sqrt_quarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sphere_coords (p : SphereTwo) :
    (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 :=
  mem_sphere_three_iff.mp p.2

theorem disk_sq_le (v : Disk 2) : (v : E2) 0 ^ 2 + (v : E2) 1 ^ 2 ≤ 1 := by
  rw [← DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]
  have := mem_closedBall_zero_iff.mp v.2
  nlinarith [norm_nonneg (v : E2)]

theorem capSign_mul_height_capParam (i : Fin 2) (v : Disk 2) :
    capSign i * sphereHeight (capParam i v) =
      Real.sqrt (1 - 3 / 4 * ((v : E2) 0 ^ 2 + (v : E2) 1 ^ 2)) := by
  change capSign i * capVec i v 2 = _
  rw [(capVec_apply i v).2.2, ← mul_assoc, capSign_mul_self, one_mul]

def capPre (p : SphereTwo) : E2 :=
  !₂[(p : E3) 0 / (Real.sqrt 3 / 2), (p : E3) 1 / (Real.sqrt 3 / 2)]

theorem capPre_sq (p : SphereTwo) :
    capPre p 0 ^ 2 + capPre p 1 ^ 2 = 4 / 3 * (1 - sphereHeight p ^ 2) := by
  have h := sphere_coords p
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [capPre, sphereHeight]
  simp [div_pow, hs]
  field_simp
  linarith [h]

theorem capPre_mem (p : SphereTwo) (hz : 1 / 4 ≤ sphereHeight p ^ 2) :
    capPre p ∈ closedBall (0 : E2) 1 := by
  rw [mem_closedBall_zero_iff]
  have h2 : ‖capPre p‖ ^ 2 ≤ 1 := by
    rw [DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two, capPre_sq]
    linarith
  nlinarith [norm_nonneg (capPre p)]

theorem capSign_abs (i : Fin 2) : |capSign i| = 1 := by
  unfold capSign
  split_ifs <;> norm_num

theorem capParam_capPre (i : Fin 2) (p : SphereTwo)
    (hp : 1 / 2 ≤ capSign i * sphereHeight p) :
    capParam i ⟨capPre p, capPre_mem p (by
      have := capSign_sq i
      nlinarith [sq_nonneg (capSign i * sphereHeight p)])⟩ = p := by
  apply Subtype.ext
  change capVec i (capPre p) = (p : E3)
  obtain ⟨a0, a1, a2⟩ := capVec_apply i (capPre p)
  have hr := sqrt_three_half_ne_zero
  apply ext_three
  · rw [a0]
    simp only [capPre]
    simp
    field_simp
  · rw [a1]
    simp only [capPre]
    simp
    field_simp
  · rw [a2, capPre_sq]
    have hz : 1 - 3 / 4 * (4 / 3 * (1 - sphereHeight p ^ 2)) = sphereHeight p ^ 2 := by
      ring
    rw [hz, Real.sqrt_sq_eq_abs]
    have habs : |sphereHeight p| = capSign i * sphereHeight p := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < capSign i * sphereHeight p), abs_mul,
        capSign_abs, one_mul]
    rw [habs, ← mul_assoc, capSign_mul_self, one_mul]
    rfl

theorem range_capParam (i : Fin 2) : range (capParam i) = sphereCap i := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    change 1 / 2 ≤ capSign i * sphereHeight (capParam i v)
    rw [capSign_mul_height_capParam, half_eq_sqrt_quarter]
    exact Real.sqrt_le_sqrt (by linarith [disk_sq_le v])
  · intro hp
    exact ⟨_, capParam_capPre i p hp⟩

theorem capParam_diskSphere (i : Fin 2) :
    capParam i '' diskSphere 2 = sphereCap i ∩ sphereBand := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hq : (v : E2) 0 ^ 2 + (v : E2) 1 ^ 2 = 1 := by
      rw [← DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two, mem_diskSphere.mp hv]
      norm_num
    have hsz : capSign i * sphereHeight (capParam i v) = 1 / 2 := by
      rw [capSign_mul_height_capParam, hq, half_eq_sqrt_quarter]
      norm_num
    refine ⟨hsz.ge, ?_⟩
    change |sphereHeight (capParam i v)| ≤ 1 / 2
    have : |capSign i * sphereHeight (capParam i v)| = 1 / 2 := by
      rw [hsz]
      norm_num
    rw [abs_mul, capSign_abs, one_mul] at this
    exact this.le
  · rintro ⟨hc, hb⟩
    change 1 / 2 ≤ capSign i * sphereHeight p at hc
    change |sphereHeight p| ≤ 1 / 2 at hb
    have habs : |capSign i * sphereHeight p| = |sphereHeight p| := by
      rw [abs_mul, capSign_abs, one_mul]
    have hsz : capSign i * sphereHeight p = 1 / 2 :=
      le_antisymm ((le_abs_self _).trans (habs ▸ hb)) hc
    refine ⟨_, ?_, capParam_capPre i p hc⟩
    rw [mem_diskSphere]
    change ‖capPre p‖ = 1
    have hz2 : sphereHeight p ^ 2 = 1 / 4 := by
      have := capSign_sq i
      have h2 : (capSign i * sphereHeight p) ^ 2 = 1 / 4 := by
        rw [hsz]
        norm_num
      rw [mul_pow, this, one_mul] at h2
      exact h2
    have h2 : ‖capPre p‖ ^ 2 = 1 := by
      rw [DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two, capPre_sq, hz2]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

def bandVec (θ : E2) (t : ℝ) : E3 :=
  !₂[Real.sqrt (1 - (t - 1 / 2) ^ 2) * θ 0, Real.sqrt (1 - (t - 1 / 2) ^ 2) * θ 1, t - 1 / 2]

theorem bandVec_apply (θ : E2) (t : ℝ) :
    bandVec θ t 0 = Real.sqrt (1 - (t - 1 / 2) ^ 2) * θ 0 ∧
      bandVec θ t 1 = Real.sqrt (1 - (t - 1 / 2) ^ 2) * θ 1 ∧ bandVec θ t 2 = t - 1 / 2 := by
  simp [bandVec]

theorem bandVec_mem (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) :
    bandVec q.1 q.2 ∈ sphere (0 : E3) 1 := by
  have hθ := mem_sphere_two_iff.mp q.1.2
  have ht0 := q.2.2.1
  have ht1 := q.2.2.2
  rw [mem_sphere_three_iff]
  obtain ⟨a0, a1, a2⟩ := bandVec_apply (q.1 : E2) q.2
  rw [a0, a1, a2, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
  linear_combination (1 - ((q.2 : ℝ) - 1 / 2) ^ 2) * hθ

def bandParam (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) : SphereTwo :=
  ⟨bandVec q.1 q.2, bandVec_mem q⟩

theorem sphereHeight_bandParam (q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1) :
    sphereHeight (bandParam q) = (q.2 : ℝ) - 1 / 2 :=
  (bandVec_apply (q.1 : E2) q.2).2.2

theorem continuous_bandParam : Continuous bandParam := by
  refine Continuous.subtype_mk ?_ _
  have hθ0 : Continuous fun q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 => (q.1 : E2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hθ1 : Continuous fun q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 => (q.1 : E2) 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hr : Continuous fun q : sphere (0 : E2) 1 × Icc (0 : ℝ) 1 =>
      Real.sqrt (1 - ((q.2 : ℝ) - 1 / 2) ^ 2) :=
    (continuous_const.sub ((ht.sub continuous_const).pow 2)).sqrt
  simp only [bandVec]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun k => by
      fin_cases k
      · exact hr.mul hθ0
      · exact hr.mul hθ1
      · exact ht.sub continuous_const)

theorem band_radius_pos (t : Icc (0 : ℝ) 1) : 0 < Real.sqrt (1 - ((t : ℝ) - 1 / 2) ^ 2) := by
  have := t.2.1
  have := t.2.2
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem injective_bandParam : Injective bandParam := by
  rintro ⟨θ, t⟩ ⟨θ', t'⟩ h
  have h' : bandVec θ t = bandVec θ' t' := congrArg Subtype.val h
  have hc : ∀ k, bandVec θ t k = bandVec θ' t' k := fun k => by rw [h']
  obtain ⟨a0, a1, a2⟩ := bandVec_apply (θ : E2) t
  obtain ⟨b0, b1, b2⟩ := bandVec_apply (θ' : E2) t'
  have htt : (t : ℝ) = t' := by
    have := hc 2
    rw [a2, b2] at this
    linarith
  have htt' : t = t' := Subtype.ext htt
  subst htt'
  have hr := (band_radius_pos t).ne'
  have h0 := hc 0
  have h1 := hc 1
  rw [a0, b0] at h0
  rw [a1, b1] at h1
  refine Prod.ext (Subtype.ext (ext_two ?_ ?_)) rfl
  · exact mul_left_cancel₀ hr h0
  · exact mul_left_cancel₀ hr h1

def bandPreθ (p : SphereTwo) : E2 :=
  !₂[(p : E3) 0 / Real.sqrt (1 - sphereHeight p ^ 2),
    (p : E3) 1 / Real.sqrt (1 - sphereHeight p ^ 2)]

theorem bandParam_surj (p : SphereTwo) (hp : |sphereHeight p| ≤ 1 / 2) :
    ∃ q, bandParam q = p := by
  have hz2 : sphereHeight p ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hp
    nlinarith
  have hpos : 0 < 1 - sphereHeight p ^ 2 := by linarith
  have hsq : Real.sqrt (1 - sphereHeight p ^ 2) ^ 2 = 1 - sphereHeight p ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 - sphereHeight p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hc := sphere_coords p
  have hθ : bandPreθ p ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_two_iff]
    simp only [bandPreθ]
    simp [div_pow, hsq]
    field_simp
    simp only [sphereHeight] at hsq hpos ⊢
    linarith
  have ht : sphereHeight p + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    have := abs_le.mp hp
    constructor <;> linarith
  refine ⟨(⟨bandPreθ p, hθ⟩, ⟨_, ht⟩), Subtype.ext ?_⟩
  change bandVec (bandPreθ p) (sphereHeight p + 1 / 2) = (p : E3)
  obtain ⟨a0, a1, a2⟩ := bandVec_apply (bandPreθ p) (sphereHeight p + 1 / 2)
  have hzz : sphereHeight p + 1 / 2 - 1 / 2 = sphereHeight p := by ring
  rw [hzz] at a0 a1 a2
  apply ext_three
  · rw [a0]
    simp only [bandPreθ]
    simp
    field_simp
  · rw [a1]
    simp only [bandPreθ]
    simp
    field_simp
  · rw [a2]
    rfl

theorem range_bandParam : range bandParam = sphereBand := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change |sphereHeight (bandParam q)| ≤ 1 / 2
    rw [sphereHeight_bandParam]
    have := q.2.2.1
    have := q.2.2.2
    rw [abs_le]
    constructor <;> linarith
  · intro hp
    exact bandParam_surj p hp

theorem mem_cap_inter_band_iff {i : Fin 2} {p : SphereTwo} :
    p ∈ sphereCap i ∩ sphereBand ↔ sphereHeight p = capSign i / 2 := by
  constructor
  · rintro ⟨hc, hb⟩
    change 1 / 2 ≤ capSign i * sphereHeight p at hc
    change |sphereHeight p| ≤ 1 / 2 at hb
    have habs : |capSign i * sphereHeight p| = |sphereHeight p| := by
      rw [abs_mul, capSign_abs, one_mul]
    have hsz : capSign i * sphereHeight p = 1 / 2 :=
      le_antisymm ((le_abs_self _).trans (habs ▸ hb)) hc
    have := capSign_mul_self i
    calc sphereHeight p = capSign i * (capSign i * sphereHeight p) := by
          rw [← mul_assoc, this, one_mul]
      _ = capSign i / 2 := by rw [hsz]; ring
  · intro h
    refine ⟨?_, ?_⟩
    · change 1 / 2 ≤ capSign i * sphereHeight p
      rw [h, mul_div_assoc', capSign_mul_self]
    · change |sphereHeight p| ≤ 1 / 2
      rw [h, abs_div, capSign_abs]
      norm_num

def capEndT (i : Fin 2) : ℝ :=
  capSign i / 2 + 1 / 2

theorem cap_inter_band_eq (i : Fin 2) :
    sphereCap i ∩ sphereBand = bandParam '' {q | (q.2 : ℝ) = capEndT i} := by
  ext p
  rw [mem_cap_inter_band_iff]
  constructor
  · intro h
    have hb : |sphereHeight p| ≤ 1 / 2 := by
      rw [h, abs_div, capSign_abs]
      norm_num
    obtain ⟨q, hq⟩ := bandParam_surj p hb
    refine ⟨q, ?_, hq⟩
    have h2 := sphereHeight_bandParam q
    rw [hq, h] at h2
    change (q.2 : ℝ) = capSign i / 2 + 1 / 2
    linarith
  · rintro ⟨q, hq, rfl⟩
    rw [sphereHeight_bandParam]
    change (q.2 : ℝ) = capSign i / 2 + 1 / 2 at hq
    linarith

theorem capEndT_cases (i : Fin 2) : capEndT i = 0 ∨ capEndT i = 1 := by
  unfold capEndT capSign
  split_ifs
  · left
    norm_num
  · right
    norm_num

def equatorPoint : SphereTwo :=
  ⟨!₂[1, 0, 0], by rw [mem_sphere_three_iff]; simp⟩

def solidTorusSphereFace : EmbeddedFacePartition SphereTwo where
  diskCount := 2
  pieceCount := 1
  disk := sphereCap
  piece := fun _ => sphereBand
  side := fun _ => 0
  isClosed_disk := fun _ => isClosed_le continuous_const
    (continuous_const.mul continuous_sphereHeight)
  isClosed_piece := fun _ => isClosed_le (continuous_abs.comp continuous_sphereHeight)
    continuous_const
  piece_nonempty := fun _ => ⟨equatorPoint, by
    change |(!₂[(1 : ℝ), 0, 0] : E3) 2| ≤ 1 / 2
    simp⟩
  cover := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h1 : 1 / 2 ≤ sphereHeight p
    · refine Or.inl (mem_iUnion.mpr ⟨1, ?_⟩)
      change 1 / 2 ≤ capSign 1 * sphereHeight p
      simpa [capSign] using h1
    by_cases h0 : sphereHeight p ≤ -(1 / 2)
    · refine Or.inl (mem_iUnion.mpr ⟨0, ?_⟩)
      change 1 / 2 ≤ capSign 0 * sphereHeight p
      have hs : capSign 0 = -1 := by simp [capSign]
      rw [hs]
      linarith
    · refine Or.inr (mem_iUnion.mpr ⟨0, ?_⟩)
      change |sphereHeight p| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
  disk_disjoint := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hi hj
    change 1 / 2 ≤ capSign i * sphereHeight p at hi
    change 1 / 2 ≤ capSign j * sphereHeight p at hj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp [capSign] at hi hj
      linarith
    · simp [capSign] at hi hj
      linarith
    · exact hij rfl
  piece_disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  side_spec := fun _ _ _ => Subsingleton.elim _ _
  degree := fun j => Or.inr (by rw [show j = 0 from Subsingleton.elim _ _]; simp)
  disk_param := fun i => ⟨capParam i, continuous_capParam i, injective_capParam i,
    range_capParam i, capParam_diskSphere i⟩
  annulus_param := fun _ _ => ⟨bandParam, continuous_bandParam, injective_bandParam,
    range_bandParam, fun i _ => by
      rw [cap_inter_band_eq]
      rcases capEndT_cases i with h | h
      · left
        rw [h]
      · right
        rw [h]⟩
  circle_base := fun j h => absurd h (by rw [show j = 0 from Subsingleton.elim _ _]; simp)

theorem solidTorusSphereFace_diskCount : solidTorusSphereFace.diskCount = 2 :=
  solidTorusSphereFace.diskCount_eq_two_of_sphere (Homeomorph.refl _)

def solidTorusHandleEnd : Bool ≃ Fin solidTorusSphereFace.diskCount :=
  finTwoEquiv.symm

theorem solidTorusFaces :
    solidTorusSphereFace.diskCount = 2 ∧
      solidTorusSphereFace.side (solidTorusHandleEnd false) =
        solidTorusSphereFace.side (solidTorusHandleEnd true) ∧
      solidTorusSphereFace.pieceCount = 1 ∧
      torusFacePartition.diskCount = 0 ∧ ∃ j, torusFacePartition.piece j = univ :=
  ⟨solidTorusSphereFace_diskCount, rfl,
    solidTorusSphereFace.pieceCount_eq_one (Y := SphereTwo),
    torusFacePartition_diskCount,
    torusFacePartition.exists_piece_eq_univ_of_torus (Homeomorph.refl _)⟩

end DifferentialGeometry.Topology.Surface
