module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Geometry.Comparison.BairePairedComparisons
public import DifferentialGeometry.Geometry.Comparison.CommonTangentDimension
public import DifferentialGeometry.Geometry.Comparison.ConsistentEndpointDirections
public import DifferentialGeometry.Geometry.Comparison.DirectionAngleSum
public import DifferentialGeometry.Geometry.Comparison.EuclideanTangentDirections
public import DifferentialGeometry.Geometry.Comparison.IntrinsicEightHingeComparison
public import DifferentialGeometry.Geometry.Comparison.SimplexStrutShortening
public import DifferentialGeometry.Geometry.Comparison.StrutVertexStability
public import DifferentialGeometry.Geometry.Metric.CompactAngularFrame
public import DifferentialGeometry.Geometry.Comparison.TangentCone
import all DifferentialGeometry.Geometry.Comparison.IntrinsicEightHingeComparison

@[expose] public section

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_endpoint_representatives_of_intrinsic_eight_comparison
    {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + ε))
    (p : X) {R : ℝ} (hR : 0 < R) [LocallyCompactSpace (ball p (8 * R))]
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (R / 2)) [HasAnglesAt q]
    (a : ι → X) (ha : ∀ i, a i ∈ ball p R) (hne : ∀ i, q ≠ a i) :
    ∃ σ : ι → GeodesicRepresentative q,
      (∀ i, (σ i).length = dist q (a i) ∧ (σ i).path (dist q (a i)) = a i ∧
        ∀ t ∈ Icc (0 : ℝ) (dist q (a i)), (σ i).path t ∈ ball p (2 * R)) ∧
      ∀ i j, comparisonAngleNegCurvature 1 (dist q (a i)) (dist q (a j))
        (dist (a i) (a j)) ≤ dist (σ i).direction (σ j).direction := by
  have hqR : q ∈ ball p R := (ball_subset_ball (by linarith : R / 2 ≤ R)) hq
  let x : ball p R := ⟨q, hqR⟩
  let y : ι → ball p R := fun i => ⟨a i, ha i⟩
  obtain ⟨γ, hγ, hhinge⟩ := exists_consistent_geodesic_representatives_of_locally_compact_ball hcurves p hR
  let σ : ι → GeodesicRepresentative q := fun i => γ x (y i) (hne i)
  refine ⟨σ, fun i => hγ x (y i) (hne i), ?_⟩
  intro i j
  obtain ⟨H, hc, _, _, hang⟩ := hhinge x (y i) (y j) (hne i) (hne j) inferInstance
  have hcenter : H.center = q := hc
  have hbound := H.comparisonAngle_le_of_intrinsic_8_buffer hcurves p zero_lt_one hR hlocal
    (by simpa only [hcenter] using hq)
    (ball_subset_closedBall (ha i)) (ball_subset_closedBall (ha j))
    (by simpa only [hcenter] using dist_pos.mpr (hne i))
    (by simpa only [hcenter] using dist_pos.mpr (hne j))
  rw [hang 1 (by norm_num)] at hbound
  simpa only [hcenter, dist_comm] using hbound

theorem PairedAngleComparison.exists_directions_of_intrinsic_eight_comparison
    {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + ε))
    (p : X) {R : ℝ} (hR : 0 < R) [LocallyCompactSpace (ball p (8 * R))]
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (R / 2)) {a b : ι → X}
    (ha : ∀ i, a i ∈ ball p R) (hb : ∀ i, b i ∈ ball p R)
    {δ : ℝ} (hpacket : PairedAngleComparison δ {q} a b)
    (hδ : δ < Real.pi / 2) :
    letI : HasAnglesAt q := by
      apply hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
        (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
      change dist q p < 8 * R
      have hh : dist q p < R / 2 := hq
      linarith
    ∃ σ : (ι × Bool) → GeodesicRepresentative q,
      (∀ v, (σ v).length = dist q (if v.2 then a v.1 else b v.1) ∧
        (σ v).path (dist q (if v.2 then a v.1 else b v.1)) =
          (if v.2 then a v.1 else b v.1) ∧
        ∀ t ∈ Icc (0 : ℝ) (dist q (if v.2 then a v.1 else b v.1)),
          (σ v).path t ∈ ball p (2 * R)) ∧
      (∀ v w, comparisonAngleNegCurvature 1
        (dist q (if v.2 then a v.1 else b v.1))
        (dist q (if w.2 then a w.1 else b w.1))
        (dist (if v.2 then a v.1 else b v.1) (if w.2 then a w.1 else b w.1)) ≤
          dist (σ v).direction (σ w).direction) ∧
      (∀ j, Real.pi - δ < dist (σ (j, true)).direction (σ (j, false)).direction) ∧
      ∀ j l, j ≠ l → ∀ s t : Bool,
        Real.pi / 2 - δ < dist (σ (j, s)).direction (σ (l, t)).direction := by
  let : HasAnglesAt q := by
    apply hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
    change dist q p < 8 * R
    have hh : dist q p < R / 2 := hq
    linarith
  let c : (ι × Bool) → X := fun v => if v.2 then a v.1 else b v.1
  have hne : q ∉ range a ∪ range b := hpacket.not_mem_anchors (mem_singleton q) hδ
  have hc : ∀ v, q ≠ c v := by
    rintro ⟨j, s⟩ he
    cases s with
    | false => exact hne (Or.inr ⟨j, he.symm⟩)
    | true => exact hne (Or.inl ⟨j, he.symm⟩)
  have hcr : ∀ v, c v ∈ ball p R := by
    rintro ⟨i, s⟩
    cases s with
    | false => exact hb i
    | true => exact ha i
  obtain ⟨σ, hσ, hbound⟩ := exists_endpoint_representatives_of_intrinsic_eight_comparison
    hcurves p hR hlocal hq c hcr hc
  refine ⟨σ, hσ, hbound, ?_, ?_⟩
  · intro j
    exact (hpacket.opposite q (mem_singleton q) j).trans_le (hbound (j, true) (j, false))
  · intro j l hjl s t
    have hs : c (j, s) ∈ ({a j, b j} : Set X) := by cases s <;> simp [c]
    have ht : c (l, t) ∈ ({a l, b l} : Set X) := by cases t <;> simp [c]
    exact (hpacket.cross q (mem_singleton q) j l hjl _ hs _ ht).trans_le
      (hbound (j, s) (l, t))

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set Metric Real
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_local_rank_dense_paired_qualities_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      (∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m) ∧
      ∃ S : Set (ball p (R / 2)), IsGδ S ∧ Dense S ∧
        ∀ q ∈ S, ∀ ε : ℝ, 0 < ε →
          ∃ a b : Fin m → ball p (R / 2), PairedAngleComparison ε {q} a b := by
  classical
  obtain ⟨m, hmn, hclosed, hopen, htangent⟩ :=
    exists_common_tangent_dimH_of_intrinsic_eight_comparison_and_dimH hcurves p hR hdim hlocal
  refine ⟨m, hmn, hclosed, hopen, htangent, ?_⟩
  rcases subsingleton_or_nontrivial X with hsub | hnontrivial
  · have hz : dimH (closedBall p R) = 0 :=
      Set.Subsingleton.dimH_zero (fun _ _ _ _ => Subsingleton.elim _ _)
    have hmzero : m = 0 := by exact_mod_cast hclosed.symm.trans hz
    subst m
    refine ⟨univ, IsGδ.univ, dense_univ, ?_⟩
    intro q _ ε _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ⟨fun _ _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩⟩
  · let W : Set X := ball p (R / 2)
    have hW : IsOpen W := isOpen_ball
    let : BaireSpace W := hW.baireSpace
    apply exists_dense_isGδ_all_paired_qualities
    intro ε hε O hO hOne
    let O' : Set X := Subtype.val '' O
    have hO' : IsOpen O' := hW.isOpenMap_subtype_val O hO
    have hOW : O' ⊆ W := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    obtain ⟨x, hx⟩ := hOne
    have hx8 : x.val ∈ ball p (8 * R) := by
      change dist x.val p < 8 * R
      have hh : dist x.val p < R / 2 := x.property
      linarith
    obtain ⟨Ω₀, hΩ₀, hcomp₀, hxΩ₀⟩ :=
      (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
        (by positivity : 0 < 8 * R) ⟨x.val, hx8⟩).mp (hlocal ⟨x.val, hx8⟩)
    let Ω := Ω₀ ∩ W
    have hcomp : fourPointComparison 1 Ω := hcomp₀.mono inter_subset_left
    let V := Ω ∩ O'
    have hV : IsOpen V := (hΩ₀.inter hW).inter hO'
    have hxV : x.val ∈ V := ⟨⟨hxΩ₀, x.property⟩, x, hx, rfl⟩
    have hΩ8 : Ω ⊆ ball p (8 * R) := by
      intro y hy
      change dist y p < 8 * R
      have hh : dist y p < R / 2 := hy.2
      linarith
    have hdimΩ : dimH Ω ≤ (n + 1 : ℕ) :=
      ((dimH_mono hΩ8).trans hdim).trans (by exact_mod_cast Nat.le_succ n)
    let c : ℝ := min 1 ε
    have hc : 0 < c := lt_min zero_lt_one hε
    have hc1 : c ≤ 1 := min_le_left _ _
    obtain ⟨k, hk1, hkn, q, hq, a, b, hpacket, hab, r, hr, hBr, U, hU, e, he, hlo, hhi⟩ :=
      exists_distance_chart_of_scaled_quality_in_open_set hcurves hcomp inter_subset_left hV
        ⟨x.val, hxV⟩ (fun z _ => ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩)
        (by omega : 1 ≤ n + 1) hdimΩ hc hc1
    let F : ball q r → PiLp 2 (fun _ : Fin k => ℝ) := fun z => (e z).val
    let L : ℝ := ((c * pairedChartQuality (n + 1) (k + 1)) / (100 * Real.pi)) ^ 2
    have hL : 0 < L := by
      dsimp [L]
      exact sq_pos_of_pos (div_pos (mul_pos hc (pairedChartQuality_pos _ _)) (by positivity))
    let D : ℝ≥0 := ⟨L⁻¹, (inv_pos.mpr hL).le⟩
    have hLip : LipschitzWith (NNReal.sqrt k) F := by
      simpa only [F, Function.comp_def, one_mul] using isometry_subtype_coe.lipschitzWith.comp hhi
    have hAnti : AntilipschitzWith D F := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      change dist x y ≤ L⁻¹ * dist (e x) (e y)
      have hh := mul_le_mul_of_nonneg_left (hlo x y) (inv_pos.mpr hL).le
      simpa only [L, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] using hh
    have himage : F '' (univ : Set (ball q r)) = U := by
      rw [image_univ]
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro hz
        obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
        exact ⟨x, congrArg Subtype.val hx⟩
    have hsource : dimH (univ : Set (ball q r)) = dimH (ball q r) := by
      simpa only [image_univ, Subtype.range_coe] using
        (isometry_subtype_coe.dimH_image (univ : Set (ball q r))).symm
    have heq : dimH (ball q r) = dimH U := by
      apply le_antisymm
      · simpa only [himage, hsource] using hAnti.le_dimH_image (univ : Set (ball q r))
      · simpa only [himage, hsource] using hLip.dimH_image_le (univ : Set (ball q r))
    have hchart : dimH (ball q r) = k := by
      apply heq.trans
      have hdU := Real.dimH_of_mem_nhds (hU.mem_nhds (e ⟨q, mem_ball_self hr⟩).property)
      simpa using hdU
    have hkm : k = m := by
      exact_mod_cast hchart.symm.trans (hopen _ isOpen_ball ⟨q, mem_ball_self hr⟩ (hBr.trans (inter_subset_right.trans hOW)))
    subst k
    have hquality : pairedChartQuality (n + 1) m ≤ 1 := by
      have hh := pairedChartQuality_le (n + 1) (show m ≤ (n + 1) + 1 by omega)
      apply hh.trans
      apply (div_le_one (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hsmall : c * pairedChartQuality (n + 1) m ≤ ε :=
      (mul_le_of_le_one_right hc.le hquality).trans (min_le_right 1 ε)
    have hqW : q ∈ W := hq.1.2
    let a' : Fin m → W := fun i => ⟨a i, (hab (Or.inl ⟨i, rfl⟩)).2⟩
    let b' : Fin m → W := fun i => ⟨b i, (hab (Or.inr ⟨i, rfl⟩)).2⟩
    have hqO : (⟨q, hqW⟩ : W) ∈ O := by
      obtain ⟨z, hz, heq⟩ := hq.2
      have heq' : z = ⟨q, hqW⟩ := Subtype.ext heq
      exact heq' ▸ hz
    refine ⟨⟨q, hqW⟩, hqO, a', b', ?_⟩
    have hp := hpacket.weaken hsmall
    constructor
    · intro z hz i
      obtain rfl := mem_singleton_iff.mp hz
      exact hp.opposite q (mem_singleton q) i
    · intro z hz i j hij u hu v hv
      obtain rfl := mem_singleton_iff.mp hz
      have hu' : u.val ∈ ({a i, b i} : Set X) := by
        rcases hu with hu | hu
        · exact Or.inl (congrArg Subtype.val hu)
        · exact Or.inr (congrArg Subtype.val hu)
      have hv' : v.val ∈ ({a j, b j} : Set X) := by
        rcases hv with hv | hv
        · exact Or.inl (congrArg Subtype.val hv)
        · exact Or.inr (congrArg Subtype.val hv)
      exact hp.cross q (mem_singleton q) i j hij u.val hu' v.val hv'

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

set_option autoImplicit false

open Set Metric Real
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_euclidean_tangents_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      (∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m) ∧
      ∃ S : Set (ball p (R / 2)), IsGδ S ∧ Dense S ∧
        ∀ q ∈ S,
          letI : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
            (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
            (by change dist q.val p < 8 * R; have hh : dist q.val p < R / 2 := q.property; linarith)
          ∃ e : TangentCone q.val ≃ᵢ EuclideanSpace ℝ (Fin m),
            e EuclideanCone.tip = 0 := by
  classical
  obtain ⟨m, hmn, hclosed, hopen, htangent, S, hGS, hDS, hpackets⟩ :=
    exists_local_rank_dense_paired_qualities_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR hdim hlocal
  refine ⟨m, hmn, hclosed, hopen, htangent, S, hGS, hDS, ?_⟩
  intro q hqS
  have hq8 : q.val ∈ ball p (8 * R) := by
    change dist q.val p < 8 * R
    have hh : dist q.val p < R / 2 := q.property
    linarith
  let : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq8
  let : LocallyCompactSpace (ball p (8 * R)) :=
    locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
      (by positivity : 0 < 8 * R) hdim hlocal
  have hdim' : dimH (ball p (8 * R)) ≤ (n + 1 : ℕ) :=
    hdim.trans (by exact_mod_cast Nat.le_succ n)
  obtain ⟨hcpt, hproper, hcompT, hsegments, _⟩ :=
    tangent_geometry_and_blowup_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR (by omega : 1 ≤ n + 1) hdim' hlocal hq8
  let : CompactSpace (SpaceOfDirections q.val) := hcpt
  let : ProperSpace (TangentCone q.val) := hproper
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεsmall (k : ℕ) : ε k < Real.pi / 2 := by
    have hle : ε k ≤ 1 := by
      dsimp [ε]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpi : 1 < Real.pi / 2 := by
      simpa only [Real.sin_pi_div_two] using Real.sin_lt Real.pi_div_two_pos
    exact hle.trans_lt hpi
  have harrays (k : ℕ) : ∃ A : (Fin m × Bool) → SpaceOfDirections q.val,
      (∀ i, Real.pi - ε k < dist (A (i, true)) (A (i, false))) ∧
      ∀ i j, i ≠ j → ∀ s t : Bool,
        Real.pi / 2 - ε k < dist (A (i, s)) (A (j, t)) := by
    obtain ⟨a, b, hab⟩ := hpackets q hqS (ε k) (hεpos k)
    have habX : PairedAngleComparison (ε k) {q.val}
        (fun i => (a i).val) (fun i => (b i).val) := by
      constructor
      · intro z hz i
        obtain rfl := mem_singleton_iff.mp hz
        exact hab.opposite q (mem_singleton q) i
      · intro z hz i j hij u hu v hv
        obtain rfl := mem_singleton_iff.mp hz
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hab.cross q (mem_singleton q) i j hij (a i) (by simp) (a j) (by simp)
        · exact hab.cross q (mem_singleton q) i j hij (a i) (by simp) (b j) (by simp)
        · exact hab.cross q (mem_singleton q) i j hij (b i) (by simp) (a j) (by simp)
        · exact hab.cross q (mem_singleton q) i j hij (b i) (by simp) (b j) (by simp)
    have haR (i : Fin m) : (a i).val ∈ ball p R :=
      (ball_subset_ball (by linarith : R / 2 ≤ R)) (a i).property
    have hbR (i : Fin m) : (b i).val ∈ ball p R :=
      (ball_subset_ball (by linarith : R / 2 ≤ R)) (b i).property
    obtain ⟨σ, _, _, hopp, hcross⟩ :=
      habX.exists_directions_of_intrinsic_eight_comparison hcurves p hR hlocal
        q.property haR hbR (hεsmall k)
    exact ⟨fun v => (σ v).direction, hopp, hcross⟩
  choose A hopp hcross using harrays
  obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ :=
    (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
      (by positivity : 0 < 8 * R) ⟨q.val, hq8⟩).mp (hlocal ⟨q.val, hq8⟩)
  have hthree := SpaceOfDirections.dist_add_dist_add_dist_le_two_pi_of_local_fourPointComparison
    (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  obtain ⟨φ, _, v, _, hvopp, hvcross⟩ := exists_subsequence_antipodal_orthogonal_frame
    SpaceOfDirections.dist_le_pi hthree A tendsto_one_div_add_atTop_nhds_zero_nat
    (Filter.Eventually.of_forall (fun k i => (hopp k i).le))
    (Filter.Eventually.of_forall (fun k i j hij s t => (hcross k i j hij s t).le))
  exact isometryEquiv_euclideanSpace_of_orthogonal_frame
    (Y := SpaceOfDirections q.val) inferInstance hcompT hsegments
    (htangent q.val q.property).le v hvopp
    (fun i j hij => hvcross i j hij true true)

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set _root_.Metric Filter
open scoped _root_.Topology

theorem exists_common_shortening_strut_neighborhood
    {X : Type*} {D : Type*} [MetricSpace X] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (q : X) (ξ : D → {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1})
    (γ : D → ℝ → X) (r : D → ℝ)
    (hr : ∀ d, 0 < r d)
    (hradial : ∀ d, ∀ s ∈ Ioc (0 : ℝ) (r d), dist q (γ d s) = s)
    (hdense : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ d, InnerProductGeometry.angle v (ξ d).val < ε)
    (hangle : ∀ d e, Tendsto
      (fun s : ℝ => comparisonAngleNegCurvature 1 s s (dist (γ d s) (γ e s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (InnerProductGeometry.angle (ξ d).val (ξ e).val)))
    {S : ℝ} (hS : 0 < S) :
    ∃ (d : Fin (m + 1) → D) (s : ℝ), 0 < s ∧ s < S ∧
      (∀ i, s ≤ r (d i)) ∧ (∀ i, dist q (γ (d i) s) = s) ∧
      (∀ i j, i ≠ j → Real.pi / 2 + 5 * (8 * (n : ℝ))⁻¹ <
        comparisonAngleNegCurvature 1 (dist q (γ (d i) s)) (dist q (γ (d j) s))
          (dist (γ (d i) s) (γ (d j) s))) ∧
      ∀ cap : ℝ, 0 < cap → ∃ ρ : ℝ, 0 < ρ ∧ ρ < s / 8 ∧ ρ < cap ∧
        (∀ x ∈ ball q ρ, ∀ i, s / 2 < dist x (γ (d i) s)) ∧
        ∀ x ∈ ball q ρ, ∀ i j, i ≠ j → Real.pi / 2 + 4 * (8 * (n : ℝ))⁻¹ <
          comparisonAngleNegCurvature 1 (dist x (γ (d i) s)) (dist x (γ (d j) s))
            (dist (γ (d i) s) (γ (d j) s)) := by
  obtain ⟨d, s, hs, hsS, hsr, hrad, _hdir, hcomp⟩ :=
    exists_common_shortening_strut_of_dense_directions hm hmn q ξ γ r hr hradial hdense hangle hS
  refine ⟨d, s, hs, hsS, hsr, hrad, hcomp, fun cap hcap => ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hm hmn
  exact exists_ball_strut_margin hs (by positivity) hcap (fun i => γ (d i) s) hrad hcomp

theorem exists_common_shortening_strut_neighborhood_of_euclidean_tangent
    {X : Type*} [MetricSpace X] {q : X} [HasAnglesAt q]
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m)) (he : e EuclideanCone.tip = 0)
    {S : ℝ} (hS : 0 < S) :
    ∃ (σ : Fin (m + 1) → GeodesicRepresentative q) (s : ℝ), 0 < s ∧ s < S ∧
      (∀ i, s ≤ (σ i).length) ∧ (∀ i, dist q ((σ i).path s) = s) ∧
      (∀ i j, i ≠ j → Real.pi / 2 + 5 * (8 * (n : ℝ))⁻¹ <
        comparisonAngleNegCurvature 1 (dist q ((σ i).path s)) (dist q ((σ j).path s))
          (dist ((σ i).path s) ((σ j).path s))) ∧
      ∀ cap : ℝ, 0 < cap → ∃ ρ : ℝ, 0 < ρ ∧ ρ < s / 8 ∧ ρ < cap ∧
        (∀ x ∈ ball q ρ, ∀ i, s / 2 < dist x ((σ i).path s)) ∧
        ∀ x ∈ ball q ρ, ∀ i j, i ≠ j → Real.pi / 2 + 4 * (8 * (n : ℝ))⁻¹ <
          comparisonAngleNegCurvature 1 (dist x ((σ i).path s)) (dist x ((σ j).path s))
            (dist ((σ i).path s) ((σ j).path s)) := by
  have hangle (σ τ : GeodesicRepresentative q) :
      Tendsto (fun s : ℝ => comparisonAngleNegCurvature 1 s s
        (dist (σ.path s) (τ.path s))) (𝓝[>] (0 : ℝ))
        (𝓝 (InnerProductGeometry.angle (TangentCone.unitVector e he σ.direction).val
          (TangentCone.unitVector e he τ.direction).val)) := by
    have hdiff := tendsto_comparisonAngleNegCurvature_sub_curvature_zero_of_radial
      (κ := 1) (by norm_num) σ.length_pos τ.length_pos q σ.path τ.path
      (fun _ ht => σ.dist_base_path ⟨ht.1.le, ht.2⟩)
      (fun _ ht => τ.dist_base_path ⟨ht.1.le, ht.2⟩)
    have hcurv : Tendsto (fun z : ℝ × ℝ => comparisonAngleNegCurvature 1 z.1 z.2
        (dist (σ.path z.1) (τ.path z.2)))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (σ.angle τ)) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add (HasAnglesAt.tendsto_angle σ τ)
    have heq := (TangentCone.angle_unitVector e he σ.direction τ.direction).trans
      (σ.dist_direction τ)
    rw [heq]
    have hdiag : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] (0 : ℝ))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_id.prodMk tendsto_id
    simpa only [Function.comp_def] using hcurv.comp hdiag
  exact exists_common_shortening_strut_neighborhood (D := GeodesicRepresentative q) hm hmn q
    (fun σ => TangentCone.unitVector e he σ.direction)
    (fun σ => σ.path) (fun σ => σ.length) (fun σ => σ.length_pos)
    (fun σ _ ht => σ.dist_base_path ⟨ht.1.le, ht.2⟩)
    (fun v hv ε hε => TangentCone.exists_representative_angle_lt e he v hv hε) hangle hS
end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set Metric Real
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_common_shortening_struts_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      (∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m) ∧
      ∃ S : Set (ball p (R / 2)), IsGδ S ∧ Dense S ∧
        ∀ q ∈ S,
          letI : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
            (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
            (by change dist q.val p < 8 * R; have hh : dist q.val p < R / 2 := q.property; linarith)
          ∃ e : TangentCone q.val ≃ᵢ EuclideanSpace ℝ (Fin m),
            e EuclideanCone.tip = 0 ∧ ∀ S : ℝ, 0 < S →
              ∃ (σ : Fin (m + 1) → GeodesicRepresentative q.val) (s : ℝ),
                0 < s ∧ s < S ∧ (∀ i, s ≤ (σ i).length) ∧
                (∀ i, dist q.val ((σ i).path s) = s) ∧
                (∀ i j, i ≠ j → Real.pi / 2 + 5 * (8 * (n : ℝ))⁻¹ <
                  comparisonAngleNegCurvature 1 (dist q.val ((σ i).path s))
                    (dist q.val ((σ j).path s)) (dist ((σ i).path s) ((σ j).path s))) ∧
                ∀ cap : ℝ, 0 < cap → ∃ ρ : ℝ, 0 < ρ ∧ ρ < s / 8 ∧ ρ < cap ∧
                  (∀ x ∈ ball q.val ρ, ∀ i, s / 2 < dist x ((σ i).path s)) ∧
                  ∀ x ∈ ball q.val ρ, ∀ i j, i ≠ j →
                    Real.pi / 2 + 4 * (8 * (n : ℝ))⁻¹ <
                      comparisonAngleNegCurvature 1 (dist x ((σ i).path s))
                        (dist x ((σ j).path s)) (dist ((σ i).path s) ((σ j).path s)) := by
  obtain ⟨m, hmn, hclosed, hopen, htangent, S, hGS, hDS, hregular⟩ :=
    exists_dense_euclidean_tangents_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR hdim hlocal
  have hm : 0 < m := by
    obtain ⟨x, hx⟩ := exists_ne p
    obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves p x 1 zero_lt_one
    have hlow := one_le_dimH_ball_of_continuous_curve (half_pos hR)
      c hc hc0 (by simpa only [hc1] using hx)
    have hhalf := hopen (ball p (R / 2)) isOpen_ball
      ⟨p, mem_ball_self (half_pos hR)⟩ Subset.rfl
    rw [hhalf] at hlow
    have hmone : 1 ≤ m := by exact_mod_cast hlow
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hmone
  refine ⟨m, hm, hmn, hclosed, hopen, htangent, S, hGS, hDS, ?_⟩
  intro q hq
  let : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (zero_le_one : (0 : ℝ) ≤ 1) hlocal
    (by change dist q.val p < 8 * R; have hh : dist q.val p < R / 2 := q.property; linarith)
  obtain ⟨e, he⟩ := hregular q hq
  refine ⟨e, he, ?_⟩
  intro cap hcap
  exact exists_common_shortening_strut_neighborhood_of_euclidean_tangent hm hmn e he hcap

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
