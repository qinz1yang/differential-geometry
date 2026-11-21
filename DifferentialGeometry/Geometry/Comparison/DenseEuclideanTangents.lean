module

public import DifferentialGeometry.Geometry.Comparison.ArbitraryQualityPairedAngles
public import DifferentialGeometry.Geometry.Comparison.BairePairedComparisons
public import DifferentialGeometry.Geometry.Comparison.CompleteHingeComparison
public import DifferentialGeometry.Geometry.Comparison.DirectionAngleSum
public import DifferentialGeometry.Geometry.Comparison.ExactDirectionDimension
public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalProperness
public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalTangentGeometry
public import DifferentialGeometry.Geometry.Comparison.HingeDirections
public import DifferentialGeometry.Geometry.Comparison.LocalGeodesicDirections
public import DifferentialGeometry.Geometry.Comparison.PairedAngleLocalization
public import DifferentialGeometry.Geometry.Comparison.TangentCone
public import DifferentialGeometry.Geometry.Metric.CompactAngularFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option autoImplicit false

open Set Metric

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_endpoint_representatives_of_complete_local_comparison
    {X ι : Type*} [MetricSpace X] [CompleteSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hsegments : ∀ x y : X, ∃ σ : Icc (0 : ℝ) (dist x y) → X,
      Isometry σ ∧ σ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x ∧
        σ ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩ = y)
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    (q : X) [HasAnglesAt q] (a : ι → X) (ha : ∀ i, q ≠ a i) :
    ∃ σ : ι → GeodesicRepresentative q,
      (∀ i, (σ i).length = dist q (a i) ∧ (σ i).path (dist q (a i)) = a i) ∧
      ∀ i j, comparisonAngleNegCurvature κ (dist q (a i)) (dist q (a j))
        (dist (a i) (a j)) ≤ dist (σ i).direction (σ j).direction := by
  classical
  choose γ hγ hγ0 hγend using fun i => hsegments q (a i)
  let σ : ι → GeodesicRepresentative q := fun i =>
    ⟨dist q (a i), dist_pos.mpr (ha i), γ i, hγ i, hγ0 i⟩
  refine ⟨σ, ?_, ?_⟩
  · intro i
    refine ⟨rfl, ?_⟩
    change IccExtend _ (γ i) (dist q (a i)) = a i
    rw [IccExtend_right, hγend]
  · intro i j
    let H : MinimizingHinge (a i) (a j) :=
      ⟨q, γ i, γ j, hγ i, hγ j, hγ0 i, hγ0 j, hγend i, hγend j⟩
    have h := H.comparisonAngle_le_of_complete_local_comparison hκ hsegments hlocal
      (dist_pos.mpr (ha i)) (dist_pos.mpr (ha j))
    rw [H.germAngle_eq_dist_directions hκ (dist_pos.mpr (ha i))
      (dist_pos.mpr (ha j))] at h
    exact h

theorem PairedAngleComparison.exists_directions_of_complete_local_comparison
    {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    (hsegments : ∀ x y : X, ∃ σ : Icc (0 : ℝ) (dist x y) → X,
      Isometry σ ∧ σ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x ∧
        σ ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩ = y)
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω)
    {q : X} {a b : ι → X} {δ : ℝ} (hpacket : PairedAngleComparison δ {q} a b)
    (hδ : δ < Real.pi / 2) :
    letI : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
      exact hasAnglesAt_of_local_fourPointComparison
        (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    ∃ σ : (ι × Bool) → GeodesicRepresentative q,
      (∀ v, (σ v).length = dist q (if v.2 then a v.1 else b v.1) ∧
        (σ v).path (dist q (if v.2 then a v.1 else b v.1)) =
          (if v.2 then a v.1 else b v.1)) ∧
      (∀ v w, comparisonAngleNegCurvature 1
        (dist q (if v.2 then a v.1 else b v.1))
        (dist q (if w.2 then a w.1 else b w.1))
        (dist (if v.2 then a v.1 else b v.1) (if w.2 then a w.1 else b w.1)) ≤
          dist (σ v).direction (σ w).direction) ∧
      (∀ j, Real.pi - δ < dist (σ (j, true)).direction (σ (j, false)).direction) ∧
      ∀ j l, j ≠ l → ∀ s t : Bool,
        Real.pi / 2 - δ < dist (σ (j, s)).direction (σ (l, t)).direction := by
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
    exact hasAnglesAt_of_local_fourPointComparison
      (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  let c : (ι × Bool) → X := fun v => if v.2 then a v.1 else b v.1
  have hne : q ∉ range a ∪ range b := hpacket.not_mem_anchors (mem_singleton q) hδ
  have hc : ∀ v, q ≠ c v := by
    rintro ⟨j, s⟩ he
    cases s with
    | false => exact hne (Or.inr ⟨j, he.symm⟩)
    | true => exact hne (Or.inl ⟨j, he.symm⟩)
  obtain ⟨σ, hσ, hbound⟩ := exists_endpoint_representatives_of_complete_local_comparison
    (by norm_num : (0 : ℝ) ≤ 1) hsegments hlocal q c hc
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

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_isGδ_orthogonal_direction_frames_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∃ S : Set X, IsGδ S ∧ Dense S ∧ ∀ q ∈ S,
        letI : HasAnglesAt q := by
          obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
          exact hasAnglesAt_of_local_fourPointComparison
            (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
        ∃ v : (Fin m × Bool) → SpaceOfDirections q,
          (∀ i, dist (v (i, true)) (v (i, false)) = Real.pi) ∧
          ∀ i j, i ≠ j → ∀ s t : Bool,
            dist (v (i, s)) (v (j, t)) = Real.pi / 2 := by
  classical
  obtain ⟨m, hmn, hglobal, hopen, hpackets⟩ :=
    exists_global_rank_paired_angle_comparison_of_local_comparison_and_dimH hcurves hdim hlocal
  obtain ⟨S, hS, hSdense, hSframes⟩ := exists_dense_isGδ_all_paired_qualities
    (m := m) (by
      intro ε hε O hO hOne
      obtain ⟨q, hq, Ω, _, _, _, a, b, _, hab⟩ := hpackets ε hε O hO hOne
      exact ⟨q, hq, a, b, hab⟩)
  let : ProperSpace X := properSpace_of_local_comparison_and_dimH hcurves
    (by norm_num : (0 : ℝ) ≤ 1) hdim hlocal
  have hsegments : ∀ x y : X, ∃ σ : Icc (0 : ℝ) (dist x y) → X,
      Isometry σ ∧ σ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = x ∧
        σ ⟨dist x y, ⟨dist_nonneg, le_rfl⟩⟩ = y := by
    intro x y
    obtain ⟨f, _, hf0, hf1, hfd⟩ :=
      exists_metric_segment_of_locallyCompact_of_arbitrarily_short_curves hcurves x y
    exact exists_isometric_segment_of_dist_eq_mul hf0 hf1 hfd
  refine ⟨m, hmn, hglobal, hopen, S, hS, hSdense, ?_⟩
  intro q hq
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
    exact hasAnglesAt_of_local_fourPointComparison
      (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  have hdim' : dimH (univ : Set X) ≤ (n + 1 : ℕ) :=
    hdim.trans (by exact_mod_cast Nat.le_succ n)
  have hgeometry := tangent_geometry_and_blowup_of_local_comparison_and_dimH
    hcurves isOpen_univ (by omega : 1 ≤ n + 1) hdim'
    (fun z _ => hlocal z) (mem_univ q)
  let : CompactSpace (SpaceOfDirections q) := hgeometry.1
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεsmall (k : ℕ) : ε k < Real.pi / 2 := by
    have hle : ε k ≤ 1 := by
      dsimp [ε]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpi : 1 < Real.pi / 2 := by
      simpa only [Real.sin_pi_div_two] using Real.sin_lt Real.pi_div_two_pos
    exact hle.trans_lt hpi
  have harrays (k : ℕ) : ∃ A : (Fin m × Bool) → SpaceOfDirections q,
      (∀ i, Real.pi - ε k < dist (A (i, true)) (A (i, false))) ∧
      ∀ i j, i ≠ j → ∀ s t : Bool,
        Real.pi / 2 - ε k < dist (A (i, s)) (A (j, t)) := by
    obtain ⟨a, b, hab⟩ := hSframes q hq (ε k) (hεpos k)
    obtain ⟨σ, _, _, hopp, hcross⟩ :=
      hab.exists_directions_of_complete_local_comparison hsegments hlocal (hεsmall k)
    exact ⟨fun v => (σ v).direction, hopp, hcross⟩
  choose A hopp hcross using harrays
  obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
  have hthree := SpaceOfDirections.dist_add_dist_add_dist_le_two_pi_of_local_fourPointComparison
    (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  obtain ⟨φ, _, v, _, hvopp, hvcross⟩ := exists_subsequence_antipodal_orthogonal_frame
    SpaceOfDirections.dist_le_pi hthree A tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall (fun k i => (hopp k i).le))
    (Eventually.of_forall (fun k i j hij s t => (hcross k i j hij s t).le))
  exact ⟨v, hvopp, hvcross⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_global_tangent_dimH_and_directions_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∀ q : X,
        letI : HasAnglesAt q := by
          obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
          exact hasAnglesAt_of_local_fourPointComparison
            (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
        dimH (univ : Set (TangentCone q)) = m ∧
          dimH (univ : Set (SpaceOfDirections q)) ≤ (m - 1 : ℕ) ∧
          (1 < m → ∀ a b : SpaceOfDirections q,
            ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
              Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) := by
  obtain ⟨m, hmn, hglobal, hopen, hpoint⟩ :=
    exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH hcurves hdim hlocal
  refine ⟨m, hmn, hglobal, hopen, ?_⟩
  intro q
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
    exact hasAnglesAt_of_local_fourPointComparison
      (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  obtain ⟨hT, hdir, hgeo⟩ := hpoint q
  exact ⟨hT, hdir.le, hgeo⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end


namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_euclidean_tangents_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∃ S : Set X, IsGδ S ∧ Dense S ∧ ∀ q ∈ S,
        letI : HasAnglesAt q := by
          obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
          exact hasAnglesAt_of_local_fourPointComparison
            (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
        ∃ e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m), e EuclideanCone.tip = 0 := by
  obtain ⟨m, hmn, hglobal, hopen, hpoints⟩ :=
    exists_global_tangent_dimH_and_directions_of_local_comparison_and_dimH hcurves hdim hlocal
  have hdimlarger : dimH (univ : Set X) ≤ (n + 1 : ℕ) :=
    hdim.trans (by exact_mod_cast Nat.le_succ n)
  have hpointwise (q : X) :
      letI : HasAnglesAt q := by
        obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
        exact hasAnglesAt_of_local_fourPointComparison
          (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
      ∀ v : (Fin m × Bool) → SpaceOfDirections q,
        (∀ i, dist (v (i, true)) (v (i, false)) = Real.pi) →
        (∀ i j, i ≠ j → dist (v (i, true)) (v (j, true)) = Real.pi / 2) →
        ∃ e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m), e EuclideanCone.tip = 0 := by
    let : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
      exact hasAnglesAt_of_local_fourPointComparison
        (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    obtain ⟨_, hproper, hcomp, hsegments, _⟩ :=
      tangent_geometry_and_blowup_of_local_comparison_and_dimH hcurves isOpen_univ
        (by omega : 1 ≤ n + 1) hdimlarger (fun z _ => hlocal z) (mem_univ q)
    let : ProperSpace (TangentCone q) := hproper
    intro v hopposite horthogonal
    exact isometryEquiv_euclideanSpace_of_orthogonal_frame
      (Y := SpaceOfDirections q) inferInstance hcomp hsegments
      (hpoints q).1.le v hopposite horthogonal
  rcases subsingleton_or_nontrivial X with hsub | hnontrivial
  · have hz : dimH (univ : Set X) = 0 :=
      (show (univ : Set X).Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _).dimH_zero
    have hmzero : m = 0 := by exact_mod_cast hglobal.symm.trans hz
    subst m
    refine ⟨0, hmn, hglobal, hopen, univ, IsGδ.univ, dense_univ, ?_⟩
    intro q _
    exact hpointwise q (fun v => Fin.elim0 v.1)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  · obtain ⟨k, _, hglobalK, _, S, hGS, hDS, hframe⟩ :=
      exists_dense_isGδ_orthogonal_direction_frames_of_local_comparison_and_dimH hcurves hdim hlocal
    have hkm : k = m := by exact_mod_cast hglobalK.symm.trans hglobal
    subst k
    refine ⟨m, hmn, hglobal, hopen, S, hGS, hDS, ?_⟩
    intro q hq
    obtain ⟨v, hopposite, hcross⟩ := hframe q hq
    exact hpointwise q v hopposite (fun i j hij => hcross i j hij true true)

end DifferentialGeometry.Geometry.Comparison.Toponogov
