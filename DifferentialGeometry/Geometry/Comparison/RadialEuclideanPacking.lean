module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.RadialModel
public import DifferentialGeometry.Geometry.Comparison.HyperbolicSideComparison
public import DifferentialGeometry.Geometry.Comparison.ModelAngleContinuity
public import DifferentialGeometry.Topology.MetricSpace.DistanceMatrixLimit
public import DifferentialGeometry.Topology.MetricSpace.AlmostRadialPoint
public import DifferentialGeometry.Topology.MetricSpace.CompactPackingTransport
public import DifferentialGeometry.Topology.MetricSpace.EuclideanPacking

@[expose] public section

section UniformRadialDefect

set_option autoImplicit false

universe u

open Set Filter Real Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem fourPoint_distance_matrix_limit {I ι : Type*} {l : Filter I} [l.NeBot]
    {d : I → ι → ι → ℝ} {d₀ : ι → ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ i j, Tendsto (fun n => d n i j) l (𝓝 (d₀ i j)))
    (hcomp : ∀ n q x y z, 0 < d n q x → 0 < d n q y → 0 < d n q z →
      comparisonAngleNegCurvature κ (d n q x) (d n q y) (d n x y) +
        comparisonAngleNegCurvature κ (d n q y) (d n q z) (d n y z) +
        comparisonAngleNegCurvature κ (d n q z) (d n q x) (d n z x) ≤ 2 * Real.pi) :
    ∀ q x y z, 0 < d₀ q x → 0 < d₀ q y → 0 < d₀ q z →
      comparisonAngleNegCurvature κ (d₀ q x) (d₀ q y) (d₀ x y) +
        comparisonAngleNegCurvature κ (d₀ q y) (d₀ q z) (d₀ y z) +
        comparisonAngleNegCurvature κ (d₀ q z) (d₀ q x) (d₀ z x) ≤ 2 * Real.pi := by
  intro q x y z hx hy hz
  have hx' := (tendsto_order.mp (hd q x)).1 0 hx
  have hy' := (tendsto_order.mp (hd q y)).1 0 hy
  have hz' := (tendsto_order.mp (hd q z)).1 0 hz
  have hxy := tendsto_comparisonAngleNegCurvature_of_pos hκ (hd q x) (hd q y) (hd x y) hx hy
  have hyz := tendsto_comparisonAngleNegCurvature_of_pos hκ (hd q y) (hd q z) (hd y z) hy hz
  have hzx := tendsto_comparisonAngleNegCurvature_of_pos hκ (hd q z) (hd q x) (hd z x) hz hx
  apply le_of_tendsto ((hxy.add hyz).add hzx)
  filter_upwards [hx', hy', hz'] with n hnx hny hnz
  exact hcomp n q x y z hnx hny hnz

theorem radial_lower_of_distance_matrix {ι : Type*} (d : ι → ι → ℝ)
    (hself : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i)
    (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (hcomp : ∀ q x y z, 0 < d q x → 0 < d q y → 0 < d q z →
      comparisonAngleNegCurvature 1 (d q x) (d q y) (d x y) +
        comparisonAngleNegCurvature 1 (d q y) (d q z) (d y z) +
        comparisonAngleNegCurvature 1 (d q z) (d q x) (d z x) ≤ 2 * Real.pi)
    {q x y u v : ι} {D t : ℝ} (hr : 0 < d q x) (hs : 0 < d q y)
    (hrD : d q x ≤ D) (hsD : d q y ≤ D) (ht : t ∈ Ioo 0 1)
    (hqu : d q u = t * d q x) (hux : d u x = (1 - t) * d q x)
    (hqv : d q v = t * d q y) (hvy : d v y = (1 - t) * d q y) :
    (t * D / sinh D) * d x y ≤ d u v := by
  let : PseudoMetricSpace (ι) := {
    dist := d
    dist_self := hself
    dist_comm := hsymm
    dist_triangle := htri }
  let p : ι → SeparationQuotient (ι) := SeparationQuotient.mk
  have hcomparison : fourPointComparison 1 (univ : Set (SeparationQuotient (ι))) := by
    intro q _ x _ y _ z _ hx hy hz
    obtain ⟨i, rfl⟩ := SeparationQuotient.surjective_mk q
    obtain ⟨j, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨k, rfl⟩ := SeparationQuotient.surjective_mk y
    obtain ⟨l, rfl⟩ := SeparationQuotient.surjective_mk z
    exact hcomp i j k l (dist_pos.mpr hx.symm) (dist_pos.mpr hy.symm) (dist_pos.mpr hz.symm)
  exact dist_radial_points_lower_of_fourPointComparison hcomparison
    (q := p q) (x := p x) (y := p y) (u := p u) (v := p v)
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
    hr hs hrD hsD ht hqu hux hqv hvy

theorem exists_uniform_radial_defect_distance_matrix {a D t ε : ℝ}
    (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : Fin 5 → Fin 5 → ℝ,
      (∀ i, d i i = 0) → (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      (∀ q x y z, 0 < d q x → 0 < d q y → 0 < d q z →
        comparisonAngleNegCurvature 1 (d q x) (d q y) (d x y) +
          comparisonAngleNegCurvature 1 (d q y) (d q z) (d y z) +
          comparisonAngleNegCurvature 1 (d q z) (d q x) (d z x) ≤ 2 * Real.pi) →
      d 0 1 ∈ Icc a D → d 0 2 ∈ Icc a D → ε ≤ d 1 2 →
      d 0 3 = t * d 0 1 → (1 - t) * d 0 1 ≤ d 3 1 → d 3 1 ≤ (1 - t) * d 0 1 + η →
      d 0 4 = t * d 0 2 → (1 - t) * d 0 2 ≤ d 4 2 → d 4 2 ≤ (1 - t) * d 0 2 + η →
      ((t * D / sinh D) / 2) * d 1 2 ≤ d 3 4 := by
  classical
  by_contra hnone
  push Not at hnone
  have hη (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose d hself hsymm htri hcomp hr hs hsep hqu huxlo huxhi hqv hvylo hvyhi hbad using
    fun (n : ℕ) => hnone (1 / ((n : ℝ) + 1)) (hη n)
  have hD : 0 < D := ha.trans_le haD
  have hnonneg (n : ℕ) (i j : Fin 5) : 0 ≤ d n i j := by
    have hh := htri n i j i
    rw [hself n i, hsymm n j i] at hh
    linarith
  have hrad (n : ℕ) (i : Fin 5) : d n 0 i ≤ D := by
    fin_cases i
    · change d n 0 0 ≤ D
      rw [hself]
      exact hD.le
    · exact (hr n).2
    · exact (hs n).2
    · change d n 0 3 ≤ D
      rw [hqu]
      exact (mul_le_of_le_one_left (hnonneg n 0 1) ht.2.le).trans (hr n).2
    · change d n 0 4 ≤ D
      rw [hqv]
      exact (mul_le_of_le_one_left (hnonneg n 0 2) ht.2.le).trans (hs n).2
  have hbounded (n : ℕ) (i j : Fin 5) : d n i j ∈ Icc 0 (2 * D) := by
    refine ⟨hnonneg n i j, ?_⟩
    have hh := htri n i 0 j
    rw [hsymm n i 0] at hh
    linarith [hrad n i, hrad n j]
  let P (n : ℕ) : PseudoMetricSpace (Fin 5) := {
    dist := d n
    dist_self := hself n
    dist_comm := hsymm n
    dist_triangle := htri n }
  obtain ⟨φ, hφ, dlim, hlim⟩ := @exists_pseudometric_subseq_tendsto_dist (Fin 5) inferInstance
    (fun _ : ℕ => Fin 5) P (fun _ i => i) (fun _ _ => 2 * D) (fun n i j => (hbounded n i j).2)
  let d₀ := dlim.dist
  have hd (i j : Fin 5) : Tendsto (fun n => d (φ n) i j) atTop (𝓝 (d₀ i j)) := hlim i j
  have hself₀ := dlim.dist_self
  have hsymm₀ := dlim.dist_comm
  have htri₀ := dlim.dist_triangle
  have hcomp₀ := fourPoint_distance_matrix_limit (by norm_num : (0 : ℝ) < 1) hd
    (fun n => hcomp (φ n))
  have hrlo : a ≤ d₀ 0 1 := le_of_tendsto_of_tendsto tendsto_const_nhds (hd 0 1)
    (Eventually.of_forall (fun n => (hr (φ n)).1))
  have hrhi : d₀ 0 1 ≤ D := le_of_tendsto (hd 0 1)
    (Eventually.of_forall (fun n => (hr (φ n)).2))
  have hslo : a ≤ d₀ 0 2 := le_of_tendsto_of_tendsto tendsto_const_nhds (hd 0 2)
    (Eventually.of_forall (fun n => (hs (φ n)).1))
  have hshi : d₀ 0 2 ≤ D := le_of_tendsto (hd 0 2)
    (Eventually.of_forall (fun n => (hs (φ n)).2))
  have hsep₀ : ε ≤ d₀ 1 2 := le_of_tendsto_of_tendsto tendsto_const_nhds (hd 1 2)
    (Eventually.of_forall (fun n => hsep (φ n)))
  have hqu₀ : d₀ 0 3 = t * d₀ 0 1 := by
    apply tendsto_nhds_unique (hd 0 3)
    convert (hd 0 1).const_mul t using 1
    funext n
    exact hqu (φ n)
  have hqv₀ : d₀ 0 4 = t * d₀ 0 2 := by
    apply tendsto_nhds_unique (hd 0 4)
    convert (hd 0 2).const_mul t using 1
    funext n
    exact hqv (φ n)
  have hηlim : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hux₀ : d₀ 3 1 = (1 - t) * d₀ 0 1 := by
    apply le_antisymm
    · have hh := le_of_tendsto_of_tendsto (hd 3 1) (((hd 0 1).const_mul (1 - t)).add hηlim)
        (Eventually.of_forall (fun n => huxhi (φ n)))
      simpa only [add_zero] using hh
    · exact le_of_tendsto_of_tendsto ((hd 0 1).const_mul (1 - t)) (hd 3 1)
        (Eventually.of_forall (fun n => huxlo (φ n)))
  have hvy₀ : d₀ 4 2 = (1 - t) * d₀ 0 2 := by
    apply le_antisymm
    · have hh := le_of_tendsto_of_tendsto (hd 4 2) (((hd 0 2).const_mul (1 - t)).add hηlim)
        (Eventually.of_forall (fun n => hvyhi (φ n)))
      simpa only [add_zero] using hh
    · exact le_of_tendsto_of_tendsto ((hd 0 2).const_mul (1 - t)) (hd 4 2)
        (Eventually.of_forall (fun n => hvylo (φ n)))
  have hbad₀ := le_of_tendsto_of_tendsto (hd 3 4) ((hd 1 2).const_mul ((t * D / sinh D) / 2))
    (Eventually.of_forall (fun n => (hbad (φ n)).le))
  have hlower := radial_lower_of_distance_matrix d₀ hself₀ hsymm₀ htri₀ hcomp₀
    (ha.trans_le hrlo) (ha.trans_le hslo) hrhi hshi ht hqu₀ hux₀ hqv₀ hvy₀
  have hpositive : 0 < (t * D / sinh D) * d₀ 1 2 :=
    mul_pos (div_pos (mul_pos ht.1 hD) (sinh_pos_iff.mpr hD)) (hε.trans_le hsep₀)
  nlinarith

theorem exists_uniform_radial_defect {a D t ε : ℝ}
    (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {X : Type u} [MetricSpace X] {Ω : Set X},
      fourPointComparison 1 Ω → ∀ {q x y u v : X},
      q ∈ Ω → x ∈ Ω → y ∈ Ω → u ∈ Ω → v ∈ Ω →
      dist q x ∈ Icc a D → dist q y ∈ Icc a D → ε ≤ dist x y →
      dist q u = t * dist q x →
      (1 - t) * dist q x ≤ dist u x → dist u x ≤ (1 - t) * dist q x + η →
      dist q v = t * dist q y →
      (1 - t) * dist q y ≤ dist v y → dist v y ≤ (1 - t) * dist q y + η →
      ((t * D / sinh D) / 2) * dist x y ≤ dist u v := by
  obtain ⟨η, hη, hmatrix⟩ := exists_uniform_radial_defect_distance_matrix ha haD ht hε
  refine ⟨η, hη, ?_⟩
  intro X inst Ω hcomp q x y u v hq hx hy hu hv hr hs hsep hqu huxlo huxhi hqv hvylo hvyhi
  let p : Fin 5 → X := ![q, x, y, u, v]
  have hp (i : Fin 5) : p i ∈ Ω := by
    fin_cases i <;> simp [p, hq, hx, hy, hu, hv]
  have hmatrixComp : ∀ i j k l : Fin 5, 0 < dist (p i) (p j) →
      0 < dist (p i) (p k) → 0 < dist (p i) (p l) →
      comparisonAngleNegCurvature 1 (dist (p i) (p j)) (dist (p i) (p k)) (dist (p j) (p k)) +
        comparisonAngleNegCurvature 1 (dist (p i) (p k)) (dist (p i) (p l)) (dist (p k) (p l)) +
        comparisonAngleNegCurvature 1 (dist (p i) (p l)) (dist (p i) (p j)) (dist (p l) (p j)) ≤ 2 * Real.pi := by
    intro i j k l hij hik hil
    exact hcomp (p i) (hp i) (p j) (hp j) (p k) (hp k) (p l) (hp l)
      (dist_pos.mp hij).symm (dist_pos.mp hik).symm (dist_pos.mp hil).symm
  exact hmatrix (fun i j => dist (p i) (p j)) (fun i => dist_self (p i))
    (fun i j => dist_comm (p i) (p j)) (fun i j k => dist_triangle (p i) (p j) (p k))
    hmatrixComp hr hs hsep hqu huxlo huxhi hqv hvylo hvyhi

end DifferentialGeometry.Geometry.Comparison.Toponogov

end UniformRadialDefect

section RadialTransport

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem exists_radial_map_of_arbitrarily_short_curves
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ ε : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hε : 0 < ε) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D) :
    ∃ f : W → ball q ρ,
      (∀ x, dist q (f x : X) = t * dist q (x : X)) ∧
      ∀ x y, ε ≤ dist x y → ((t * D / sinh D) / 2) * dist x y ≤ dist (f x) (f y) := by
  classical
  obtain ⟨η, hη, hstab⟩ := exists_uniform_radial_defect ha haD ht hε
  have hpoint (x : W) : ∃ u : X, u ∈ ball q ρ ∧ dist q u = t * dist q (x : X) ∧
      (1 - t) * dist q (x : X) ≤ dist u (x : X) ∧
      dist u (x : X) ≤ (1 - t) * dist q (x : X) + η := by
    obtain ⟨c, _, _, _, _, s, hs, hlo, hhi, _⟩ :=
      exists_almost_radial_point_of_arbitrarily_short_curves hcurves q (x : X)
        (mul_nonneg ht.1.le dist_nonneg) (mul_le_of_le_one_left dist_nonneg ht.2.le) hη
    refine ⟨c s, ?_, hs, ?_, ?_⟩
    · rw [mem_ball, dist_comm, hs]
      exact (mul_le_mul_of_nonneg_left (hrad x x.property).2 ht.1.le).trans_lt htD
    · nlinarith
    · nlinarith
  choose u hu hqu hlo hhi using hpoint
  let f : W → ball q ρ := fun x => ⟨u x, hu x⟩
  refine ⟨f, hqu, ?_⟩
  intro x y hxy
  exact hstab hcomp hq (hW x.property) (hW y.property) (hB (hu x)) (hB (hu y))
    (hrad x x.property) (hrad y y.property) hxy (hqu x) (hlo x) (hhi x)
    (hqu y) (hlo y) (hhi y)

theorem exists_radial_finset_image
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ ε : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hε : 0 < ε) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D)
    (A : Finset X) (hA : (A : Set X) ⊆ W)
    (hsep : (A : Set X).Pairwise (fun x y => ε ≤ dist x y)) :
    ∃ B : Finset X, (B : Set X) ⊆ ball q ρ ∧ B.card = A.card ∧
      (B : Set X).Pairwise (fun x y => ((t * D / sinh D) / 2) * ε ≤ dist x y) := by
  obtain ⟨f, _, hlower⟩ := exists_radial_map_of_arbitrarily_short_curves hcurves hcomp hq
    ha haD ht htD hε hB hW hrad
  have hK : 0 < (t * D / sinh D) / 2 :=
    div_pos (div_pos (mul_pos ht.1 (ha.trans_le haD)) (sinh_pos_iff.mpr (ha.trans_le haD)))
      (by norm_num)
  exact exists_finset_image_of_lower_dist hε hK hlower A hA hsep

theorem finitePackingNumber_le_radial_ball
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ ε : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hε : 0 < ε) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D) :
    finitePackingNumber ε W ≤
      finitePackingNumber (((t * D / sinh D) / 2) * ε) (ball q ρ) := by
  apply finitePackingNumber_le_of_finite_images
  intro A hA hsep
  obtain ⟨B, hB', hcard, hsepB⟩ := exists_radial_finset_image hcurves hcomp hq
    ha haD ht htD hε hB hW hrad A hA hsep
  exact ⟨B, hB', hcard.ge, hsepB⟩

theorem totallyBounded_annulus_of_compact_radial_target
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D)
    (hcompact : IsCompact (closedBall q ρ)) : TotallyBounded W := by
  have hK : 0 < (t * D / sinh D) / 2 :=
    div_pos (div_pos (mul_pos ht.1 (ha.trans_le haD)) (sinh_pos_iff.mpr (ha.trans_le haD)))
      (by norm_num)
  apply totallyBounded_of_finite_transport_to_compact hcompact hK
  intro ε hε A hA hsep
  obtain ⟨B, hB', hcard, hsepB⟩ := exists_radial_finset_image hcurves hcomp hq
    ha haD ht htD hε hB hW hrad A hA hsep
  exact ⟨B, hB'.trans ball_subset_closedBall, hcard.ge, hsepB⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov

end RadialTransport

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem finitePackingNumber_le_of_radial_bounded_map
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ ε : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hε : 0 < ε) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D)
    {m : ℕ} (hm : 0 < m) {f : ball q ρ → PiLp 2 (fun _ : Fin m => ℝ)}
    {B K : ℝ} (hBn : 0 ≤ B) (hK : 0 < K) (hnorm : ∀ x, ‖f x‖ ≤ B)
    (hlower : ∀ x y, K * dist x y ≤ dist (f x) (f y)) :
    finitePackingNumber ε W ≤
      (⌊(1 + 8 * B * sqrt m / (K * (t * D / sinh D) * ε)) ^ m⌋₊ : ℕ∞) := by
  have hLambda : 0 < t * D / sinh D :=
    div_pos (mul_pos ht.1 (ha.trans_le haD)) (sinh_pos_iff.mpr (ha.trans_le haD))
  have he : K * ((t * D / sinh D) / 2 * ε) = (K * (t * D / sinh D) * ε) / 2 := by ring
  have he' : 4 * B * sqrt m / (K * ((t * D / sinh D) / 2 * ε)) =
      8 * B * sqrt m / (K * (t * D / sinh D) * ε) := by
    rw [he, div_div_eq_mul_div]
    ring
  have h := finitePackingNumber_le_floor_of_bounded_lower_dist_map hm hBn hK
    (mul_pos (half_pos hLambda) hε) hnorm hlower
  rw [he'] at h
  exact (finitePackingNumber_le_radial_ball hcurves hcomp hq ha haD ht htD hε hB hW hrad).trans h

theorem finitePackingNumber_le_of_radial_centered_dist_bounds
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω W : Set X} (hcomp : fourPointComparison 1 Ω) {q : X} (hq : q ∈ Ω)
    {a D t ρ ε : ℝ} (ha : 0 < a) (haD : a ≤ D) (ht : t ∈ Ioo 0 1)
    (htD : t * D < ρ) (hε : 0 < ε) (hB : ball q ρ ⊆ Ω) (hW : W ⊆ Ω)
    (hrad : ∀ x ∈ W, dist q x ∈ Icc a D)
    {m : ℕ} (hm : 0 < m) {f : ball q ρ → PiLp 2 (fun _ : Fin m => ℝ)}
    (hρ : 0 < ρ) {L : ℝ} (hL : 0 < L)
    (hzero : f ⟨q, mem_ball_self hρ⟩ = 0)
    (hlower : ∀ x y, L⁻¹ * dist x y ≤ dist (f x) (f y))
    (hupper : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    finitePackingNumber ε W ≤
      (⌊(1 + 8 * L ^ 2 * ρ * sqrt m / ((t * D / sinh D) * ε)) ^ m⌋₊ : ℕ∞) := by
  have hnorm (x : ball q ρ) : ‖f x‖ ≤ L * ρ := by
    calc
      ‖f x‖ = dist (f x) (f ⟨q, mem_ball_self hρ⟩) := by rw [hzero, dist_zero_right]
      _ ≤ L * dist (x : X) q := hupper x ⟨q, mem_ball_self hρ⟩
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left (mem_ball.mp x.property).le hL.le
  have h := finitePackingNumber_le_of_radial_bounded_map hcurves hcomp hq ha haD ht htD
    hε hB hW hrad hm (mul_pos hL hρ).le (inv_pos.mpr hL) hnorm hlower
  have he : 8 * (L * ρ) * sqrt m / (L⁻¹ * (t * D / sinh D) * ε) =
      8 * L ^ 2 * ρ * sqrt m / ((t * D / sinh D) * ε) := by
    field_simp
  simpa only [he] using h

end DifferentialGeometry.Geometry.Comparison.Toponogov
