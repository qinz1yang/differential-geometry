module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.CosineInverseEstimate
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.ModelAngleFiniteDifference
public import DifferentialGeometry.Geometry.Comparison.BalancedMidpoint
public import DifferentialGeometry.Geometry.Comparison.PairedAngleExtension
public import DifferentialGeometry.Geometry.Comparison.PairedDistanceOpenness
public import DifferentialGeometry.Topology.MetricSpace.DistanceCoordinates
public import DifferentialGeometry.Topology.MetricSpace.LipschitzHomeomorph
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

section

open Real

theorem four_cross_angles_near_pi_div_two {α α' γ γ' δ τ ω σ : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hω : 0 ≤ ω)
    (hdiff : |α - α'| ≤ σ) (hasum : α + α' ≤ Real.pi + τ)
    (hgsum : γ + γ' ≤ Real.pi + τ)
    (hp : Real.pi - δ - 2 * ω ≤ α + γ)
    (hp' : Real.pi - δ - 2 * ω ≤ α' + γ') :
    let E := 2 * δ + 3 * τ / 2 + 4 * ω + σ / 2
    |α - Real.pi / 2| ≤ E ∧ |α' - Real.pi / 2| ≤ E ∧
      |γ - Real.pi / 2| ≤ E ∧ |γ' - Real.pi / 2| ≤ E := by
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

theorem rank_increase_angle_error_lt {β δ K s : ℝ}
    (hβ : 0 < β) (hδ : δ ≤ β / 100)
    (hKs : K * s ≤ (β / (100 * Real.pi)) ^ 2) :
    2 * δ + 3 * (β / 100) / 2 + 4 * (Real.pi * sqrt (K * s)) +
      (Real.pi * sqrt ((β / (100 * Real.pi)) ^ 2 + K * s)) / 2 < β / 10 := by
  have hq : 0 ≤ β / (100 * Real.pi) := by positivity
  have hw : Real.pi * sqrt (K * s) ≤ β / 100 := by
    have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hKs) pi_pos.le
    rw [sqrt_sq hq] at h
    convert h using 1; field_simp
  have hs : Real.pi * sqrt ((β / (100 * Real.pi)) ^ 2 + K * s) ≤ β / 50 := by
    have hb : sqrt ((β / (100 * Real.pi)) ^ 2 + K * s) ≤ 2 * (β / (100 * Real.pi)) := by
      apply (sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (β / (100 * Real.pi))]
    have h := mul_le_mul_of_nonneg_left hb pi_pos.le
    convert h using 1; field_simp; ring
  linarith

end

section

open Real Set

variable {X : Type*} [MetricSpace X]

theorem balanced_cross_angles_near_pi_div_two
    {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {x y z u v : X} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hu : u ∈ Ω) (hv : v ∈ Ω) {a A ε δ τ : ℝ} (ha : 0 < a)
    (hxu : dist x u ∈ Icc a A) (hyu : dist y u ∈ Icc a A) (hzu : dist z u ∈ Icc a A)
    (hxv : dist x v ∈ Icc a A) (hyv : dist y v ∈ Icc a A) (hzv : dist z v ∈ Icc a A)
    (hs : 0 < dist z x) (hs1 : dist z x ≤ 1) (hsa : dist z x ≤ a / 2)
    (hbalance : dist z x = dist z y) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hcoord : |dist x u - dist y u| ≤ ε * dist x y)
    (hpairx : Real.pi - δ < comparisonAngleNegCurvature 1 (dist x u) (dist x v) (dist u v))
    (hpairy : Real.pi - δ < comparisonAngleNegCurvature 1 (dist y u) (dist y v) (dist u v))
    (hpairz : Real.pi - δ < comparisonAngleNegCurvature 1 (dist z u) (dist z v) (dist u v))
    (hnew : Real.pi - τ < comparisonAngleNegCurvature 1 (dist z x) (dist z y) (dist x y)) :
    let K := 4 * cosh (A + 1) / sinh a
    let E := 2 * δ + 3 * τ / 2 + 4 * (Real.pi * sqrt (K * dist z x)) +
      (Real.pi * sqrt (ε + K * dist z x)) / 2
    ∀ c ∈ ({u, v} : Set X), ∀ d ∈ ({x, y} : Set X),
      |comparisonAngleNegCurvature 1 (dist z c) (dist z d) (dist c d) - Real.pi / 2| ≤ E := by
  let θ (p b c : X) := comparisonAngleNegCurvature 1 (dist p b) (dist p c) (dist b c)
  have hsym (p b c : X) : θ p b c = θ p c b := by
    dsimp [θ]
    rw [comparisonAngleNegCurvature_comm, dist_comm b c]
  have hne {p b : X} (h : dist p b ∈ Icc a A) : b ≠ p := (dist_pos.mp (ha.trans_le h.1)).symm
  have hnx : x ≠ z := (dist_pos.mp hs).symm
  have hny : y ≠ z := (dist_pos.mp (hbalance ▸ hs)).symm
  have hfouru : θ z u x + θ z x y + θ z y u ≤ 2 * Real.pi :=
    hcomp z hz u hu x hx y hy (hne hzu) hnx hny
  have hfourv : θ z v x + θ z x y + θ z y v ≤ 2 * Real.pi :=
    hcomp z hz v hv x hx y hy (hne hzv) hnx hny
  rw [hsym z y u] at hfouru
  rw [hsym z y v] at hfourv
  change Real.pi - τ < θ z x y at hnew
  have hasum : θ z u x + θ z u y ≤ Real.pi + τ := by linarith
  have hgsum : θ z v x + θ z v y ≤ Real.pi + τ := by linarith
  have hd := abs_comparisonAngleNegCurvature_sub_le_of_balanced_coordinates
    ha hzu hs hs1 hsa hbalance hε hcoord
  have hpx := (comparisonAngleNegCurvature_complement_bounds hcomp hx hz hu hv ha
    hxu hzu hxv hzv (by rwa [dist_comm x z]) (by rwa [dist_comm x z])
    (by rwa [dist_comm x z]) hpairx hpairz).1
  have hpy := (comparisonAngleNegCurvature_complement_bounds hcomp hy hz hu hv ha
    hyu hzu hyv hzv (by rwa [dist_comm y z, ← hbalance])
    (by rwa [dist_comm y z, ← hbalance]) (by rwa [dist_comm y z, ← hbalance]) hpairy hpairz).1
  rw [dist_comm x z] at hpx
  have hdistyz : dist y z = dist z x := by rw [dist_comm]; exact hbalance.symm
  rw [hdistyz] at hpy
  obtain ⟨h1, h2, h3, h4⟩ := four_cross_angles_near_pi_div_two hδ hτ
    (show 0 ≤ Real.pi * sqrt ((4 * cosh (A + 1) / sinh a) * dist z x) by positivity)
    hd hasum hgsum hpx hpy
  intro K E c hc d hdmem
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hc : c = u ∨ c = v) with rfl | rfl <;>
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hdmem : d = x ∨ d = y) with rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end

section

open Set Real Metric

variable {X ι : Type*} [MetricSpace X]

theorem PairedAngleComparison.exists_extension_of_near_coordinates
    {δ β : ℝ} {V Ω : Set X} {a b : ι → X}
    (hpacket : PairedAngleComparison δ V a b)
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω) {a₀ A : ℝ} (ha₀ : 0 < a₀)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 ≤ δ) (hδβ : δ ≤ β / 100)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    {x y : X} (hL : 0 < dist x y) (hL1 : dist x y ≤ 1) (hLa : dist x y ≤ a₀ / 2)
    (hLK : dist x y ≤ (β / (100 * Real.pi)) ^ 2 / (4 * cosh (A + 1) / sinh a₀))
    (hball : closedBall x (dist x y) ⊆ V)
    (hcoord : ∀ i, |dist x (a i) - dist y (a i)| ≤ (β / (100 * Real.pi)) ^ 2 * dist x y) :
    ∃ z ∈ V, dist x z = dist y z ∧ dist x y / 2 ≤ dist x z ∧
      dist x z < 3 * dist x y / 4 ∧
      PairedAngleComparison β {z} (fun i : Option ι => i.elim x a) (fun i : Option ι => i.elim y b) ∧
      range (fun i : Option ι => i.elim x a) ∪ range (fun i : Option ι => i.elim y b) ⊆ Ω := by
  have hx : x ∈ V := hball (mem_closedBall_self hL.le)
  have hy : y ∈ V := hball (by rw [mem_closedBall, dist_comm y x])
  obtain ⟨_, z, hbal, hslo, hsup, hsup', hang⟩ :=
    exists_balanced_midpoint_with_comparison_angle hcurves x y hL hL1
      (show 0 < β / 100 by positivity) (show β / 100 ≤ 1 by linarith)
  have hsupper : dist x z < 3 * dist x y / 4 := hsup.trans_le hsup'
  have hsL : dist z x ≤ dist x y := by rw [dist_comm]; linarith
  have hz : z ∈ V := hball (by rw [mem_closedBall]; exact hsL)
  have hs : 0 < dist z x := by rw [dist_comm]; linarith
  have hbalance : dist z x = dist z y := by simpa only [dist_comm z x, dist_comm z y] using hbal
  let K := 4 * cosh (A + 1) / sinh a₀
  have hK : 0 < K := div_pos (by positivity) (sinh_pos_iff.mpr ha₀)
  have hKs : K * dist z x ≤ (β / (100 * Real.pi)) ^ 2 := by
    have h := (le_div_iff₀ hK).mp hLK
    have h' := mul_le_mul_of_nonneg_left hsL hK.le
    nlinarith
  have herr := rank_increase_angle_error_lt hβ hδβ hKs
  have hcross : ∀ i, ∀ u ∈ ({a i, b i} : Set X), ∀ v ∈ ({x, y} : Set X),
      Real.pi / 2 - β < comparisonAngleNegCurvature 1 (dist z u) (dist z v) (dist u v) := by
    intro i u hu v hv
    have ha : a i ∈ range a ∪ range b := Or.inl ⟨i, rfl⟩
    have hb : b i ∈ range a ∪ range b := Or.inr ⟨i, rfl⟩
    have h := balanced_cross_angles_near_pi_div_two hcomp (hV hx) (hV hy) (hV hz)
      (hanchors ha) (hanchors hb) ha₀
      (hbounds x hx _ ha) (hbounds y hy _ ha) (hbounds z hz _ ha)
      (hbounds x hx _ hb) (hbounds y hy _ hb) (hbounds z hz _ hb)
      hs (hsL.trans hL1) (hsL.trans hLa) hbalance (sq_nonneg _) hδ
      (show 0 ≤ β / 100 by positivity) (hcoord i)
      (hpacket.opposite x hx i) (hpacket.opposite y hy i) (hpacket.opposite z hz i) hang u hu v hv
    have hlo := (abs_le.mp h).1
    change 2 * δ + 3 * (β / 100) / 2 + 4 * (Real.pi * sqrt ((4 * cosh (A + 1) / sinh a₀) * dist z x)) +
      (Real.pi * sqrt ((β / (100 * Real.pi)) ^ 2 + (4 * cosh (A + 1) / sinh a₀) * dist z x)) / 2 < β / 10 at herr
    linarith
  have hβpacket := (hpacket.weaken (show δ ≤ β by linarith)).mono
    (show {z} ⊆ V from singleton_subset_iff.mpr hz)
  refine ⟨z, hz, hbal, hslo, hsupper, hβpacket.extend (by linarith) hcross, ?_⟩
  rintro c (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · cases i with
    | none => exact hV hx
    | some i => exact hanchors (Or.inl ⟨i, rfl⟩)
  · cases i with
    | none => exact hV hy
    | some i => exact hanchors (Or.inr ⟨i, rfl⟩)

end

section

open Set Real Metric

variable {X ι : Type*} [MetricSpace X] [Fintype ι]

theorem PairedAngleComparison.distanceCoordinates_lower_of_rank_exclusion
    {δ β : ℝ} {V Ω : Set X} {a b : ι → X}
    (hpacket : PairedAngleComparison δ V a b)
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω) {a₀ A : ℝ} (ha₀ : 0 < a₀)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 ≤ δ) (hδβ : δ ≤ β / 100)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    (hno : ∀ z ∈ V, ∀ c d : Option ι → X, range c ∪ range d ⊆ Ω →
      ¬ PairedAngleComparison β {z} c d)
    {q : X} {r : ℝ} (hbuf : ball q (3 * r) ⊆ V)
    (hr1 : 2 * r ≤ 1) (hra : 2 * r ≤ a₀ / 2)
    (hrK : 2 * r ≤ (β / (100 * Real.pi)) ^ 2 / (4 * cosh (A + 1) / sinh a₀))
    {x y : X} (hx : x ∈ ball q r) (hy : y ∈ ball q r) :
    (β / (100 * Real.pi)) ^ 2 * dist x y ≤ dist (distanceCoordinates 2 a x) (distanceCoordinates 2 a y) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hL : 0 < dist x y := dist_pos.mpr hxy
  have hxd : dist x q < r := hx
  have hyd : dist y q < r := hy
  have hLr : dist x y < 2 * r := by
    have h := dist_triangle x q y
    rw [dist_comm q y] at h
    exact lt_of_le_of_lt h (by linarith)
  have hball : closedBall x (dist x y) ⊆ V := by
    intro z hz
    apply hbuf
    change dist z q < 3 * r
    have hh := dist_triangle z x q
    have hz' : dist z x ≤ dist x y := hz
    linarith
  have hex : ∃ i, (β / (100 * Real.pi)) ^ 2 * dist x y < |dist x (a i) - dist y (a i)| := by
    by_contra h
    have hcoords : ∀ i, |dist x (a i) - dist y (a i)| ≤ (β / (100 * Real.pi)) ^ 2 * dist x y := by
      intro i
      exact le_of_not_gt (fun hi => h ⟨i, hi⟩)
    obtain ⟨z, hz, _, _, _, hp, hanchors'⟩ := hpacket.exists_extension_of_near_coordinates
      hcurves hcomp hV hanchors ha₀ hβ hβ1 hδ hδβ hbounds
      hL (hLr.le.trans hr1) (hLr.le.trans hra) (hLr.le.trans hrK) hball hcoords
    exact hno z hz _ _ hanchors' hp
  obtain ⟨i, hi⟩ := hex
  have h := PiLp.dist_apply_le (distanceCoordinates 2 a x) (distanceCoordinates 2 a y) i
  rw [distanceCoordinates_apply, distanceCoordinates_apply, Real.dist_eq] at h
  exact hi.le.trans h

end

section

open Set Real Metric
open scoped NNReal

variable {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]

theorem PairedAngleComparison.exists_chart_of_rank_exclusion
    {δ β : ℝ} {V Ω : Set X} {a b : ι → X}
    (hpacket : PairedAngleComparison δ V a b)
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω) {a₀ A : ℝ} (ha₀ : 0 < a₀)
    (hβ : 0 < β) (hβm : β ≤ 1 / (200 * ((Fintype.card ι : ℝ) + 1)))
    (hδ : 0 < δ) (hδβ : δ ≤ β / 100)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    (hcomplete : ∀ z ∈ V, ∃ R : ℝ, 0 < R ∧ IsComplete (closedBall z R))
    (hno : ∀ z ∈ V, ∀ c d : Option ι → X, range c ∪ range d ⊆ Ω →
      ¬ PairedAngleComparison β {z} c d)
    {q : X} {r : ℝ} (hr : 0 < r) (hbuf : ball q (3 * r) ⊆ V)
    (hr1 : 2 * r ≤ 1) (hra : 2 * r ≤ a₀ / 2)
    (hrK : 2 * r ≤ (β / (100 * Real.pi)) ^ 2 / (4 * cosh (A + 1) / sinh a₀)) :
    ∃ U : Set (PiLp 2 (fun _ : ι => ℝ)), IsOpen U ∧
      ∃ e : ball q r ≃ₜ U, (∀ z, (e z : PiLp 2 (fun _ : ι => ℝ)) = distanceCoordinates 2 a (z : X)) ∧
        (∀ x y, (β / (100 * Real.pi)) ^ 2 * dist x y ≤ dist (e x) (e y)) ∧
        LipschitzWith (NNReal.sqrt (Fintype.card ι)) e ∧
        LipschitzWith (⟨(β / (100 * Real.pi)) ^ 2, sq_nonneg _⟩ : ℝ≥0)⁻¹ e.symm := by
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hden : 0 < 200 * ((Fintype.card ι : ℝ) + 1) := by positivity
  have hβ1 : β ≤ 1 := hβm.trans ((div_le_one hden).mpr (by nlinarith))
  have hδm : δ ≤ 1 / (100 * Fintype.card ι) :=
    (show δ ≤ β by linarith).trans (hβm.trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
  have hB : ball q r ⊆ V := (ball_subset_ball (show r ≤ 3 * r by linarith)).trans hbuf
  let F := fun z : ball q r => distanceCoordinates 2 a (z : X)
  have hopen : IsOpenMap F := (hpacket.mono hB).isOpenMap_distanceCoordinates
    hcurves hcomp (hB.trans hV) isOpen_ball hanchors ha₀ hδ hδm
    (fun z hz => hcomplete z (hB hz)) (fun z hz c hc => hbounds z (hB hz) c hc) 2
  have hLip : LipschitzWith (NNReal.sqrt (Fintype.card ι)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (lipschitzWith_distanceCoordinates_two a).dist_le_mul x y
  let ε : ℝ≥0 := ⟨(β / (100 * Real.pi)) ^ 2, sq_nonneg _⟩
  have hε : 0 < ε := by change 0 < (β / (100 * Real.pi)) ^ 2; positivity
  have hlower (x y : ball q r) : (ε : ℝ) * dist x y ≤ dist (F x) (F y) :=
    hpacket.distanceCoordinates_lower_of_rank_exclusion hcurves hcomp hV hanchors
      ha₀ hβ hβ1 hδ.le hδβ hbounds hno hbuf hr1 hra hrK x.property y.property
  obtain ⟨e, he, heLip, heInv⟩ := exists_homeomorph_range_of_lipschitz_lower_bound hLip hε hlower
  refine ⟨range F, hopen.isOpen_range, e, he, ?_, heLip, heInv⟩
  intro x y
  change (ε : ℝ) * dist x y ≤ dist (e x : PiLp 2 (fun _ : ι => ℝ)) (e y : PiLp 2 (fun _ : ι => ℝ))
  rw [he, he]
  exact hlower x y

end

end DifferentialGeometry.Geometry.Comparison.Toponogov
