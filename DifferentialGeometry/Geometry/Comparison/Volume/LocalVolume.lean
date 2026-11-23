module

public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianCubeVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Comparison.RadialEuclideanPacking
public import DifferentialGeometry.Topology.MetricSpace.CeilCoveringBound
public import DifferentialGeometry.Topology.MetricSpace.FiniteNets
public import DifferentialGeometry.Topology.MetricSpace.PolynomialCovering
public import DifferentialGeometry.Geometry.Comparison.RankThreeComparison
public import DifferentialGeometry.Geometry.Comparison.UniformLocalVolumeCubes
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianSequenceVolume

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Metric Real
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

private theorem annulus_dimH_le_of_chart
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 1 (univ : Set X))
    {q : X} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m)
    (f : ball q ρ → EuclideanSpace ℝ (Fin m))
    (hlower : ∀ x y, L⁻¹ * dist x y ≤ dist (f x) (f y))
    (hupper : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
    {a D : ℝ} (ha : 0 < a) (haD : a ≤ D) :
    dimH {x : X | dist q x ∈ Icc a D} ≤ m := by
  let t := min (1 / 2) (ρ / (2 * D))
  have hD : 0 < D := ha.trans_le haD
  have ht : t ∈ Ioo 0 1 :=
    ⟨lt_min (half_pos one_pos) (div_pos hρ (mul_pos two_pos hD)),
      (min_le_left _ _).trans_lt (half_lt_self one_pos)⟩
  have htD : t * D < ρ := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ρ / (2 * D))) hD.le
    have he : ρ / (2 * D) * D = ρ / 2 := by
      rw [div_mul_eq_mul_div]
      exact mul_div_mul_right ρ 2 hD.ne'
    rw [he] at h
    exact h.trans_lt (half_lt_self hρ)
  let g : ball q ρ → EuclideanSpace ℝ (Fin m) :=
    fun x => f x - f ⟨q, mem_ball_self hρ⟩
  have hg0 : g ⟨q, mem_ball_self hρ⟩ = 0 := sub_self _
  have hgl : ∀ x y, L⁻¹ * dist x y ≤ dist (g x) (g y) := by
    intro x y
    simpa only [g, dist_sub_right] using hlower x y
  have hgu : ∀ x y, dist (g x) (g y) ≤ L * dist x y := by
    intro x y
    simpa only [g, dist_sub_right] using hupper x y
  let B := 8 * L ^ 2 * ρ * sqrt m / (t * D / sinh D)
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB : 0 < B := by
    have hs : 0 < sqrt (m : ℝ) := sqrt_pos.mpr (by exact_mod_cast hm)
    have hh : 0 < sinh D := sinh_pos_iff.mpr hD
    dsimp [B]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (pow_pos hLp 2)) hρ) hs)
      (div_pos (mul_pos ht.1 hD) hh)
  have hd : dimH {x : X | dist q x ∈ Icc a D} ≤ ENNReal.ofReal (m : ℝ) := by
    apply dimH_le_of_polynomial_nets (Nat.cast_nonneg m)
      (pow_pos (add_pos_of_pos_of_nonneg two_pos hB.le) m)
    intro ε hε hεone
    have hpack := finitePackingNumber_le_of_radial_centered_dist_bounds
      hcurves hcomp (mem_univ q) ha haD ht htD hε (subset_univ _) (subset_univ _)
      (fun x hx => hx) hm hρ hLp hg0 hgl hgu
    have he : 8 * L ^ 2 * ρ * sqrt m / ((t * D / sinh D) * ε) = B / ε := by
      dsimp [B]
      rw [div_div]
    rw [he] at hpack
    obtain ⟨S, hcard, hS, hnet⟩ := exists_finset_net_card_le_of_packing hε
      (⌊(1 + B / ε) ^ m⌋₊) (fun A hA hsep => by
        exact_mod_cast (card_le_finitePackingNumber A hA hsep).trans hpack)
    refine ⟨S, fun x hx => hS hx, ?_, fun x hx => ?_⟩
    · have hfloor := Nat.floor_le (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hB.le hε.le)) m).le
      have hceil : (1 + B / ε) ^ m ≤
          (((1 + Nat.ceil (B / ε)) ^ m : ℕ) : ℝ) := by
        push_cast
        exact pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hB.le hε.le))
          (add_le_add (le_refl 1) (Nat.le_ceil (B / ε))) m
      exact (show (S.card : ℝ) ≤ (⌊(1 + B / ε) ^ m⌋₊ : ℝ) by
        exact_mod_cast hcard).trans
          (hfloor.trans (hceil.trans (ceil_covering_bound_le_polynomial hB.le hε hεone m)))
    · obtain ⟨y, hy, hxy⟩ := hnet x hx
      exact ⟨y, hy, hxy.le⟩
  simpa only [ENNReal.ofReal_natCast] using hd

theorem dimH_eq_of_open_bilipschitz_ball
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 1 (univ : Set X))
    (q : X) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m)
    (f : ball q ρ → EuclideanSpace ℝ (Fin m))
    (hlower : ∀ x y, L⁻¹ * dist x y ≤ dist (f x) (f y))
    (hupper : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hopen : IsOpen (range f)) :
    dimH (univ : Set X) = m := by
  let A : ℕ → Set X := fun n => {x | dist q x ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)}
  have hA : ∀ n, dimH (A n) ≤ m := by
    intro n
    apply annulus_dimH_le_of_chart hcurves hcomp hρ hL hm f hlower hupper
      (div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
    have hden : 1 ≤ (n : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)
    exact (div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).2 hden |>.trans hden
  have hcover : (univ : Set X) = {q} ∪ ⋃ n, A n := by
    symm
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = q
    · exact Or.inl hx
    · have hd : 0 < dist q x := dist_pos.mpr (Ne.symm hx)
      obtain ⟨n, hn⟩ := exists_nat_gt (max (dist q x) ((dist q x)⁻¹))
      have hlo : (dist q x)⁻¹ < (n : ℝ) + 1 :=
        (lt_of_le_of_lt (le_max_right (dist q x) ((dist q x)⁻¹)) hn).trans (lt_add_one (n : ℝ))
      have hh : 1 < ((n : ℝ) + 1) * dist q x := (inv_lt_iff_one_lt_mul₀ hd).mp hlo
      exact Or.inr (mem_iUnion.mpr ⟨n,
        (div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).mpr
          (le_of_lt (hh.trans_eq (mul_comm ((n : ℝ) + 1) (dist q x)))),
        (lt_of_le_of_lt (le_max_left (dist q x) ((dist q x)⁻¹)) hn).le.trans
          (le_add_of_nonneg_right zero_le_one)⟩)
  have hupperdim : dimH (univ : Set X) ≤ m := by
    rw [hcover, dimH_union, dimH_singleton, dimH_iUnion]
    exact max_le bot_le (iSup_le hA)
  have hf : LipschitzWith ⟨L, (zero_le_one.trans hL)⟩ f :=
    LipschitzWith.of_dist_le_mul hupper
  have hfrange : dimH (range f) = m := by
    have hd := Real.dimH_of_nonempty_interior (s := range f)
      (by rw [hopen.interior_eq]; exact ⟨f ⟨q, mem_ball_self hρ⟩, mem_range_self _⟩)
    rw [finrank_euclideanSpace_fin] at hd
    exact hd
  have hchart : dimH (range f) ≤ dimH (ball q ρ) := by
    have h := hf.dimH_image_le (univ : Set (ball q ρ))
    have hi := (isometry_subtype_coe (s := ball q ρ)).dimH_image (univ : Set (ball q ρ))
    simpa only [image_univ, Subtype.range_coe] using h.trans_eq hi.symm
  exact le_antisymm hupperdim (hfrange ▸ hchart.trans (dimH_mono (subset_univ _)))

end DifferentialGeometry.Geometry.Collapse

end

end

set_option autoImplicit false

noncomputable section

open Set Metric Filter Bundle Manifold Real
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison.Toponogov DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem dimH_three_of_sectional_bound_and_chart
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hsec : ∀ y, SectionalBoundedBelowAt g y (-1)) (q : M)
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L)
    (f : ball q ρ → EuclideanSpace ℝ (Fin 3))
    (hlower : ∀ x y, L⁻¹ * dist x y ≤ dist (f x) (f y))
    (hupper : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hopen : IsOpen (range f)) :
    dimH (univ : Set M) = 3 := by
  have hcomp : fourPointComparison 1 (univ : Set M) := by
    intro z hz a ha b hb c hc hax hbx hcx
    let R := 1 + dist z q + dist a q + dist b q + dist c q
    have hzR : z ∈ ball q R := by
      simp only [mem_ball, R]
      linarith [dist_nonneg (x := a) (y := q), dist_nonneg (x := b) (y := q),
        dist_nonneg (x := c) (y := q)]
    have haR : a ∈ ball q R := by
      simp only [mem_ball, R]
      linarith [dist_nonneg (x := z) (y := q), dist_nonneg (x := b) (y := q),
        dist_nonneg (x := c) (y := q)]
    have hbR : b ∈ ball q R := by
      simp only [mem_ball, R]
      linarith [dist_nonneg (x := z) (y := q), dist_nonneg (x := a) (y := q),
        dist_nonneg (x := c) (y := q)]
    have hcR : c ∈ ball q R := by
      simp only [mem_ball, R]
      linarith [dist_nonneg (x := z) (y := q), dist_nonneg (x := a) (y := q),
        dist_nonneg (x := b) (y := q)]
    exact fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric q
      (by norm_num) (fun y hy => hsec y) z hzR a haR b hbR c hcR hax hbx hcx
  exact dimH_eq_of_open_bilipschitz_ball
    (fun a b η hη => exists_arbitrarily_short_riemannian_curve g hmetric a b hη)
    hcomp q hρ hL (by norm_num) f hlower hupper hopen

theorem pairedAngleComparison_distanceCoordinates_volume_lower
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hdim : Module.finrank ℝ E = 3)
    {Ω V : Set M} {a b : Fin 3 → M} {q : M} {a₀ A δ r : ℝ}
    (hpacket : PairedAngleComparison δ V a b) (hcomp : fourPointComparison 1 Ω)
    (hV : V ⊆ Ω) (hanchors : range a ∪ range b ⊆ Ω)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδm : δ ≤ 1 / 300) (hr : 0 < r)
    (hbuffer : ball q (2 * r) ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A) :
    let μ := 1 - 3 * δ ^ 2 - 12 * δ
    let e := min 1 (min (a₀ / 2)
      (min (δ ^ 2 / (4 * cosh (A + 1) / sinh a₀)) (μ * r / 2)))
    0 < e ∧ ENNReal.ofReal ((e / 2) ^ 3 / (3 * sqrt 3)) ≤
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g (ball q (r / 2)) := by
  obtain ⟨-, he, hcube, hlip⟩ := hpacket.cube_subset_distanceCoordinates_image_three
    (fun a b η hη => exists_arbitrarily_short_riemannian_curve g hmetric a b hη)
    hcomp hV hanchors ha₀ hδ hδm hr isClosed_closedBall.isComplete hbuffer hbounds
  exact ⟨he, (volume_lower_of_local_image_cube g hEnorm hdim hlip.lipschitzOnWith
    he (v := distanceCoordinates 2 a q) hcube).1⟩

theorem exists_pointed_limit_with_volume_implication
    {Z : ℕ → Type u} [∀ n, MetricSpace (Z n)] [∀ n, CompleteSpace (Z n)]
    [∀ n, ChartedSpace H (Z n)] [∀ n, IsManifold I ∞ (Z n)]
    [∀ n, T2Space (TangentBundle I (Z n))] [∀ n, SigmaCompactSpace (Z n)]
    (g : ∀ n, SmoothRiemannianMetric I (Z n))
    (hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b))
    (hdim : Module.finrank ℝ E = 3) (p : ∀ n, Z n) {κ ρ : ℕ → ℝ}
    (hκ : ∀ n, 0 ≤ κ n) (hκzero : Tendsto κ atTop (𝓝 0))
    (hρ : Tendsto ρ atTop atTop)
    (hsec : ∀ n, ∀ y ∈ ball (p n) (ρ n), SectionalBoundedBelowAt (g n) y (-κ n)) :
    ∃ (Y : Type) (m : MetricSpace Y), letI := m
      ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        PointedGHConverges (fun n => p (φ n)) q ∧ dimH (univ : Set Y) ≤ 3 ∧
        fourPointComparison 0 (univ : Set Y) ∧
        (2 < dimH (univ : Set Y) → ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop,
          ENNReal.ofReal v ≤ ballVolume (g (φ n)) (p (φ n)) 2) := by
  obtain ⟨Y, m, q, φ, hφ, hc, hp, hconv, hd, hcomp, -⟩ :=
    exists_pointed_limit_of_growing_sectional_lower_bound g hmetric p hκ hκzero hρ hsec
  let := m
  refine ⟨Y, m, q, φ, hφ, hc, hp, hconv, by simpa [hdim] using hd, hcomp, ?_⟩
  intro hdimlo
  exact eventually_volume_ball_two_lower_of_growing_sectional_bound
    (fun n => g (φ n)) (fun n => hmetric (φ n)) hdim (fun n => hκ (φ n))
    (hκzero.comp hφ.tendsto_atTop) (hρ.comp hφ.tendsto_atTop)
    (fun n => hsec (φ n)) hconv hdimlo

theorem eventually_local_coordinate_cubes_of_limit_dimension
    {X : Type*} [MetricSpace X] {Z : ℕ → Type*}
    [∀ n, MetricSpace (Z n)] [∀ n, CompleteSpace (Z n)]
    {p : ∀ n, Z n} {x : X} (hconv : PointedGHConverges p x)
    (hcurves : ∀ n, ∀ a b : Z n, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → Z n, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcomp : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, fourPointComparison 1 (ball (p n) R))
    (hcompX : fourPointComparison 0 (univ : Set X))
    (hdimlo : 2 < dimH (univ : Set X)) (hdimhi : dimH (univ : Set X) ≤ 3) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop, ∃ y : Z n, ∃ c : Fin 3 → Z n,
      dist y (p n) < 1 / 2 ∧
      {w : EuclideanSpace ℝ (Fin 3) | ∀ j, |w j - dist y (c j)| ≤ e / 4} ⊆
        distanceCoordinates 2 c '' ball (p n) 2 ∧
      LipschitzWith (NNReal.sqrt 3) (distanceCoordinates 2 c) := by
  have : CompleteSpace X := hconv.complete_space
  obtain ⟨q, hq, a, b, hpacket, -, -⟩ := exists_local_paired_angle_anchors
    (hconv.arbitrarily_short_curves hcurves) hcompX hdimlo hdimhi x
  obtain ⟨a₀, A, r, R, -, -, hr, hrsmall, -, he, htail⟩ :=
    exists_uniform_local_volume_cubes hconv hcurves hcomp hpacket (mem_ball.mp hq)
  refine ⟨localVolumeCubeRadius a₀ A r, he, ?_⟩
  filter_upwards [htail] with n hn
  obtain ⟨y, c, d, hy, -, -, -, -, -, -, hcube, hlip⟩ := hn
  refine ⟨y, c, hy, hcube.trans (image_mono ?_), hlip⟩
  intro z hz
  rw [mem_ball] at hz ⊢
  calc dist z (p n) ≤ dist z y + dist y (p n) := dist_triangle z y (p n)
    _ < r / 2 + 1 / 2 := add_lt_add hz hy
    _ < 2 := by linarith [hrsmall]

end DifferentialGeometry.Geometry.Comparison
