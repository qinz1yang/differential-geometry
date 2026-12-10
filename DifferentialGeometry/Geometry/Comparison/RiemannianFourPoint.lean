module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Exponential.ProperBalls
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerCurvatureHinge

public section

set_option autoImplicit false
noncomputable section
open Set Metric Bundle Manifold InnerProductGeometry Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Comparison

universe u

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem fourPointComparison_sq_of_sectional_lower_bound_on_eight_ball
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (o : M) {k R : ℝ} (hk : 0 < k)
    (hsec : ∀ y ∈ Metric.ball o (8 * R), SectionalBoundedBelowAt g y (-k ^ 2)) :
    fourPointComparison (k ^ 2) (Metric.ball o R) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have : IsRiemannianManifold I M := by
    constructor
    intro a b
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]
  have hEnorm : IsMetricNorm (I := I) g := isMetricNorm_of_riemannianBundle g
  have he (a b : M) : riemannianEDist I a b = ENNReal.ofReal (dist a b) := hmetric a b
  have hd (a b : M) : (riemannianEDist I a b).toReal = dist a b := by
    rw [he, ENNReal.toReal_ofReal dist_nonneg]
  intro x hx a ha b hb c hc hax hbx hcx
  change dist x o < R at hx
  have hR : 0 < R := dist_nonneg.trans_lt hx
  have hpos (a : M) (hax : a ≠ x) : 0 < dist x a := dist_pos.mpr hax.symm
  obtain ⟨u, hu, hua⟩ := Exponential.exists_unit_intrinsic_vector_of_pos_distance g hEnorm x a
    (by rw [hd]; exact hpos a hax)
  obtain ⟨v, hv, hvb⟩ := Exponential.exists_unit_intrinsic_vector_of_pos_distance g hEnorm x b
    (by rw [hd]; exact hpos b hbx)
  obtain ⟨w, hw, hwc⟩ := Exponential.exists_unit_intrinsic_vector_of_pos_distance g hEnorm x c
    (by rw [hd]; exact hpos c hcx)
  rw [hd] at hua hvb hwc
  have hangle (A B : M) (hA : A ∈ Metric.ball o R) (hB : B ∈ Metric.ball o R)
      (hAx : A ≠ x) (hBx : B ≠ x) (U V : TangentSpace I x)
      (hU : g.inner x U U = 1) (hV : g.inner x V V = 1)
      (hUA : intrinsicGeodesic g hEnorm x U (dist x A) = A)
      (hVB : intrinsicGeodesic g hEnorm x V (dist x B) = B) :
      comparisonAngleNegCurvature (k ^ 2) (dist x A) (dist x B) (dist A B) ≤ angle U V := by
    have hminA : (riemannianEDist I x
        (intrinsicGeodesic g hEnorm x U (dist x A))).toReal = dist x A := by rw [hUA, hd]
    have hminB : (riemannianEDist I x
        (intrinsicGeodesic g hEnorm x V (dist x B))).toReal = dist x B := by rw [hVB, hd]
    have hA2 : dist x A < 2 * R := by
      have h := dist_triangle x o A
      rw [dist_comm o A] at h
      linarith [Metric.mem_ball.mp hA]
    have hB2 : dist x B < 2 * R := by
      have h := dist_triangle x o B
      rw [dist_comm o B] at h
      linarith [Metric.mem_ball.mp hB]
    have hlens : ∀ s ∈ Icc (0 : ℝ) (dist x A), ∀ t ∈ Icc (0 : ℝ) (dist x B), ∀ y : M,
        riemannianEDist I (intrinsicGeodesic g hEnorm x U s) y +
          riemannianEDist I y (intrinsicGeodesic g hEnorm x V t) =
          riemannianEDist I (intrinsicGeodesic g hEnorm x U s)
            (intrinsicGeodesic g hEnorm x V t) →
        SectionalBoundedBelowAt g y (-k ^ 2) := by
      intro s hs t ht y hy
      let P := intrinsicGeodesic g hEnorm x U s
      let Q := intrinsicGeodesic g hEnorm x V t
      have hxs : dist x P = s := by
        have h := Toponogov.unit_intrinsic_subsegment_dist g hEnorm x U hU
          (dist x A) s (hpos A hAx) hs.1 hs.2 hminA
        rwa [hd] at h
      have hxt : dist x Q = t := by
        have h := Toponogov.unit_intrinsic_subsegment_dist g hEnorm x V hV
          (dist x B) t (hpos B hBx) ht.1 ht.2 hminB
        rwa [hd] at h
      have hyreal : dist P y + dist y Q = dist P Q := by
        rw [he, he, he, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hy
        simpa only [ENNReal.toReal_ofReal (add_nonneg dist_nonneg dist_nonneg),
          ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal hy
      have hPQ : dist P Q ≤ s + t := by
        have h := dist_triangle P x Q
        rwa [dist_comm P x, hxs, hxt] at h
      have hxy : dist x y ≤ 2 * s + t := by
        have h := dist_triangle x P y
        rw [hxs] at h
        linarith [dist_nonneg (x := y) (y := Q)]
      apply hsec y
      change dist y o < 8 * R
      have h := dist_triangle y x o
      rw [dist_comm y x] at h
      linarith [hx, hs.2, ht.2]
    have h := Toponogov.hyperbolicComparisonAngle_le_arccos_inner_of_sectional_lower_bound_on_minimizing_lenses
      g hEnorm x U V hk (hpos A hAx) (hpos B hBx) hU hV hminA hminB hlens
    rw [hUA, hVB, hd] at h
    have hn (Z : TangentSpace I x) (hZ : g.inner x Z Z = 1) : ‖Z‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      change Real.sqrt (g.inner x Z Z) = 1
      rw [hZ, Real.sqrt_one]
    rw [comparisonAngleNegCurvature, ite_eq_right (pow_ne_zero 2 hk.ne'), Real.sqrt_sq hk.le]
    have hinner : inner ℝ U V = g.inner x U V := hEnorm.inner_eq x U V
    simpa only [Toponogov.hyperbolicComparisonAngle, Toponogov.hyperbolicComparisonCosine, angle, hinner,
      hn U hU, hn V hV, one_mul, div_one] using h
  have hab := hangle a b ha hb hax hbx u v hu hv hua hvb
  have hbc := hangle b c hb hc hbx hcx v w hv hw hvb hwc
  have hca := hangle c a hc ha hcx hax w u hw hu hwc hua
  have hsum := angle_le_angle_add_angle u (-w) v
  rw [angle_neg_right, angle_neg_left, angle_comm w v] at hsum
  rw [angle_comm w u] at hca
  linarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem fourPointComparison_of_sectional_lower_bound_on_eight_ball
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (o : M) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ y ∈ Metric.ball o (8 * R), SectionalBoundedBelowAt g y (-κ)) :
    fourPointComparison κ (Metric.ball o R) := by
  have hpositive (K : ℝ) (hK : 0 < K)
      (hsecK : ∀ y ∈ Metric.ball o (8 * R), SectionalBoundedBelowAt g y (-K)) :
      fourPointComparison K (Metric.ball o R) := by
    have h := fourPointComparison_sq_of_sectional_lower_bound_on_eight_ball
      g hmetric o (Real.sqrt_pos.mpr hK) (by simpa only [Real.sq_sqrt hK.le] using hsecK)
    simpa only [Real.sq_sqrt hK.le] using h
  by_cases hzero : κ = 0
  · subst κ
    have hcomp (K : ℝ) (hK : 0 < K) : fourPointComparison K (Metric.ball o R) := by
      apply hpositive K hK
      intro y hy
      exact (hsec y hy).mono (by linarith)
    intro x hx a ha b hb c hc hax hbx hcx
    have hpos : ∀ᶠ K : ℝ in 𝓝[>] 0, 0 < K := self_mem_nhdsWithin
    have hid : Tendsto (fun K : ℝ => K) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim (A B : M) (hA : A ≠ x) (hB : B ≠ x) :
        Tendsto (fun K : ℝ => comparisonAngleNegCurvature K
          (dist x A) (dist x B) (dist A B)) (𝓝[>] 0)
          (𝓝 (Toponogov.comparisonAngle (dist x A) (dist x B) (dist A B))) :=
      tendsto_comparisonAngleNegCurvature_zero hid tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds (hpos.mono fun _ h => h.le)
        (dist_pos.mpr hA.symm) (dist_pos.mpr hB.symm)
    have hsum := ((hlim a b hax hbx).add (hlim b c hbx hcx)).add (hlim c a hcx hax)
    have h := le_of_tendsto hsum (hpos.mono fun K hK =>
      hcomp K hK x hx a ha b hb c hc hax hbx hcx)
    simpa only [comparisonAngleNegCurvature_zero] using h
  · exact hpositive κ (lt_of_le_of_ne hκ (Ne.symm hzero)) hsec

theorem fourPointComparison_zero_univ_of_sectional_nonneg {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hsec : ∀ y, SectionalBoundedBelowAt g y 0) :
    fourPointComparison 0 (univ : Set M) := by
  intro z _ a _ b _ c _ hax hbx hcx
  let R := 1 + dist a z + dist b z + dist c z
  have hz : z ∈ ball z R := by
    simp only [mem_ball, dist_self, R]
    positivity
  have ha : a ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := b) (y := z), dist_nonneg (x := c) (y := z)]
  have hb : b ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := c) (y := z)]
  have hc : c ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := b) (y := z)]
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric z le_rfl
    (fun y _ => by rw [neg_zero]; exact hsec y) z hz a ha b hb c hc hax hbx hcx

theorem exists_local_fourPointComparison_of_sectional_lower_bound
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {Ω : Set M} (hΩ : IsOpen Ω) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ y ∈ Ω, SectionalBoundedBelowAt g y (-κ)) :
    ∀ z ∈ Ω, ∃ U : Set M, IsOpen U ∧ fourPointComparison κ U ∧ z ∈ U := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
  refine ⟨Metric.ball z (r / 8), Metric.isOpen_ball, ?_, Metric.mem_ball_self (by positivity)⟩
  apply fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric z hκ
  intro y hy
  apply hsec y
  have hradius : 8 * (r / 8) = r := by ring
  rw [hradius] at hy
  exact hball hy


section Sequence

variable {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

omit [∀ i, T2Space (TangentBundle I (X i))] in
theorem eventually_fourPointComparison_rescaled_ball_buffer
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) (R : ℝ) :
    ∀ᶠ i in atTop,
      @fourPointComparison (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) (L i ^ 2)⁻¹
        (@Metric.ball (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace
          (p i) R) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (8 * R))] with i hi
  let : MetricSpace (X i) := (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : CompleteSpace (X i) :=
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball
    (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i) (hρ i))
    (p i) (inv_nonneg.mpr (sq_nonneg _)) fun y hy =>
      DifferentialGeometry.Geometry.Curvature.CurvatureRadius.sectionalBoundedBelowAt_rescaled_ball
        (m := mX i) (g i) (hmetric i) (p i) (hρ i) (hsec i)
        y (_root_.Metric.ball_subset_ball hi hy)

omit [∀ i, T2Space (TangentBundle I (X i))] in
theorem eventually_fourPointComparison_rescaled_ball
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) (R : ℝ) :
    ∀ᶠ i in atTop,
      @fourPointComparison (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) 1
        (@Metric.ball (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace
          (p i) R) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (max 1 (8 * R)))] with i hi
  let : MetricSpace (X i) := (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : CompleteSpace (X i) :=
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  have h1 : 1 ≤ L i := (le_max_left _ _).trans hi
  have hκ : -1 ≤ -(L i ^ 2)⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball
    (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i) (hρ i))
    (p i) zero_le_one fun y hy =>
      (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.sectionalBoundedBelowAt_rescaled_ball
        (m := mX i) (g i) (hmetric i) (p i) (hρ i) (hsec i)
        y (_root_.Metric.ball_subset_ball ((le_max_right _ _).trans hi) hy)).mono hκ

end Sequence

end DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [ConnectedSpace M] [SigmaCompactSpace M]

theorem fourPointComparison_ball_of_complete_of_sectionalBoundedBelowAt
    {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (o : M) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ y ∈ riemannianBallOf g o (8 * R), SectionalBoundedBelowAt g y (-κ)) :
    letI := inducedMetricSpace g
    ∀ K : ℝ, κ ≤ K → fourPointComparison K (ball o R) := by
  exact letI := inducedMetricSpace g
    letI : CompleteSpace M := (riemannianMetricComplete_iff_completeSpace (I := I) (g := g)
      (inducedMetricSpace_hmetric g)).mp hg
    fun K hK => fourPointComparison_of_sectional_lower_bound_on_eight_ball g
      (inducedMetricSpace_hmetric g) o (hκ.trans hK) (by
        intro y hy
        rw [inducedMetricSpace_ball g o (8 * R)] at hy
        exact (hsec y hy).mono (by linarith))

end DifferentialGeometry.Geometry.Comparison
