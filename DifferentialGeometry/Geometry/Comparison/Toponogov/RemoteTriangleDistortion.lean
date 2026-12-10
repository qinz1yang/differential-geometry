module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteHinge
public import DifferentialGeometry.Geometry.Comparison.Toponogov.MinimizingRay

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

universe u uE uH

def RemotePointTriangle {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric I M),
    ¬ CompactSpace M →
      RiemannianMetricComplete (I := I) g →
        DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow (I := I) g 0 →
          ∀ p : M, ∃ Dray : ℝ, ∀ y : M,
            Dray < (riemannianEDistOf (I := I) g p y).toReal →
              ∃ w : M,
                (riemannianEDistOf (I := I) g y w).toReal =
                    (riemannianEDistOf (I := I) g p y).toReal ∧
                  3 / 2 * (riemannianEDistOf (I := I) g p y).toReal ≤
                    (riemannianEDistOf (I := I) g p w).toReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section CompatibleMetric

variable [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem exists_unit_minimizing_initial_vector
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hd : 0 < (riemannianEDist I p q).toReal) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u (riemannianEDist I p q).toReal = q := by
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q
    (riemannianEDist_ne_top (I := I) p q)
  let d : ℝ := (riemannianEDist I p q).toReal
  let u : TangentSpace I p := d⁻¹ • v
  have hsq : g.inner p v v = d ^ 2 := by
    rw [← Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg (I := I) g p v), hlen]
  have hunit : g.inner p u u = 1 := by
    dsimp only [u]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p d⁻¹ v, hsq, ← mul_pow,
      inv_mul_cancel₀ hd.ne', one_pow]
  have hsmul : d • u = v := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  refine ⟨u, hunit, ?_⟩
  calc
    _ = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (d • u) := by
      rw [Intrinsic.Geodesic.expMapIntrinsic_def]
      exact (Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u d).symm
    _ = q := by rw [hsmul, hv]

theorem remote_point_triangle_of_compatible_metric
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ D : ℝ, ∀ y : M, D < (riemannianEDist I p y).toReal →
      ∃ z : M, (riemannianEDist I y z).toReal = (riemannianEDist I p y).toReal ∧
        3 / 2 * (riemannianEDist I p y).toReal ≤ (riemannianEDist I p z).toReal := by
  classical
  by_contra hnone
  have hbad (D : ℝ) : ∃ y : M, D < (riemannianEDist I p y).toReal ∧
      ¬ ∃ z : M, (riemannianEDist I y z).toReal = (riemannianEDist I p y).toReal ∧
        3 / 2 * (riemannianEDist I p y).toReal ≤ (riemannianEDist I p z).toReal := by
    by_contra hD
    apply hnone
    refine ⟨D, fun y hy => ?_⟩
    by_contra hgoal
    exact hD ⟨y, hy, hgoal⟩
  choose y hy hyBad using fun n : ℕ => hbad ((n : ℝ) + 1)
  let d : ℕ → ℝ := fun n => (riemannianEDist I p (y n)).toReal
  have hdpos (n : ℕ) : 0 < d n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [d]
    linarith [hy n]
  have hd : Tendsto d atTop atTop := tendsto_atTop.2 fun B => by
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    dsimp only [d]
    linarith [hy n]
  choose v hunit hend using fun n =>
    exists_unit_minimizing_initial_vector (I := I) g hEnorm p (y n) (hdpos n)
  have hmin (n : ℕ) : (riemannianEDist I p
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (v n) (d n))).toReal = d n := by
    rw [hend n]
  obtain ⟨u, hu, phi, hphi, hlim, hray⟩ :=
    exists_minimizing_ray_subsequence (I := I) g hEnorm p v d hunit hdpos hmin hd
  let gamma : ℝ → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  have hrayReal (L : ℝ) (hL : 0 ≤ L) :
      (riemannianEDist I p (gamma L)).toReal = L := by
    rw [hray L hL, ENNReal.toReal_ofReal hL]
  have hdiff : Tendsto (fun n => v (phi n) - u) atTop (𝓝 (0 : TangentSpace I p)) := by
    simpa only [Function.comp_def, sub_self] using hlim.sub_const u
  have hdelta : Tendsto (fun n => Real.sqrt
      (g.inner p (v (phi n) - u) (v (phi n) - u))) atTop (𝓝 (0 : ℝ)) := by
    have h := ((continuous_sqrt_gInner_self (I := I) g p).tendsto 0).comp hdiff
    simpa only [Function.comp_def, map_zero, zero_apply, Real.sqrt_zero] using h
  obtain ⟨n, hn⟩ := (hdelta.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let j : ℕ := phi n
  let alpha : ℝ := (riemannianEDist I (y j) (gamma (d j))).toReal
  have halpha : alpha < d j / 2 := by
    have h := complete_equal_arm_norm (I := I) g hEnorm hsec p (v j) u (d j)
      (hdpos j) (hunit j) hu (hmin j)
    rw [hend j] at h
    have hsmall := mul_lt_mul_of_pos_left hn (hdpos j)
    change alpha ≤ _ at h
    dsimp only [j] at h hsmall ⊢
    linarith
  have htri (x y z : M) : (riemannianEDist I x z).toReal ≤
      (riemannianEDist I x y).toReal + (riemannianEDist I y z).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨riemannianEDist_ne_top (I := I) x y,
        riemannianEDist_ne_top (I := I) y z⟩)
      (riemannianEDist_triangle (I := I) (x := x) (y := y) (z := z))
    simpa only [ENNReal.toReal_add (riemannianEDist_ne_top (I := I) x y)
      (riemannianEDist_ne_top (I := I) y z)] using h
  let f : ℝ → ℝ := fun t => (riemannianEDist I (y j) (gamma (d j + t))).toReal
  have hf : Continuous f := by
    have hc := radialDistToReal_continuous (I := I) g hEnorm p (y j) u
    have h := hc.comp (continuous_const_add (d j))
    simpa only [f, gamma, Function.comp_def, Intrinsic.Geodesic.expMapIntrinsic_def,
      Intrinsic.Geodesic.intrinsicGeodesic_smul, riemannianEDist_comm] using h
  have hf0 : f 0 < d j := by
    change (riemannianEDist I (y j) (gamma (d j + 0))).toReal < d j
    rw [add_zero]
    change alpha < d j
    linarith [hdpos j]
  have hfd : d j ≤ f (d j) := by
    have h := htri p (y j) (gamma (d j + d j))
    rw [hrayReal (d j + d j) (by linarith [hdpos j])] at h
    change d j + d j ≤ d j + f (d j) at h
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (hdpos j).le hf.continuousOn ⟨hf0.le, hfd⟩
  have hsegment : (riemannianEDist I (gamma (d j)) (gamma (d j + t))).toReal ≤ t := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u
      (s := d j) (t := d j + t) (by linarith [ht.1])
    rw [hu, Real.sqrt_one, one_mul, add_sub_cancel_left] at h
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal ht.1] using hreal
  have htLower : d j ≤ alpha + t := by
    have h := htri (y j) (gamma (d j)) (gamma (d j + t))
    change f t ≤ alpha + _ at h
    rw [hft] at h
    linarith
  apply hyBad j
  refine ⟨gamma (d j + t), hft, ?_⟩
  rw [hrayReal (d j + t) (by linarith [hdpos j, ht.1])]
  change 3 / 2 * d j ≤ d j + t
  linarith

end CompatibleMetric

theorem remotePointTriangle : RemotePointTriangle I := by
  intro M _ _ _ _ _ _ g _ hcomplete hsec p
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    refine ⟨0, fun y hy => ?_⟩
    have hpy : p = y := Subsingleton.elim _ _
    rw [← hpy, riemannianEDistOf_self, ENNReal.toReal_zero] at hy
    exact (lt_irrefl 0 hy).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : PseudoEMetricSpace M := inferInstance
    let : CompleteSpace M := hcomplete.complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := fun y v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
    have hcone (y : M) : metricRm04At (I := I) g y ∈
        tensor04SectionalNonnegativeCone (I := I) (M := M) :=
      (sectionalBoundedBelowAt_zero_iff (I := I) g y).mp (hsec y)
    simpa only [riemannianEDistOf] using
      remote_point_triangle_of_compatible_metric (I := I) g hEnorm hcone p

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

end



set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

private theorem comparisonAngle_lower_of_perturbed_equal_arms
    {R D a b c : ℝ} (hR : 0 < R) (hRD : 10 * D < R)
    (ha : |a - R| ≤ D) (hb : |b - R| ≤ D) (hc : 3 / 2 * R - D ≤ c) :
    R / 2 < a ∧ R / 2 < b ∧ Real.pi / 3 ≤ comparisonAngle a b c := by
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have halow : 9 * R / 10 ≤ a := by linarith
  have hblow : 9 * R / 10 ≤ b := by linarith
  have haup : a ≤ 11 * R / 10 := by linarith
  have hbup : b ≤ 11 * R / 10 := by linarith
  have hclow : 14 * R / 10 ≤ c := by linarith
  have hca : a ^ 2 ≤ (11 * R / 10) ^ 2 :=
    (sq_le_sq₀ ha0.le (by positivity)).mpr haup
  have hcb : b ^ 2 ≤ (11 * R / 10) ^ 2 :=
    (sq_le_sq₀ hb0.le (by positivity)).mpr hbup
  have hcc : (14 * R / 10) ^ 2 ≤ c ^ 2 :=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr hclow
  have hab : (9 * R / 10) * (9 * R / 10) ≤ a * b :=
    mul_le_mul halow hblow (by positivity) ha0.le
  have hcos : (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * a * b)).mpr
    nlinarith [sq_nonneg R]
  refine ⟨by linarith, by linarith, ?_⟩
  have hang := Real.arccos_le_arccos hcos
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
    (by nlinarith [Real.pi_pos])] at hang
  exact hang

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_remote_triangle_of_additive_distortion
    (g0 : SmoothRiemannianMetric I M) (hnoncompact : ¬ CompactSpace M)
    (hcomplete : RiemannianMetricComplete g0) (hsec : SectionalBoundedBelow g0 0)
    (p : M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ g : SmoothRiemannianMetric I M,
      (∀ x z : M, |(riemannianEDistOf g x z).toReal -
        (riemannianEDistOf g0 x z).toReal| ≤ D) →
      ∀ y : M, R0 < (riemannianEDistOf g0 p y).toReal →
      ∃ z : M,
        (riemannianEDistOf g0 p y).toReal < (riemannianEDistOf g0 p z).toReal ∧
        (riemannianEDistOf g0 p y).toReal / 2 < (riemannianEDistOf g y p).toReal ∧
        (riemannianEDistOf g0 p y).toReal / 2 < (riemannianEDistOf g y z).toReal ∧
        Real.pi / 3 ≤ comparisonAngle (riemannianEDistOf g y p).toReal
          (riemannianEDistOf g y z).toReal (riemannianEDistOf g p z).toReal := by
  obtain ⟨R, hR⟩ := remotePointTriangle (I := I) M g0 hnoncompact hcomplete hsec p
  refine ⟨max R (10 * D) + 1, by positivity, ?_⟩
  intro g hdist y hy
  have hyR : R < (riemannianEDistOf g0 p y).toReal := by
    have hh := le_max_left R (10 * D)
    linarith
  have hyD : 10 * D < (riemannianEDistOf g0 p y).toReal := by
    have hh := le_max_right R (10 * D)
    linarith
  obtain ⟨z, hz, hfar⟩ := hR y hyR
  have hypos : 0 < (riemannianEDistOf g0 p y).toReal := by linarith
  have ha := hdist y p
  rw [riemannianEDistOf_comm g0 y p] at ha
  have hb := hdist y z
  rw [hz] at hb
  have hc : 3 / 2 * (riemannianEDistOf g0 p y).toReal - D ≤
      (riemannianEDistOf g p z).toReal := by
    have hh := (abs_le.mp (hdist p z)).1
    linarith
  obtain ⟨hap, hbp, hang⟩ :=
    comparisonAngle_lower_of_perturbed_equal_arms hypos hyD ha hb hc
  exact ⟨z, by linarith, hap, hbp, hang⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
