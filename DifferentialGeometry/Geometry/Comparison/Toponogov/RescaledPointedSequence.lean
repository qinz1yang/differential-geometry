module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteShortening
public import DifferentialGeometry.Geometry.Comparison.Toponogov.EscapingRadialArms
public import DifferentialGeometry.Geometry.Exponential.ProperBalls

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem tendsto_equal_arm_distance_of_angle_pi {ι : Type*} {l : Filter ι}
    {d theta : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ 2 * r)
    (htheta : Tendsto theta l (𝓝 Real.pi))
    (hcompare : ∀ᶠ i in l, theta i ≤ comparisonAngle r r (d i)) :
    Tendsto d l (𝓝 (2 * r)) := by
  have hangle : Tendsto (fun i => comparisonAngle r r (d i)) l (𝓝 Real.pi) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' htheta tendsto_const_nhds hcompare
      (Filter.Eventually.of_forall fun i => (comparisonAngle_mem_Icc r r (d i)).2)
  have hcos : Tendsto (fun i => Real.cos (comparisonAngle r r (d i))) l (𝓝 (-1)) := by
    simpa only [Real.cos_pi, Function.comp_def] using
      Real.continuous_cos.continuousAt.tendsto.comp hangle
  have hformula : ∀ᶠ i in l,
      d i ^ 2 = 2 * r ^ 2 * (1 - Real.cos (comparisonAngle r r (d i))) := by
    filter_upwards [hd] with i hi
    have hlower : |r - r| ≤ d i := by simpa only [sub_self, abs_zero] using hi.1
    have hupper : d i ≤ r + r := by linarith [hi.2]
    have hcosine := cos_comparisonAngle hr hr hlower hupper
    have hden : 2 * r * r ≠ 0 := by positivity
    have hid := (div_eq_iff hden).mp hcosine.symm
    nlinarith
  have hprod : Tendsto
      (fun i => 2 * r ^ 2 * (1 - Real.cos (comparisonAngle r r (d i))))
      l (𝓝 ((2 * r) ^ 2)) := by
    have hlimit := (tendsto_const_nhds :
      Tendsto (fun _ : ι => 2 * r ^ 2) l (𝓝 (2 * r ^ 2))).mul
        ((tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1)).sub hcos)
    have heq : 2 * r ^ 2 * (1 - (-1)) = (2 * r) ^ 2 := by ring
    simpa only [heq] using hlimit
  have hsq : Tendsto (fun i => d i ^ 2) l (𝓝 ((2 * r) ^ 2)) :=
    hprod.congr' (hformula.mono fun _ hi => hi.symm)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have heq : (fun i => Real.sqrt (d i ^ 2)) =ᶠ[l] d :=
    hd.mono fun i hi => Real.sqrt_sq hi.1
  have hrnonneg : 0 ≤ 2 * r := by positivity
  simpa only [Real.sqrt_sq hrnonneg] using hsqrt.congr' heq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

theorem tendsto_rescaled_intrinsic_opposite_arms
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o : ℕ → M) (u v : ∀ i, TangentSpace I (o i)) (a b lam : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hlam : ∀ i, 0 < lam i)
    (hu : ∀ i, g.inner (o i) (u i) (u i) = 1)
    (hv : ∀ i, g.inner (o i) (v i) (v i) = 1)
    (hminA : ∀ i, (riemannianEDist I (o i)
      (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (a i))).toReal = a i)
    (hminB : ∀ i, (riemannianEDist I (o i)
      (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (b i))).toReal = b i)
    (hfarA : Tendsto (fun i => lam i * a i) atTop atTop)
    (hfarB : Tendsto (fun i => lam i * b i) atTop atTop)
    (hangle : Tendsto (fun i => comparisonAngle (a i) (b i)
      (riemannianEDist I
        (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (a i))
        (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (b i))).toReal)
      atTop (𝓝 Real.pi))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => lam i * (riemannianEDist I
      (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (r / lam i))
      (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (r / lam i))).toReal)
      atTop (𝓝 (2 * r)) := by
  let d : ℕ → ℝ := fun i => lam i * (riemannianEDist I
    (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (r / lam i))
    (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (r / lam i))).toReal
  let theta : ℕ → ℝ := fun i => comparisonAngle (a i) (b i)
    (riemannianEDist I
      (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (a i))
      (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (b i))).toReal
  have hlarge : ∀ᶠ i in atTop, r / lam i ≤ a i ∧ r / lam i ≤ b i := by
    filter_upwards [hfarA (eventually_ge_atTop r), hfarB (eventually_ge_atTop r)]
      with i hiA hiB
    change r ≤ lam i * a i at hiA
    change r ≤ lam i * b i at hiB
    constructor
    · apply (div_le_iff₀ (hlam i)).2
      simpa only [mul_comm] using hiA
    · apply (div_le_iff₀ (hlam i)).2
      simpa only [mul_comm] using hiB
  have htri (x y z : M) : (riemannianEDist I x z).toReal ≤
      (riemannianEDist I x y).toReal + (riemannianEDist I y z).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Exponential.riemannianEDist_ne_top (I := I) x y,
        Exponential.riemannianEDist_ne_top (I := I) y z⟩)
      (riemannianEDist_triangle (I := I) (x := x) (y := y) (z := z))
    simpa only [ENNReal.toReal_add (Exponential.riemannianEDist_ne_top (I := I) x y)
      (Exponential.riemannianEDist_ne_top (I := I) y z)] using h
  have hbounds : ∀ᶠ i in atTop, 0 ≤ d i ∧ d i ≤ 2 * r := by
    filter_upwards [hlarge] with i hi
    have hrad : 0 < r / lam i := div_pos hr (hlam i)
    have hradA := unit_intrinsic_subsegment_dist (I := I) g hEnorm (o i) (u i)
      (hu i) (a i) (r / lam i) (ha i) hrad.le hi.1 (hminA i)
    have hradB := unit_intrinsic_subsegment_dist (I := I) g hEnorm (o i) (v i)
      (hv i) (b i) (r / lam i) (hb i) hrad.le hi.2 (hminB i)
    constructor
    · exact mul_nonneg (hlam i).le ENNReal.toReal_nonneg
    · have h := htri
        (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (r / lam i)) (o i)
        (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (r / lam i))
      rw [riemannianEDist_comm (I := I)
        (x := intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (r / lam i))
        (y := o i), hradA, hradB] at h
      change lam i * _ ≤ 2 * r
      calc
        _ ≤ lam i * (r / lam i + r / lam i) :=
          mul_le_mul_of_nonneg_left h (hlam i).le
        _ = 2 * r := by
          field_simp [(hlam i).ne']
          ring
  have hcompare : ∀ᶠ i in atTop, theta i ≤ comparisonAngle r r (d i) := by
    filter_upwards [hlarge] with i hi
    have hrad : 0 < r / lam i := div_pos hr (hlam i)
    have h := complete_comparisonAngle_shortening (I := I) g hEnorm hsec
      (o i) (u i) (v i) (r / lam i) (a i) (r / lam i) (b i)
      hrad hi.1 hrad hi.2 (hu i) (hv i) (hminA i) (hminB i)
    have hscale := comparisonAngle_scale (r / lam i) (r / lam i)
      (riemannianEDist I
        (intrinsicGeodesic (I := I) g hEnorm (o i) (u i) (r / lam i))
        (intrinsicGeodesic (I := I) g hEnorm (o i) (v i) (r / lam i))).toReal
      (hlam i)
    have hcancel : lam i * (r / lam i) = r := by field_simp [(hlam i).ne']
    rw [hcancel] at hscale
    exact h.trans_eq hscale.symm
  exact tendsto_equal_arm_distance_of_angle_pi hr hbounds hangle hcompare

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

theorem exists_escaping_opposite_intrinsic_arms
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hescape : Tendsto (fun i => (riemannianEDist I p (x i)).toReal) atTop atTop)
    (hscaled : Tendsto (fun i => lam i * (riemannianEDist I p (x i)).toReal)
      atTop atTop) :
    let D : ℕ → ℝ := fun i => (riemannianEDist I p (x i)).toReal
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ (wMinus wPlus : ∀ n, TangentSpace I (x (phi n))),
        (∀ n, g.inner (x (phi n)) (wMinus n) (wMinus n) = 1 ∧
          g.inner (x (phi n)) (wPlus n) (wPlus n) = 1) ∧
        (∀ n, intrinsicGeodesic (I := I) g hEnorm (x (phi n)) (wMinus n)
          (D (phi n)) = p) ∧
        (∀ n, intrinsicGeodesic (I := I) g hEnorm (x (phi n)) (wPlus n)
          (riemannianEDist I (x (phi n)) (x (phi (n + 1)))).toReal = x (phi (n + 1))) ∧
        (∀ n, 1 ≤ D (phi n) ∧ D (phi n) ≤
          (riemannianEDist I (x (phi n)) (x (phi (n + 1)))).toReal) ∧
        Tendsto (fun n => lam (phi n) * D (phi n)) atTop atTop ∧
        Tendsto (fun n => lam (phi n) *
          (riemannianEDist I (x (phi n)) (x (phi (n + 1)))).toReal) atTop atTop ∧
        ∀ r : ℝ, 0 < r → Tendsto (fun n => lam (phi n) * (riemannianEDist I
          (intrinsicGeodesic (I := I) g hEnorm (x (phi n)) (wMinus n) (r / lam (phi n)))
          (intrinsicGeodesic (I := I) g hEnorm (x (phi n)) (wPlus n)
            (r / lam (phi n)))).toReal) atTop (𝓝 (2 * r)) := by
  dsimp only
  let D : ℕ → ℝ := fun i => (riemannianEDist I p (x i)).toReal
  obtain ⟨phi, hphi, u, v, hu, hvunit, hvconv, hvend, hpositive, hgrowth,
    _, hratio, hselectedScaled, _⟩ :=
    exists_convergent_fast_radial_arms (I := I) g hEnorm p x lam hescape hscaled
  let q : ℕ → M := fun n => x (phi n)
  let a : ℕ → ℝ := fun n => D (phi n)
  let c : ℕ → ℝ := fun n => (riemannianEDist I (q n) (q (n + 1))).toReal
  let scale : ℕ → ℝ := fun n => lam (phi n)
  have ha (n : ℕ) : 0 < a n := by
    change 0 < (riemannianEDist I p (x (phi n))).toReal
    linarith [hpositive n]
  have hscale (n : ℕ) : 0 < scale n := hlam (phi n)
  have hdouble (n : ℕ) : 2 * a n ≤ a (n + 1) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      2 * a n ≤ ((n : ℝ) + 2) * a n :=
        mul_le_mul_of_nonneg_right (by linarith) (ha n).le
      _ ≤ a (n + 1) := hgrowth n
  have htri (y z w : M) : (riemannianEDist I y w).toReal ≤
      (riemannianEDist I y z).toReal + (riemannianEDist I z w).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Exponential.riemannianEDist_ne_top (I := I) y z,
        Exponential.riemannianEDist_ne_top (I := I) z w⟩)
      (riemannianEDist_triangle (I := I) (x := y) (y := z) (z := w))
    simpa only [ENNReal.toReal_add (Exponential.riemannianEDist_ne_top (I := I) y z)
      (Exponential.riemannianEDist_ne_top (I := I) z w)] using h
  have hconnector (n : ℕ) : a n ≤ c n := by
    have h := htri p (q n) (q (n + 1))
    change a (n + 1) ≤ a n + c n at h
    linarith [hdouble n]
  have hc (n : ℕ) : 0 < c n := (ha n).trans_le (hconnector n)
  have hbackDistance (n : ℕ) : (riemannianEDist I (q n) p).toReal = a n := by
    rw [riemannianEDist_comm]
  have hexMinus : ∀ n, ∃ w : TangentSpace I (q n), g.inner (q n) w w = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm (q n) w (a n) = p := by
    intro n
    have hdistpos : 0 < (riemannianEDist I (q n) p).toReal := by
      rw [hbackDistance]
      exact ha n
    obtain ⟨w, hw, hend⟩ := Exponential.exists_unit_intrinsic_vector_of_pos_distance (I := I)
      g hEnorm (q n) p hdistpos
    refine ⟨w, hw, ?_⟩
    simpa only [hbackDistance] using hend
  have hexPlus : ∀ n, ∃ w : TangentSpace I (q n), g.inner (q n) w w = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm (q n) w (c n) = q (n + 1) := by
    intro n
    exact Exponential.exists_unit_intrinsic_vector_of_pos_distance (I := I)
      g hEnorm (q n) (q (n + 1)) (hc n)
  choose wMinus hwMinus hwMinusEnd using hexMinus
  choose wPlus hwPlus hwPlusEnd using hexPlus
  have hminMinus (n : ℕ) : (riemannianEDist I (q n)
      (intrinsicGeodesic (I := I) g hEnorm (q n) (wMinus n) (a n))).toReal = a n := by
    rw [hwMinusEnd, hbackDistance]
  have hminPlus (n : ℕ) : (riemannianEDist I (q n)
      (intrinsicGeodesic (I := I) g hEnorm (q n) (wPlus n) (c n))).toReal = c n := by
    rw [hwPlusEnd]
  have hradialMin (n : ℕ) : (riemannianEDist I p
      (intrinsicGeodesic (I := I) g hEnorm p (v n) (a n))).toReal = a n := by
    rw [hvend]
  have hvnext : Tendsto (fun n => v (n + 1)) atTop (𝓝 u) :=
    hvconv.comp (tendsto_add_atTop_nat 1)
  have hfar : Tendsto (fun n => comparisonAngle (a n) (c n) (a (n + 1)))
      atTop (𝓝 Real.pi) := by
    have h := tendsto_far_comparisonAngle_pi_of_convergent_initial_vectors (I := I)
      g hEnorm hsec p u v (fun n => v (n + 1)) a (fun n => a (n + 1))
      hu hvunit (fun n => hvunit (n + 1)) hvconv hvnext ha hdouble
      hradialMin (fun n => hradialMin (n + 1)) hratio
    have hend (n : ℕ) : intrinsicGeodesic (I := I) g hEnorm p (v n) (a n) = q n :=
      hvend n
    simpa only [hend, c] using h
  have hmovingAngle : Tendsto (fun n => comparisonAngle (a n) (c n)
      (riemannianEDist I
        (intrinsicGeodesic (I := I) g hEnorm (q n) (wMinus n) (a n))
        (intrinsicGeodesic (I := I) g hEnorm (q n) (wPlus n) (c n))).toReal)
      atTop (𝓝 Real.pi) := by
    simpa only [hwMinusEnd, hwPlusEnd] using hfar
  have hscaledA : Tendsto (fun n => scale n * a n) atTop atTop := hselectedScaled
  have hscaledC : Tendsto (fun n => scale n * c n) atTop atTop := by
    apply tendsto_atTop_mono _ hscaledA
    intro n
    exact mul_le_mul_of_nonneg_left (hconnector n) (hscale n).le
  refine ⟨phi, hphi, wMinus, wPlus, ?_, hwMinusEnd, hwPlusEnd, ?_, hscaledA, hscaledC, ?_⟩
  · intro n
    exact ⟨hwMinus n, hwPlus n⟩
  · intro n
    exact ⟨hpositive n, hconnector n⟩
  · intro r hr
    exact tendsto_rescaled_intrinsic_opposite_arms (I := I) g hEnorm hsec q wMinus wPlus
      a c scale ha hc hscale hwMinus hwPlus hminMinus hminPlus hscaledA hscaledC hmovingAngle hr

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped _root_.Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

abbrev spatialRescaledPointedSeq (g : SmoothRiemannianMetric I M)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i) :
    PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := x i
    metric := scaleMetric (lam i ^ 2) (sq_pos_of_pos (hlam i)) g }

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem spatialRescaledPointedSeq_edist (g : SmoothRiemannianMetric I M)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i) (i : ℕ) (y z : M) :
    riemannianEDistOf (I := I) ((spatialRescaledPointedSeq g x lam hlam).obj i).metric y z =
      ENNReal.ofReal (lam i) * riemannianEDistOf (I := I) g y z := by
  change riemannianEDistOf (I := I)
    (scaleMetric (lam i ^ 2) (sq_pos_of_pos (hlam i)) g) y z = _
  rw [edistOf_scale, Real.sqrt_sq (hlam i).le]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem spatialRescaledPointedSeq_dist (g : SmoothRiemannianMetric I M)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i) (i : ℕ) (y z : M) :
    (riemannianEDistOf (I := I)
      ((spatialRescaledPointedSeq g x lam hlam).obj i).metric y z).toReal =
      lam i * (riemannianEDistOf (I := I) g y z).toReal := by
  rw [spatialRescaledPointedSeq_edist, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hlam i).le]

omit [CompleteSpace E] in
theorem spatialRescaledPointedSeq_complete (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i) :
    SeqMetricComplete (I := I) (spatialRescaledPointedSeq g x lam hlam) := by
  constructor
  intro i
  have hscaled : RiemannianMetricComplete (I := I)
      (scaleMetric (lam i ^ 2) (sq_pos_of_pos (hlam i)) g) :=
    hg.of_lower (sq_pos_of_pos (hlam i)) (fun y v => by
      simp only [scaleMetric_inner, le_refl])
  exact hscaled.complete

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem spatialRescaledPointedSeq_subseq (g : SmoothRiemannianMetric I M)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i) (phi : ℕ → ℕ) :
    (spatialRescaledPointedSeq g x lam hlam).subseq phi =
      spatialRescaledPointedSeq g (x ∘ phi) (lam ∘ phi) (fun i => hlam (phi i)) := rfl

section PointedMaps

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] in
theorem spatialRescaledPointedSeq_basepoint_map (g : SmoothRiemannianMetric I M)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
      (spatialRescaledPointedSeq g x lam hlam) L subseq) (k : ℕ) :
    Phi.map k L.basepoint = x (subseq k) := Phi.basepoint_map k

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem reference_eq_limit_compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    {Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : Convergence.MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (phi : ℕ → ℕ) (hphi : StrictMono phi) (k : ℕ) :
    ((C.compSubseq phi hphi).domain k).referenceMetric =
      ((C.compSubseq phi hphi).domain k).limitMetric := hreference (phi k)

end PointedMaps

section IntrinsicArms

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem rescaledArms_real_triangle (y z w : M) :
    (riemannianEDist I y w).toReal ≤
      (riemannianEDist I y z).toReal + (riemannianEDist I z w).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Exponential.riemannianEDist_ne_top (I := I) y z,
      Exponential.riemannianEDist_ne_top (I := I) z w⟩)
    (riemannianEDist_triangle (I := I) (x := y) (y := z) (z := w))
  simpa only [ENNReal.toReal_add (Exponential.riemannianEDist_ne_top (I := I) y z)
    (Exponential.riemannianEDist_ne_top (I := I) z w)] using h

omit [CompleteSpace E] in
private theorem rescaledArms_subsegment_dist
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (hv : g.inner p v v = 1)
    (a : ℝ) (ha : 0 < a)
    (hmin : (riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm p v a)).toReal = a)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsa : s ≤ a) (hta : t ≤ a) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm p v s)
      (intrinsicGeodesic (I := I) g hEnorm p v t)).toReal = |s - t| := by
  have hradial (r : ℝ) (hr : 0 ≤ r) (hra : r ≤ a) :=
    unit_intrinsic_subsegment_dist (I := I) g hEnorm p v hv a r ha hr hra hmin
  have hordered (r q : ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) (hqa : q ≤ a) :
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm p v r)
        (intrinsicGeodesic (I := I) g hEnorm p v q)).toReal = q - r := by
    have hupper := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hrq
    rw [hv, Real.sqrt_one, one_mul] at hupper
    have hupperReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hrq)] at hupperReal
    have htri := rescaledArms_real_triangle (I := I) p
      (intrinsicGeodesic (I := I) g hEnorm p v r)
      (intrinsicGeodesic (I := I) g hEnorm p v q)
    rw [hradial r hr (hrq.trans hqa), hradial q (hr.trans hrq) hqa] at htri
    linarith
  rcases le_total s t with hst | hts
  · rw [hordered s t hs hst hta, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  · rw [riemannianEDist_comm, hordered t s ht hts hsa,
      abs_of_nonneg (sub_nonneg.mpr hts)]

omit [CompleteSpace E] [ConnectedSpace M] in
theorem spatialRescaledPointedSeq_intrinsic_edist_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (i : ℕ) (v : TangentSpace I (x i)) (hv : g.inner (x i) v v = 1)
    (r : ℝ) (hr : 0 ≤ r) :
    riemannianEDistOf (I := I) ((spatialRescaledPointedSeq g x lam hlam).obj i).metric
      (x i) (intrinsicGeodesic (I := I) g hEnorm (x i) v (r / lam i)) ≤
        ENNReal.ofReal r := by
  rw [spatialRescaledPointedSeq_edist,
    riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
  have hupper := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm (x i) v
    (s := 0) (t := r / lam i) (div_nonneg hr (hlam i).le)
  rw [intrinsicGeodesic_zero, hv, Real.sqrt_one, one_mul, sub_zero] at hupper
  calc
    _ ≤ ENNReal.ofReal (lam i) * ENNReal.ofReal (r / lam i) :=
      mul_le_mul_right hupper _
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul (hlam i).le, mul_div_cancel₀ r (hlam i).ne']

omit [CompleteSpace E] in
theorem eventually_spatialRescaledPointedSeq_intrinsic_dist
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (v : ∀ i, TangentSpace I (x i)) (hv : ∀ i, g.inner (x i) (v i) (v i) = 1)
    (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : ∀ i, (riemannianEDist I (x i)
      (intrinsicGeodesic (I := I) g hEnorm (x i) (v i) (a i))).toReal = a i)
    (hfar : Tendsto (fun i => lam i * a i) atTop atTop)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ i in atTop, (riemannianEDistOf (I := I)
      ((spatialRescaledPointedSeq g x lam hlam).obj i).metric
      (intrinsicGeodesic (I := I) g hEnorm (x i) (v i) (s / lam i))
      (intrinsicGeodesic (I := I) g hEnorm (x i) (v i) (t / lam i))).toReal = |s - t| := by
  filter_upwards [hfar (eventually_ge_atTop (max s t))] with i hi
  have hsa : s / lam i ≤ a i := (div_le_iff₀ (hlam i)).2 (by
    calc s ≤ max s t := le_max_left s t
      _ ≤ lam i * a i := hi
      _ = a i * lam i := mul_comm _ _)
  have hta : t / lam i ≤ a i := (div_le_iff₀ (hlam i)).2 (by
    calc t ≤ max s t := le_max_right s t
      _ ≤ lam i * a i := hi
      _ = a i * lam i := mul_comm _ _)
  rw [spatialRescaledPointedSeq_dist,
    riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm,
    rescaledArms_subsegment_dist (I := I) g hEnorm (x i) (v i) (hv i)
      (a i) (ha i) (hmin i) (s / lam i) (t / lam i)
      (div_nonneg hs (hlam i).le) (div_nonneg ht (hlam i).le) hsa hta,
    ← sub_div, abs_div, abs_of_pos (hlam i), mul_div_cancel₀ _ (hlam i).ne']

theorem exists_spatialRescaledPointedSeq_approximate_opposite_rays
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hescape : Tendsto (fun i => (riemannianEDist I p (x i)).toReal) atTop atTop)
    (hscaled : Tendsto (fun i => lam i * (riemannianEDist I p (x i)).toReal)
      atTop atTop) :
    let X := spatialRescaledPointedSeq g x lam hlam
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ alpha beta : ℕ → ℝ → M,
      (∀ n, alpha n 0 = x (phi n) ∧ beta n 0 = x (phi n)) ∧
      (∀ n r, 0 ≤ r →
        riemannianEDistOf (I := I) (X.obj (phi n)).metric (x (phi n)) (alpha n r) ≤
          ENNReal.ofReal r ∧
        riemannianEDistOf (I := I) (X.obj (phi n)).metric (x (phi n)) (beta n r) ≤
          ENNReal.ofReal r) ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → ∀ᶠ n in atTop,
        (riemannianEDistOf (I := I) (X.obj (phi n)).metric
          (alpha n s) (alpha n t)).toReal = |s - t| ∧
        (riemannianEDistOf (I := I) (X.obj (phi n)).metric
          (beta n s) (beta n t)).toReal = |s - t|) ∧
      (∀ r, 0 ≤ r → Tendsto (fun n =>
        (riemannianEDistOf (I := I) (X.obj (phi n)).metric
          (alpha n r) (beta n r)).toReal) atTop (𝓝 (2 * r))) := by
  dsimp only
  obtain ⟨phi, hphi, wMinus, wPlus, hunit, hminus, hplus, hpositive,
    hfarMinus, hfarPlus, hopposite⟩ :=
    exists_escaping_opposite_intrinsic_arms (I := I) g hEnorm hsec p x lam hlam
      hescape hscaled
  let q : ℕ → M := x ∘ phi
  let scale : ℕ → ℝ := lam ∘ phi
  have hscale (n : ℕ) : 0 < scale n := hlam (phi n)
  let a : ℕ → ℝ := fun n => (riemannianEDist I p (q n)).toReal
  let b : ℕ → ℝ := fun n => (riemannianEDist I (q n) (q (n + 1))).toReal
  let alpha : ℕ → ℝ → M := fun n r =>
    intrinsicGeodesic (I := I) g hEnorm (q n) (wMinus n) (r / scale n)
  let beta : ℕ → ℝ → M := fun n r =>
    intrinsicGeodesic (I := I) g hEnorm (q n) (wPlus n) (r / scale n)
  have ha (n : ℕ) : 0 < a n := by
    have h := (hpositive n).1
    change 1 ≤ a n at h
    linarith
  have hb (n : ℕ) : 0 < b n := (ha n).trans_le (hpositive n).2
  have hminMinus (n : ℕ) : (riemannianEDist I (q n)
      (intrinsicGeodesic (I := I) g hEnorm (q n) (wMinus n) (a n))).toReal = a n := by
    dsimp only [a, q, Function.comp_def]
    rw [hminus n, riemannianEDist_comm]
  have hminPlus (n : ℕ) : (riemannianEDist I (q n)
      (intrinsicGeodesic (I := I) g hEnorm (q n) (wPlus n) (b n))).toReal = b n := by
    dsimp only [b, q, Function.comp_def]
    rw [hplus n]
  have hcenter (n : ℕ) : alpha n 0 = x (phi n) ∧ beta n 0 = x (phi n) := by
    constructor
    · dsimp only [alpha, q, Function.comp_def]
      rw [zero_div, intrinsicGeodesic_zero]
    · dsimp only [beta, q, Function.comp_def]
      rw [zero_div, intrinsicGeodesic_zero]
  refine ⟨phi, hphi, alpha, beta, hcenter, ?_, ?_, ?_⟩
  · intro n r hr
    exact ⟨spatialRescaledPointedSeq_intrinsic_edist_le (I := I) g hEnorm q scale hscale
      n (wMinus n) (hunit n).1 r hr,
      spatialRescaledPointedSeq_intrinsic_edist_le (I := I) g hEnorm q scale hscale
        n (wPlus n) (hunit n).2 r hr⟩
  · intro s t hs ht
    have hleft := eventually_spatialRescaledPointedSeq_intrinsic_dist (I := I)
      g hEnorm q scale hscale wMinus (fun n => (hunit n).1) a ha hminMinus
      hfarMinus s t hs ht
    have hright := eventually_spatialRescaledPointedSeq_intrinsic_dist (I := I)
      g hEnorm q scale hscale wPlus (fun n => (hunit n).2) b hb hminPlus
      hfarPlus s t hs ht
    exact hleft.and hright
  · intro r hr
    rcases eq_or_lt_of_le hr with hrzero | hrpos
    · subst r
      simpa only [alpha, beta, zero_div, intrinsicGeodesic_zero, riemannianEDistOf_self,
        ENNReal.toReal_zero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · refine (hopposite r hrpos).congr' (Eventually.of_forall fun n => ?_)
      have hpoint := spatialRescaledPointedSeq_dist (I := I) g x lam hlam
        (phi n) (alpha n r) (beta n r)
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] at hpoint
      exact hpoint.symm

end IntrinsicArms

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
