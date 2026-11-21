module

public import DifferentialGeometry.Geometry.Comparison.DenseEuclideanTangents
public import DifferentialGeometry.Geometry.Metric.SegmentLog
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

section

set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem dist_le_dist_segmentLog_of_fourPointComparison_zero
    {X : Type*} [MetricSpace X] {q : X} [HasAnglesAt q]
    (hcomp : fourPointComparison 0 (univ : Set X))
    (x y : X) (γ : Icc (0 : ℝ) (dist q x) → X)
    (τ : Icc (0 : ℝ) (dist q y) → X)
    (hγ : Isometry γ) (hτ : Isometry τ)
    (hγ0 : γ ⟨0, le_rfl, dist_nonneg⟩ = q)
    (hτ0 : τ ⟨0, le_rfl, dist_nonneg⟩ = q)
    (hγend : γ ⟨dist q x, dist_nonneg, le_rfl⟩ = x)
    (hτend : τ ⟨dist q y, dist_nonneg, le_rfl⟩ = y) :
    dist x y ≤ dist (segmentLog x γ hγ hγ0) (segmentLog y τ hτ hτ0) := by
  have hlim := dist_div_tendsto_segmentLog x y γ τ hγ hτ hγ0 hτ0
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by exact zero_lt_one)] with t ht
  have hxt : dist q x * t ∈ Icc (0 : ℝ) (dist q x) :=
    ⟨mul_nonneg dist_nonneg ht.1.le, mul_le_of_le_one_right dist_nonneg ht.2.le⟩
  have hyt : dist q y * t ∈ Icc (0 : ℝ) (dist q y) :=
    ⟨mul_nonneg dist_nonneg ht.1.le, mul_le_of_le_one_right dist_nonneg ht.2.le⟩
  let xt := γ ⟨dist q x * t, hxt⟩
  let yt := τ ⟨dist q y * t, hyt⟩
  have hx0 : dist q xt = t * dist q x := by
    conv_lhs => rw [← hγ0, hγ.dist_eq]
    change |(0 : ℝ) - dist q x * t| = _
    rw [zero_sub, abs_neg, abs_of_nonneg hxt.1, mul_comm]
  have hy0 : dist q yt = t * dist q y := by
    conv_lhs => rw [← hτ0, hτ.dist_eq]
    change |(0 : ℝ) - dist q y * t| = _
    rw [zero_sub, abs_neg, abs_of_nonneg hyt.1, mul_comm]
  have hxend : dist xt x = (1 - t) * dist q x := by
    conv_lhs => rw [← hγend, hγ.dist_eq]
    change |dist q x * t - dist q x| = _
    rw [abs_of_nonpos (by linarith only [hxt.2])]
    ring
  have hyend : dist yt y = (1 - t) * dist q y := by
    conv_lhs => rw [← hτend, hτ.dist_eq]
    change |dist q y * t - dist q y| = _
    rw [abs_of_nonpos (by linarith only [hyt.2])]
    ring
  have hfirst := quadratic_side_comparison_of_fourPointComparison hcomp
    (mem_univ q) (mem_univ x) (mem_univ xt) (mem_univ yt) ⟨ht.1.le, ht.2.le⟩ hx0 hxend
  have hsecond := quadratic_side_comparison_of_fourPointComparison hcomp
    (mem_univ q) (mem_univ y) (mem_univ yt) (mem_univ x) ⟨ht.1.le, ht.2.le⟩ hy0 hyend
  rw [dist_comm yt q, hy0, dist_comm yt x, dist_comm yt xt] at hfirst
  rw [dist_comm x q] at hsecond
  have hsecond' := mul_le_mul_of_nonneg_left hsecond ht.1.le
  have hsq : (t * dist x y) ^ 2 ≤ dist xt yt ^ 2 := by
    nlinarith only [hfirst, hsecond']
  rw [IccExtend_of_mem dist_nonneg γ hxt, IccExtend_of_mem dist_nonneg τ hyt,
    le_div_iff₀ ht.1, mul_comm (dist x y) t]
  exact (sq_le_sq₀ (mul_nonneg ht.1.le dist_nonneg) dist_nonneg).mp hsq

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_finite_euclidean_comparison_of_dense_tangent_isometries
    {X : Type*} [MetricSpace X] [∀ q : X, HasAnglesAt q]
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hsegments : ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    {m : ℕ} {S : Set X} (hS : Dense S)
    (hregular : ∀ q ∈ S, ∃ e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m),
      e EuclideanCone.tip = 0)
    {ι : Type*} [Finite ι] (p : X) (a : ι → X) :
    ∃ v : ι → EuclideanSpace ℝ (Fin m),
      (∀ i, ‖v i‖ = dist p (a i)) ∧ ∀ i j, dist (a i) (a j) ≤ dist (v i) (v j) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεone (j : ℕ) : ε j ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hnear (j : ℕ) : ∃ q ∈ S, q ∈ ball p (ε j) :=
    hS.exists_mem_open isOpen_ball ⟨p, mem_ball_self (hεpos j)⟩
  choose q hqS hqball using hnear
  have hqt : Tendsto q atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hqball j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hconfiguration (j : ℕ) : ∃ v : ι → EuclideanSpace ℝ (Fin m),
      (∀ i, ‖v i‖ = dist (q j) (a i)) ∧
      ∀ i k, dist (a i) (a k) ≤ dist (v i) (v k) := by
    obtain ⟨e, he⟩ := hregular (q j) (hqS j)
    choose γ hγ hγ0 hγend using fun i => hsegments (q j) (a i)
    refine ⟨fun i => e (segmentLog (a i) (γ i) (hγ i) (hγ0 i)), ?_, ?_⟩
    · intro i
      rw [← dist_zero_right, ← he, e.dist_eq, EuclideanCone.dist_tip, segmentLog_radius]
    · intro i k
      rw [e.dist_eq]
      exact dist_le_dist_segmentLog_of_fourPointComparison_zero hcomp
        (a i) (a k) (γ i) (γ k) (hγ i) (hγ k) (hγ0 i) (hγ0 k) (hγend i) (hγend k)
  choose v hvnorm hvdist using hconfiguration
  have hbounded (j : ℕ) (i : ι) : ‖v j i‖ ≤ dist p (a i) + 1 := by
    rw [hvnorm]
    have htri := dist_triangle (q j) p (a i)
    have hq : dist (q j) p < ε j := hqball j
    linarith [hεone j]
  let A (j : ℕ) : ∀ i : ι, closedBall (0 : EuclideanSpace ℝ (Fin m)) (dist p (a i) + 1) :=
    fun i => ⟨v j i, by simpa only [mem_closedBall, dist_zero_right] using hbounded j i⟩
  obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq A
  have hlim (i : ι) : Tendsto (fun j => v (φ j) i) atTop (𝓝 (w i).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hw.apply_nhds i)
  refine ⟨fun i => (w i).val, ?_, ?_⟩
  · intro i
    apply tendsto_nhds_unique (hlim i).norm
    have hd := (hqt.comp hφ.tendsto_atTop).dist (tendsto_const_nhds (x := a i))
    exact hd.congr' (Eventually.of_forall fun j => (hvnorm (φ j) i).symm)
  · intro i k
    exact ge_of_tendsto ((hlim i).dist (hlim k))
      (Eventually.of_forall fun j => hvdist (φ j) i k)

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_finite_euclidean_comparison_of_local_comparison_zero_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 0 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∀ (ι : Type*) [Finite ι], ∀ p : X, ∀ a : ι → X, ∃ v : ι → EuclideanSpace ℝ (Fin m),
        (∀ i, ‖v i‖ = dist p (a i)) ∧
        ∀ i j, dist (a i) (a j) ≤ dist (v i) (v j) := by
  have hlocalOne : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω := by
    intro p
    obtain ⟨Ω, hΩ, hc, hp⟩ := hlocal p
    exact ⟨Ω, hΩ, hc.of_zero (by norm_num), hp⟩
  let : ProperSpace X := properSpace_of_local_comparison_and_dimH hcurves
    (by norm_num : (0 : ℝ) ≤ 0) hdim hlocal
  have hsegments := exists_metric_segment_of_locallyCompact_of_arbitrarily_short_curves hcurves
  have hisosegments : ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y := by
    intro x y
    obtain ⟨f, _, hf0, hf1, hfd⟩ := hsegments x y
    exact exists_isometric_segment_of_dist_eq_mul hf0 hf1 hfd
  have hcomp : fourPointComparison 0 (univ : Set X) :=
    fourPointComparison_of_complete_local_comparison (by norm_num) hisosegments hlocal
  obtain ⟨m, hmn, hglobal, hopen, S, _, hS, hregular⟩ :=
    exists_dense_euclidean_tangents_of_local_comparison_and_dimH hcurves hdim hlocalOne
  let : ∀ q : X, HasAnglesAt q := fun q => by
    obtain ⟨Ω, hΩ, hc, hq⟩ := hlocalOne q
    exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hc hq
  exact ⟨m, hmn, hglobal, hopen, fun ι _ p a =>
    exists_finite_euclidean_comparison_of_dense_tangent_isometries hcomp hisosegments
      hS hregular p a⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
