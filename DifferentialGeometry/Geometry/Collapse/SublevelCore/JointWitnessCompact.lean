module

public import DifferentialGeometry.Analysis.InnerProductSpace.BilinearConormalStability
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound
public import DifferentialGeometry.Topology.Morse.RegularLevel.FieldBand
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Metric.Distance.LipschitzLevel
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CoreIsotopyGeometry
public import DifferentialGeometry.Topology.Morse.RegularLevel.BandGraphIsotopy
public import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding
public import DifferentialGeometry.Topology.LevelSet.Sublevel
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

theorem conormal_scalar_regression :
    0 < (ContinuousLinearMap.id ℝ ℝ) (2 / 3) := by
  have hG : (ContinuousLinearMap.mul ℝ ℝ) 1 = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  have hH : ((3 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (2 / 3) = ContinuousLinearMap.id ℝ ℝ := by
    ext; norm_num
  exact Analysis.InnerProductSpace.apply_representer_pos (V := ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    ((3 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ)
    (fun u v => by simp [mul_comm]) (fun u v => by simp [mul_comm])
    (fun v hv => by simpa using mul_self_pos.mpr hv) (δ := 1 / 2) (σ := 0) (m := 1)
    (by norm_num) (by norm_num)
    (fun v => by simp; nlinarith [mul_self_nonneg v])
    (fun v => by simp; nlinarith [mul_self_nonneg v])
    (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (b := 1) hG hH (by norm_num)
    (by simp) (fun v => by simp) (by norm_num)

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

section PC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem radialSublevel_band_package (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x)) :
    IsCompact (η ⁻¹' Icc (1 / 8 : ℝ) 3) ∧
      ∃ Φ : ℝ → Diffeomorph I I M M ∞, ∀ x, η x = 1 → ∀ s t, 1 / 8 ≤ s → s ≤ t → t ≤ 3 →
        η (Φ (t - 1) x) = t ∧
        (1 - 2 * (ε : ℝ)) / (1 - ε) * (t - s) ≤
          dist p (Φ (t - 1) x) - dist p (Φ (s - 1) x) := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  obtain ⟨Φ, -, -, -, -, hval, -, -, -, htrack, -⟩ :=
    radialBand_gradient_product g hEnorm hε1 he hclose hlip hW hCW hηW hgrad
  refine ⟨isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc, Φ, ?_⟩
  intro x hx s t hs hst ht
  refine ⟨?_, htrack x hx s t hs hst ht⟩
  have h := hval x (by rw [hx]; norm_num) t ⟨hs.trans hst, ht⟩
  rwa [hx] at h

theorem radialSublevels_isotopic (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {ρ ρ' : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) (hρ' : ρ' ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ G : ℝ → Diffeomorph I I M M ∞,
      G 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2) ∧
      (∃ T : Set M, IsCompact T ∧ T ⊆ η ⁻¹' Ioo (1 / 8) 3 ∧
        ∀ t x, x ∉ T → G t x = x ∧ (G t).symm x = x) ∧
      G 1 '' {x | η x ≤ ρ'} = {x | η x ≤ ρ} := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  have hK : IsCompact (η ⁻¹' Icc (1 / 8 : ℝ) 3) :=
    isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc
  have hKann := radialBand_subset_annulus hclose he
  obtain ⟨Φ, hΦ0, hΦc, -, hΦadd, hval, -⟩ :=
    radialBand_gradient_product g hEnorm hε1 he hclose hlip hW hCW hηW hgrad
  obtain ⟨G, hG0, hGc, -, hT, himg⟩ := Topology.Morse.exists_band_sublevel_isotopy_of_contMDiffOn hη hW hηW
    (by norm_num : (1 / 8 : ℝ) < 3) (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc (1 / 8 : ℝ) 3)
    (⟨by linarith [hρ.1], by linarith [hρ.2]⟩ : ρ ∈ Ioo (1 / 8 : ℝ) 3)
    (⟨by linarith [hρ'.1], by linarith [hρ'.2]⟩ : ρ' ∈ Ioo (1 / 8 : ℝ) 3) hK
    (fun x hx => hCW x (hKann hx).1.le (hKann hx).2.le) Φ hΦc hΦadd
    (fun x => by rw [hΦ0]; rfl) hval
  exact ⟨G, hG0, hGc, hT, himg⟩

end PC

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem compact_alternative_sublevel_type [CompactSpace N] [Nonempty N] [ConnectedSpace M]
    [T2Space M] (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (j : PartialDiffeomorph I I N M ∞) (hsrc : j.source = univ)
    (hupper : ∀ z (v : TangentSpace I z),
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        4 * h.inner z v v)
    (n : N) {D R e : ℝ} (hR : 0 < R) (hD0 : 0 ≤ D)
    (hD : ∀ x, riemannianEDistOf h n x ≤ ENNReal.ofReal D)
    {η : M → ℝ} (hη : ∀ y, |η y - (riemannianEDistOf g (j n) y).toReal / R| < e)
    (hsmall : 2 * D / R + e < 1 / 5) :
    (∀ ρ : ℝ, 1 / 5 ≤ ρ → {y | η y ≤ ρ} = univ) ∧
      ∃ d : Diffeomorph I I N M ∞, ∀ x, d x = j x :=
  ⟨fun _ hρ => Topology.sublevel_eq_univ_of_lt
      (radial_lt_fifth_of_compact_model h g j hsrc hupper n hR hD0 hD hη hsmall) hρ,
    Topology.Manifold.exists_diffeomorph_of_compactSpace j hsrc⟩

end Compact

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

omit [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)] in
theorem exists_scale_eventually_compact_joint_type [CompactSpace N] [Nonempty N]
    [∀ i, ConnectedSpace (M i)] (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (n : N) (hSeq : ℕ → SmoothRiemannianMetric I N)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞) (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : N, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : N → M i) x v) (mfderiv I I (j i : N → M i) x w))
    (hconv : MetricCPConvergenceOn univ 0 hSeq g g) {e T : ℝ} (he : e < 1 / 5) :
    ∃ R : ℝ, T < R ∧ 0 < R ∧ ∀ η : ∀ i, M i → ℝ,
      (∀ᶠ i in atTop, ∀ y, |η i y - dist (j i n) y / R| < e) →
      ∀ᶠ i in atTop, (∀ ρ : ℝ, 1 / 5 ≤ ρ → {y | η i y ≤ ρ} = univ) ∧
        (∀ ρ : ℝ, 1 / 5 ≤ ρ → Metric.ball (j i n) (ρ * R) = univ) ∧
        ∃ d : Diffeomorph I I N (M i) ∞, ∀ x, d x = j i x := by
  have hdN (x y : N) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hNorm, ← IsRiemannianManifold.out (I := I)]
  have hdM (i : ℕ) (x y : M i) : riemannianEDistOf (gSeq i) x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist (gSeq i) (hSeqNorm i),
      ← IsRiemannianManifold.out (I := I)]
  obtain ⟨D₀, hD₀⟩ := (isCompact_univ (X := N)).isBounded.subset_closedBall n
  set D : ℝ := max D₀ 0 with hDdef
  have hD0 : 0 ≤ D := le_max_right _ _
  have hD : ∀ x, riemannianEDistOf g n x ≤ ENNReal.ofReal D := by
    intro x
    rw [hdN n x, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h := hD₀ (mem_univ x)
    rw [Metric.mem_closedBall, dist_comm] at h
    exact h.trans (le_max_left D₀ 0)
  obtain ⟨R, hTR, hR0, hsmall⟩ := exists_scale_two_mul_div_add_lt (D := D) (R₀ := T) he
  refine ⟨R, hTR, hR0, fun η hη => ?_⟩
  filter_upwards [hη, hconv.eventually_quadratic_bounds isCompact_univ (by norm_num : (0 : ℝ) < 3)]
    with i hηi hi
  have hη' : ∀ y, |η i y - (riemannianEDistOf (gSeq i) (j i n) y).toReal / R| < e := by
    intro y
    rw [hdM i (j i n) y, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    exact hηi y
  obtain ⟨hsub, d, hd⟩ := compact_alternative_sublevel_type (N := N) g (gSeq i) (j i) (hj i)
    (fun z v => by
      have h := (hi z (mem_univ z) v).2
      rw [hmetric i z v v] at h
      norm_num at h
      exact h)
    n hR0 hD0 hD hη' hsmall
  refine ⟨hsub, fun ρ hρ => ?_, d, hd⟩
  have he0 : 0 < e := (abs_nonneg _).trans_lt (hηi (j i n))
  have h2D : 2 * D < ρ * R := by
    have h1 : 2 * D / R < 1 / 5 := by linarith only [hsmall, he0]
    have h2 : 2 * D < 1 / 5 * R := (div_lt_iff₀ hR0).mp h1
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hρ hR0.le)
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, j i x = y := ⟨d.symm y, by rw [← hd, d.apply_symm_apply]⟩
  have hmap := Metric.Comparison.riemannianEDistOf_map_le_two_mul g (gSeq i) (j i) (hj i)
    (fun z v => by
      have h := (hi z (mem_univ z) v).2
      rw [hmetric i z v v] at h
      norm_num at h
      exact h)
    n x
  rw [hdM i (j i n) (j i x), hdN n x, edist_dist, edist_dist] at hmap
  have hle : dist (j i n) (j i x) ≤ 2 * D := by
    have h3 : ENNReal.ofReal (dist (j i n) (j i x)) ≤ ENNReal.ofReal (2 * D) := by
      calc ENNReal.ofReal (dist (j i n) (j i x)) ≤ 2 * ENNReal.ofReal (dist n x) := hmap
        _ = ENNReal.ofReal (2 * dist n x) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (2 * D) := by
          apply ENNReal.ofReal_le_ofReal
          have h := hD₀ (mem_univ x)
          rw [Metric.mem_closedBall, dist_comm] at h
          exact mul_le_mul_of_nonneg_left (h.trans (le_max_left D₀ 0))
            (by norm_num : (0 : ℝ) ≤ 2)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD0)).1 h3
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt hle h2D

end DifferentialGeometry.Geometry.Collapse
