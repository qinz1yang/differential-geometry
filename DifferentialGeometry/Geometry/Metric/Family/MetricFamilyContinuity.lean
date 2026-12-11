module

public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity
public import DifferentialGeometry.Geometry.Metric.Scaling
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

def MetricSmoothUpTo (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ E), SmoothMetricFamilyUpTo b g J

def normalizedMetricFamily (G : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    SmoothRiemannianMetric I M :=
  if h : 0 < t then scaleMetric t⁻¹ (inv_pos.mpr h) (G t) else G t

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem SmoothMetricFamilyUpTo.normalized {d : ℕ}
    {b : Module.Basis (Fin d) ℝ E} {g : ℝ → SmoothRiemannianMetric I M}
    {a bnd : ℝ} (hg : SmoothMetricFamilyUpTo b g (Icc a bnd)) (ha : 0 < a) :
    SmoothMetricFamilyUpTo b (normalizedMetricFamily g) (Icc a bnd) := by
  intro p t ht
  obtain ⟨U, hU, hp, hUb, V, hV, htV, A, hA, hEq⟩ := hg p t ht
  have htpos : 0 < t := ha.trans_le ht.1
  refine ⟨U, hU, hp, hUb, V ∩ Ioi 0, hV.inter isOpen_Ioi, ⟨htV, htpos⟩,
    (fun z i j => z.1⁻¹ * A z i j), ?_, ?_⟩
  · intro i j
    have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => z.1⁻¹) ((V ∩ Ioi 0) ×ˢ U) := by
      have h1 : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) {0}ᶜ := contDiffOn_inv ℝ
      have h2 := h1.contMDiffOn.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I)
        (M := ℝ) (N := M)).contMDiffOn
        (s := (V ∩ Ioi 0) ×ˢ U) (t := {0}ᶜ)
        (fun z hz => ne_of_gt hz.1.2)
      exact h2
    exact hinv.mul ((hA i j).mono (prod_mono_left inter_subset_left))
  · intro s hs x hx i j
    have hspos : 0 < s := hs.1.2
    change s⁻¹ * A (s, x) i j =
      ((normalizedMetricFamily g s).inner x
        ((trivializationAt E (TangentSpace I) p).localFrame b i x))
        ((trivializationAt E (TangentSpace I) p).localFrame b j x)
    rw [hEq s ⟨hs.1.1, hs.2⟩ x hx i j]
    rw [normalizedMetricFamily, dite_eq_left hspos, scaleMetric_inner]

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence

theorem exists_metricDerivNorm_le_of_metricSmoothUpTo {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] (G : ℝ → SmoothRiemannianMetric I M) {a ε0 : ℝ}
    (ha : 0 < a) (hε0 : 0 < ε0)
    (hG : MetricSmoothUpTo G (Icc a (a + ε0))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε1 > 0, ε1 ≤ ε0 ∧ ∀ t, a < t → t ≤ a + ε1 → ∀ x k, k ≤ 2 →
      metricDerivNorm k (normalizedMetricFamily G t) (normalizedMetricFamily G a)
        (normalizedMetricFamily G a) x ≤ ε := by
  rcases hG with ⟨d, b, hG⟩
  have hNorm : SmoothMetricFamilyUpTo b (normalizedMetricFamily G) (Icc a (a + ε0)) :=
    hG.normalized (a := a) (bnd := a + ε0) ha
  have hcomp : IsCompact (univ : Set M) := isCompact_univ
  have hj (j : ℕ) : ∀ᶠ t in 𝓝[Icc a (a + ε0)] a, ∀ x ∈ (univ : Set M),
      metricDerivNorm j (normalizedMetricFamily G t) (normalizedMetricFamily G a)
        (normalizedMetricFamily G a) x < ε := by
    have he (x : M) :
        {q : ℝ × M | metricDerivNorm j (normalizedMetricFamily G q.1)
          (normalizedMetricFamily G a) (normalizedMetricFamily G a) q.2 < ε} ∈
          𝓝[Icc a (a + ε0)] a ×ˢ 𝓝 x := by
      have h := (DerivativeNorm.continuousOn_metricDerivNorm_of_smoothMetricFamily b hNorm
        (normalizedMetricFamily G a) (normalizedMetricFamily G a) j
        (a, x) ⟨⟨le_rfl, by linarith⟩, mem_univ x⟩).eventually_lt_const
        (by simpa only [DerivativeNorm.metricDerivNorm_self] using hε)
      simp only [nhdsWithin_prod_eq, nhdsWithin_univ] at h
      exact h
    have hprod : ∀ᶠ q in 𝓝[Icc a (a + ε0)] a ×ˢ 𝓝ˢ (univ : Set M),
        metricDerivNorm j (normalizedMetricFamily G q.1) (normalizedMetricFamily G a)
          (normalizedMetricFamily G a) q.2 < ε :=
      hcomp.mem_prod_nhdsSet_of_forall (fun x _ => he x)
    exact hprod.curry.mono (fun _ ht => ht.self_of_nhdsSet)
  have hall : ∀ᶠ t in 𝓝[Icc a (a + ε0)] a, ∀ j ∈ Finset.range 3, ∀ x ∈ (univ : Set M),
      metricDerivNorm j (normalizedMetricFamily G t) (normalizedMetricFamily G a)
        (normalizedMetricFamily G a) x < ε :=
    (Filter.eventually_all_finset _).mpr (fun j _ => hj j)
  rw [nhdsWithin_Icc_eq_nhdsGE (by linarith)] at hall
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hall
  refine ⟨min ((u - a) / 2) ε0, lt_min (by linarith [mem_Ioi.mp hu]) hε0,
    min_le_right _ _, ?_⟩
  intro t hat hta x j hj2
  have h1 : t ∈ Ico a u := ⟨hat.le, by
    have := min_le_left ((u - a) / 2) ε0
    linarith [mem_Ioi.mp hu]⟩
  exact (hsub h1 j (Finset.mem_range.mpr (by omega)) x (mem_univ x)).le

end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Metric

open Filter
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem ricciTensor_eq_zero_of_tendsto_ricciTensor
    {hSeq : Nat -> SmoothRiemannianMetric I M} {hInf : SmoothRiemannianMetric I M}
    (hric : forall (k : Nat) (x : M) (v w : TangentSpace I x),
      ricciTensor (I := I) (hSeq k) x v w = 0)
    (hconv : forall (x : M) (v w : TangentSpace I x),
      Tendsto (fun k : Nat => ricciTensor (I := I) (hSeq k) x v w) atTop
        (nhds (ricciTensor (I := I) hInf x v w))) :
    forall (x : M) (v w : TangentSpace I x), ricciTensor (I := I) hInf x v w = 0 := by
  intro x v w
  have hzero : Tendsto (fun k : Nat => ricciTensor (I := I) (hSeq k) x v w) atTop
      (nhds (0 : Real)) := by
    have hconst : (fun k : Nat => ricciTensor (I := I) (hSeq k) x v w) =
        fun _ : Nat => (0 : Real) := by
      funext k
      exact hric k x v w
    rw [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hconv x v w) hzero

omit [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem hasDerivWithinAt_ricciTensor_limit_of_locally_uniform_deriv
    (D : Analysis.TimeInterval.RealTimeInterval)
    (g : Nat -> Real -> SmoothRiemannianMetric I M) (gInf : Real -> SmoothRiemannianMetric I M)
    {x : M} (X Y : TangentSpace I x) {t0 : Real} (ht0 : t0 ∈ D.regular)
    {dInf : Real}
    (hfun : forall s : Real, s ∈ D.regular -> Tendsto (fun k : Nat => (g k s).inner x X Y)
      atTop (nhds ((gInf s).inner x X Y)))
    (hdiff : forall k : Nat, DifferentiableOn Real
      (fun s : Real => (g k s).inner x X Y) D.regular)
    (hderiv : TendstoLocallyUniformlyOn
      (fun k : Nat => deriv (fun s : Real => (g k s).inner x X Y)) (fun _ : Real => dInf)
      atTop D.regular)
    (hric : Tendsto (fun k : Nat => ricciTensor (I := I) (g k t0) x X Y) atTop
      (nhds (ricciTensor (I := I) (gInf t0) x X Y)))
    (heq : forall k : Nat, HasDerivWithinAt (fun s : Real => (g k s).inner x X Y)
      ((-2 : Real) * ricciTensor (I := I) (g k t0) x X Y) D.carrier t0) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x X Y)
      ((-2 : Real) * ricciTensor (I := I) (gInf t0) x X Y) D.carrier t0 := by
  have hlim : HasDerivAt (fun s : Real => (gInf s).inner x X Y) dInf t0 :=
    hasDerivAt_of_tendsto_locally_uniformly_on' D.regular_isOpen hderiv
      (Eventually.of_forall hdiff) hfun ht0
  have hpt : Tendsto (fun k : Nat => deriv (fun s : Real => (g k s).inner x X Y) t0) atTop
      (nhds dInf) := hderiv.tendsto_at ht0
  have hpt' : Tendsto (fun k : Nat => (-2 : Real) * ricciTensor (I := I) (g k t0) x X Y)
      atTop (nhds ((-2 : Real) * ricciTensor (I := I) (gInf t0) x X Y)) :=
    hric.const_mul (-2)
  have hderiv_eq : (fun k : Nat => deriv (fun s : Real => (g k s).inner x X Y) t0) =
      fun k : Nat => (-2 : Real) * ricciTensor (I := I) (g k t0) x X Y := by
    funext k
    exact ((heq k).hasDerivAt (D.regular_mem_nhds ht0)).deriv
  have hdInf : dInf = (-2 : Real) * ricciTensor (I := I) (gInf t0) x X Y :=
    tendsto_nhds_unique (hderiv_eq ▸ hpt) hpt'
  rw [hdInf] at hlim
  exact hlim.hasDerivWithinAt

omit [CompleteSpace E] [SigmaCompactSpace M] [IsManifold I 1 M] in
theorem hasDerivWithinAt_ricciTensor_limit_of_stationary_sequence
    (D : Analysis.TimeInterval.RealTimeInterval) {t0 : Real} (ht0 : t0 ∈ D.regular)
    (hSeq : Nat -> SmoothRiemannianMetric I M) (hInf : SmoothRiemannianMetric I M)
    {x : M} (X Y : TangentSpace I x)
    (hfun : Tendsto (fun k : Nat => (hSeq k).inner x X Y) atTop (nhds (hInf.inner x X Y)))
    (hricFlat : forall (k : Nat) (x : M) (v w : TangentSpace I x),
      ricciTensor (I := I) (hSeq k) x v w = 0)
    (hric : Tendsto (fun k : Nat => ricciTensor (I := I) (hSeq k) x X Y) atTop
      (nhds (ricciTensor (I := I) hInf x X Y))) :
    HasDerivWithinAt (fun _ : Real => hInf.inner x X Y)
      ((-2 : Real) * ricciTensor (I := I) hInf x X Y) D.carrier t0 := by
  have hderiv : TendstoLocallyUniformlyOn (fun (_ : Nat) (_ : Real) => (0 : Real))
      (fun (_ : Real) => (0 : Real)) atTop D.regular :=
    have hconst : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds (0 : Real)) :=
      tendsto_const_nhds
    (hconst.tendstoUniformlyOn_const D.regular).tendstoLocallyUniformlyOn
  refine hasDerivWithinAt_ricciTensor_limit_of_locally_uniform_deriv (I := I) D
    (fun (_ : Nat) (_ : Real) => hSeq _) (fun (_ : Real) => hInf) X Y ht0 (dInf := 0)
    (fun _ _ => hfun) (fun k => differentiableOn_const _) ?_ hric ?_
  · have hzero : (fun k : Nat => deriv (fun _ : Real => (hSeq k).inner x X Y)) =
        fun (_ : Nat) (_ : Real) => (0 : Real) := by
      funext k s
      exact (hasDerivAt_const s ((hSeq k).inner x X Y)).deriv
    rw [hzero]
    exact hderiv
  · intro k
    rw [hricFlat k x X Y, mul_zero]
    exact (hasDerivAt_const t0 ((hSeq k).inner x X Y)).hasDerivWithinAt

end DifferentialGeometry.Geometry.Metric
