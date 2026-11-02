import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.LocalExtension
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity
import DifferentialGeometry.Geometry.Metric.Scaling
import Mathlib.Tactic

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
open DifferentialGeometry.CheegerGromovCompactness

theorem exists_metricDerivNorm_le_of_metricSmoothUpTo {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
      have h := (continuousOn_metricDerivNorm_of_smoothMetricFamily b hNorm
        (normalizedMetricFamily G a) (normalizedMetricFamily G a) j
        (a, x) ⟨⟨le_rfl, by linarith⟩, mem_univ x⟩).eventually_lt_const
        (by simpa only [metricDerivNorm_self] using hε)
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
