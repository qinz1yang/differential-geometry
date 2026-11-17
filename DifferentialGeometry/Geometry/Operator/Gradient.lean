module

public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.OneJet
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.MetricComparison
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradientFun_metricInner_self_eq_zero_of_covariantDerivative_eq_zero
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hV : ∀ W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      (leviCivitaConnection g (fun y => V y) x) (W x) = 0) :
    gradientFun (I := I) g (fun y => g.inner y (V y) (V y)) x = 0 := by
  apply gradientFun_eq_zero_of_mfderiv_eq_zero
  ext z
  change mfderiv I 𝓘(ℝ, ℝ)
    (fun y => g.inner y (V y) (V y)) x z = 0
  obtain ⟨W, hW, _⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply
      (I := I) (leviCivitaConnection g) x z
  have hm := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnection_isMetricCompatible g) (x := x) (W x)
    (V.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (V.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  rw [hV W] at hm
  apply (NormedSpace.fromTangentSpace (g.inner x (V x) (V x))).injective
  simpa only [mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hW, map_zero, zero_apply, add_zero] using hm

theorem exists_pos_normGradSq_on_band
    [I.Boundaryless]
    (G : SmoothRiemannianMetric I M)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    {lo hi eta : ℝ} (hlohi : lo ≤ hi) (heta : 0 < eta)
    (hcpt : IsCompact {x | ρ x ≤ hi + eta})
    (hreg : ∀ x, lo ≤ ρ x → ρ x ≤ hi →
      mfderiv I 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ 2 * epsilon ≤ eta ∧
      ∀ x, lo - 2 * epsilon ≤ ρ x → ρ x ≤ hi + 2 * epsilon →
        0 < normGradSqFun (I := I) G ρ x := by
  let C : Set M :=
    {x | ρ x ≤ hi + eta} ∩ {x | normGradSqFun (I := I) G ρ x = 0}
  have hCc : IsCompact C :=
    hcpt.inter_right
      (isClosed_eq (normGradSqFun_continuous G hρ) continuous_const)
  have hK : IsCompact (ρ '' C) := hCc.image hρ.continuous
  have hdisj : Icc lo hi ⊆ (ρ '' C)ᶜ := by
    rintro s ⟨hs1, hs2⟩ ⟨y, ⟨_, hy0⟩, rfl⟩
    exact hreg y hs1 hs2 (normGradSqFun_eq_zero_iff.mp hy0)
  obtain ⟨delta, hdelta, hsub⟩ :=
    (isCompact_Icc (a := lo) (b := hi)).exists_cthickening_subset_open
      hK.isClosed.isOpen_compl hdisj
  refine ⟨min (eta / 2) (delta / 2),
    lt_min (by linarith) (by linarith),
    by linarith [min_le_left (eta / 2) (delta / 2)], ?_⟩
  intro x h1 h2
  have heta1 : min (eta / 2) (delta / 2) ≤ eta / 2 := min_le_left _ _
  have hdelta2 : min (eta / 2) (delta / 2) ≤ delta / 2 := min_le_right _ _
  rcases (normGradSqFun_nonneg G ρ x).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hxC : x ∈ C :=
      ⟨by change ρ x ≤ hi + eta; linarith, hzero.symm⟩
    have hmem : ρ x ∈ cthickening delta (Icc lo hi) := by
      apply mem_cthickening_of_dist_le (ρ x) (max lo (min (ρ x) hi)) delta (Icc lo hi)
        ⟨le_max_left _ _, max_le hlohi (min_le_right _ _)⟩
      rw [Real.dist_eq, abs_le]
      constructor
      · rcases le_total (ρ x) hi with h | h
        · rw [min_eq_left h]
          rcases le_total lo (ρ x) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_right h, max_eq_right hlohi]; linarith
      · rcases le_total (ρ x) hi with h | h
        · rw [min_eq_left h]
          rcases le_total lo (ρ x) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_right h, max_eq_right hlohi]; linarith
    exact hsub hmem ⟨x, hxC, rfl⟩

theorem normGradSq_close_of_metric_close (g g₀ : SmoothRiemannianMetric I M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ x (v : TangentSpace I x), |g.inner x v v - g₀.inner x v v| ≤ δ * g₀.inner x v v)
    (u : M → ℝ) (x : M) :
    |normGradSqFun (I := I) g u x - normGradSqFun (I := I) g₀ u x| ≤
      2 * δ * normGradSqFun (I := I) g₀ u x := by
  have hnn : ∀ (q : SmoothRiemannianMetric I M) (v : TangentSpace I x), 0 ≤ q.inner x v v := by
    intro q v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (q.pos x v hv).le
  have hup : ∀ v : TangentSpace I x, g.inner x v v ≤ (1 + δ) * g₀.inner x v v := by
    intro v; have := (abs_le.1 (hclose x v)).2; linarith
  have hdown : ∀ v : TangentSpace I x, g₀.inner x v v ≤ (1 + 2 * δ) * g.inner x v v := by
    intro v
    have := (abs_le.1 (hclose x v)).1
    have h0 := hnn g₀ v
    nlinarith only [this, h0, hδ0, hδ,
      mul_nonneg (mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)) h0]
  have h1 := inner_gradFun_le_of_metric_lower_bound (I := I) g g₀ u x (1 + δ) hup
  have h2 := inner_gradFun_le_of_metric_lower_bound (I := I) g₀ g u x (1 + 2 * δ) hdown
  simp only [normGradSqFun_def]
  have hG0 := hnn g₀ (gradFun (I := I) g₀ u x)
  have hG := hnn g (gradFun (I := I) g u x)
  rw [abs_le]
  constructor <;> nlinarith


end DifferentialGeometry.Geometry
