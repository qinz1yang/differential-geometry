import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation
import DifferentialGeometry.Geometry.Exponential.FiniteMetric
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.NormalBall
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Completeness

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Riemannian
open Bundle.ContMDiffRiemannianMetric
open DifferentialGeometry.Analysis.Calculus

theorem abs_mvfderiv_add_inner_le_of_lipschitz_infDist
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    {r : ℕ∞} (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) {F : M → ℝ} {x : M} (hx : x ∉ Y)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, |(F y - Metric.infDist y Y) - (F x - Metric.infDist x Y)| ≤ L * dist y x)
    {v : TangentSpace I x} (hv : v ∈ finiteMinimizingDirectionsTo g Y x)
    (w : TangentSpace I x) :
    |mvfderiv I F x w + g.inner x v w| ≤ L * Real.sqrt (g.inner x w w) := by
  have hYne : Y.Nonempty := ⟨_, hv.2⟩
  have hdpos : 0 < Metric.infDist x Y := (hY.notMem_iff_infDist_pos hYne).1 hx
  have hdom : g.geodesicFlowDomain = univ := geodesicFlowDomain_eq_univ g hr hnorm
  have hone : ∀ w : TangentSpace I x,
      mvfderiv I F x w + g.inner x v w ≤ L * Real.sqrt (g.inner x w w) := by
    intro w
    set wE : E := w with hwE
    set γ : ℝ → M := fun t => g.expMap (⟨x, t • wE⟩ : TangentBundle I M) with hγdef
    have hγ0 : γ 0 = x := by
      simp only [hγdef, zero_smul]
      exact g.expMap_zero (one_le_two.trans hr) x
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • wE) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight wE) := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const wE).hasFDerivAt
      simp only [one_smul] at h
      exact h.hasMFDerivAt
    have hexp : HasMFDerivAt 𝓘(ℝ, E) I (fun v : E => g.expMap (⟨x, v⟩ : TangentBundle I M))
        ((0 : ℝ) • wE) (ContinuousLinearMap.id ℝ E) := by
      rw [zero_smul]
      exact g.hasMFDerivAt_expMap_zero (one_le_two.trans hr) x
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight wE) := by
      have h := hexp.comp 0 hlin
      erw [ContinuousLinearMap.id_comp] at h
      exact h
    have hderiv : HasDerivAt (fun t => F (γ t)) (mvfderiv I F x w) 0 := by
      have hFx : MDifferentiableAt I 𝓘(ℝ, ℝ) F (γ 0) := by rwa [hγ0]
      have hone : realTangentOne (0 : ℝ) = 1 := by
        apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).injective
        rw [fromTangentSpace_realTangentOne]
        rfl
      have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (realTangentOne 0) : E) = (w : E) := by
        rw [hγ.mfderiv, hone]
        change (1 : ℝ) • wE = (w : E)
        rw [one_smul, hwE]
      have h := hasDerivAt_comp_mfderiv_along I F γ 0 (by rwa [hγ0]) hγ.mdifferentiableAt
      change HasDerivAt (fun t => F (γ t)) (mvfderiv I F (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 (realTangentOne 0))) 0 at h
      rw [hvel, hγ0] at h
      exact h
    have hdist : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (γ t) x ≤ t * Real.sqrt (g.inner x w w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hd := dist_expMap_le g (one_le_two.trans hr) hnorm x (t • w)
        (fun s hs => by rw [hdom]; exact mem_univ _)
      have hsm : g.inner x (t • w) (t • w) = t ^ 2 * g.inner x w w := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hsm, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht.le]
        at hd
      calc dist (γ t) x = dist x (g.expMap (⟨x, t • w⟩ : TangentBundle I M)) := by
            rw [hγdef]; exact dist_comm _ _
        _ ≤ t * Real.sqrt (g.inner x w w) := hd
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε4 : 0 < ε / 4 := by positivity
    have hup := eventually_infDist_sub_le_finite_of_eq (g := g) (r := r) hr hnorm hY hYne
      hγ0 hγ hx hv (c := -g.inner x v w + ε / 4) (by linarith)
    have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖F (γ t) - F (γ 0) - t • mvfderiv I F x w‖ ≤ ε / 4 * ‖t‖ := by
      have h := (hasDerivAt_iff_isLittleO.mp hderiv).def hε4
      filter_upwards [nhdsWithin_le_nhds h] with t ht
      simpa using ht
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
        Metric.infDist (γ t) Y - Metric.infDist x Y ≤ t * (-g.inner x v w + ε / 4) ∧
        ‖F (γ t) - F (γ 0) - t • mvfderiv I F x w‖ ≤ ε / 4 * ‖t‖ ∧
        dist (γ t) x ≤ t * Real.sqrt (g.inner x w w) := by
      filter_upwards [hup, hlo, hdist, self_mem_nhdsWithin] with t h1 h2 h3 h4
      exact ⟨h4, h1, h2, h3⟩
    obtain ⟨t, htpos, hup_t, hlo_t, hdist_t⟩ := hev.exists
    have ht0 : 0 < t := htpos
    have hlip_t := (abs_le.mp (hlip (γ t))).2
    have hd_t : Metric.infDist (γ t) Y - Metric.infDist x Y ≤
        t * (-g.inner x v w + ε / 4) := hup_t
    have hcomb : F (γ t) - F x ≤
        t * (L * Real.sqrt (g.inner x w w) + (-g.inner x v w + ε / 4)) := by
      have hdistL : L * dist (γ t) x ≤ L * (t * Real.sqrt (g.inner x w w)) :=
        mul_le_mul_of_nonneg_left hdist_t hL
      have hsplit : F (γ t) - F x =
          ((F (γ t) - Metric.infDist (γ t) Y) - (F x - Metric.infDist x Y)) +
            (Metric.infDist (γ t) Y - Metric.infDist x Y) := by ring
      rw [hsplit]
      nlinarith
    have hlo_t' : -(ε / 4 * t) ≤ F (γ t) - F x - t * mvfderiv I F x w := by
      have h := (abs_le.mp hlo_t).1
      rw [Real.norm_eq_abs, abs_of_pos ht0] at h
      simpa only [hγ0, smul_eq_mul] using h
    have hkey : t * (mvfderiv I F x w + g.inner x v w - L * Real.sqrt (g.inner x w w)) ≤
        t * (ε / 2) := by
      nlinarith
    have hkey' := le_of_mul_le_mul_left hkey ht0
    linarith
  have h1 := hone w
  have h2 := hone (-w)
  rw [map_neg, map_neg, show g.inner x (-w) (-w) = g.inner x w w from by simp] at h2
  rw [abs_le]
  constructor <;> linarith

end DifferentialGeometry.Geometry.Comparison
