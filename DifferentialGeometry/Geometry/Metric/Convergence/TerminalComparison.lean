module

public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.OfMetricDerivNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Locality
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import Mathlib.Order.CompletePartialOrder

public section

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Convergence


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold I 1 M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

theorem eventually_metricComparisonOn_of_tendsto_metricDerivNorm_of_isometryOn_compact
    {Ω : TopologicalSpace.Opens M} {h : ℝ → SmoothRiemannianMetric I M}
    {gbar : SmoothRiemannianMetric I Ω} {gplus : SmoothRiemannianMetric I N}
    {J : PartialDiffeomorph I I M N ∞} {U : TopologicalSpace.Opens M}
    {K : Set M} {s : ℝ} {k : ℕ}
    (hK : IsCompact K) (hUK : (U : Set M) ⊆ K) (hKΩ : K ⊆ Ω) (hKJ : K ⊆ J.source)
    (hiso : ∀ (x : M) (hx : x ∈ Ω), x ∈ K → ∀ v w : TangentSpace I x,
      gplus.inner (J x) (mfderiv I I J x v) (mfderiv I I J x w) =
        gbar.inner ⟨x, hx⟩ v w)
    (hconv : ∀ j : ℕ, j ≤ k → ∀ ε : ℝ, 0 < ε → ∃ d < s, ∀ t ∈ Ioo d s,
      ∀ y : Ω, y ∈ Subtype.val ⁻¹' K →
        metricDerivNorm (I := I) j ((h t).restrictOpen Ω) gbar gbar y < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] s,
      Nonempty (Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := I) (U : Set M) (min δ (1 / 2)) k
        (J : M → N) (h t) gplus) := by
  classical
  have : SigmaCompactSpace Ω :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I Ω.isOpen)
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨η, hη, hη1, hηdim, hηbud⟩ :=
    Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := E) k hδ'0
  let K' : Set Ω := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' K))
    rw [image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hKΩ hx⟩, rfl⟩)]
    exact hK
  have hconvη : ∀ᶠ t in 𝓝[<] s, ∀ j : Fin (k + 1), ∀ y ∈ K',
      metricDerivNorm j ((h t).restrictOpen Ω) gbar gbar y < η := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨d, hd, hb⟩ := hconv j (Nat.le_of_lt_succ j.2) η hη
    filter_upwards [Ioo_mem_nhdsLT hd] with t ht
    exact hb t ht
  obtain ⟨G, hG⟩ := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.exists_smooth_riemannian_metric_eq_pullback_on_compact (I := I) J
    hK hKJ gplus (h s)
  filter_upwards [hconvη] with t ht
  have hderiv : ∀ j : ℕ, j ≤ k → ∀ x ∈ (U : Set M),
      metricDerivNorm j G (h t) (h t) x ≤ min δ (1 / 2) := by
    intro j hj x hx
    have hxΩ : x ∈ Ω := hKΩ (hUK hx)
    let uu : Set Ω := Subtype.val ⁻¹' (U : Set M)
    have hu : IsOpen uu := U.isOpen.preimage continuous_subtype_val
    have hxu : (⟨x, hxΩ⟩ : Ω) ∈ uu := hx
    have href := Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le (I := I) hu gbar
      ((h t).restrictOpen Ω) gbar k hη.le hη1.le hηdim hηbud
      (fun y _ q _ => by rw [DerivativeNorm.metricDerivNorm_self]; exact hη.le)
      (fun y hy q hq => (ht ⟨q, Nat.lt_succ_of_le hq⟩ y (hUK hy)).le) ⟨x, hxΩ⟩ hxu j hj
    have hloc : metricDerivNorm j (G.restrictOpen Ω)
        ((h t).restrictOpen Ω) ((h t).restrictOpen Ω) ⟨x, hxΩ⟩ =
        metricDerivNorm j gbar ((h t).restrictOpen Ω) ((h t).restrictOpen Ω) ⟨x, hxΩ⟩ := by
      apply DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq
      filter_upwards [hu.mem_nhds hxu] with y hy v w
      change G.inner y.val v w = gbar.inner y v w
      rw [hG y.val (hUK hy) v w]
      exact hiso y.val y.property (hUK hy) v w
    rw [← DerivativeNorm.Restriction.metricDerivNorm_restrictOpen G (h t) (h t) Ω j ⟨x, hxΩ⟩, hloc]
    exact href
  have happly : ∀ x ∈ (U : Set M), ∀ v : Fin 2 → TangentSpace I x,
      Connection.MetricCompatibility.Tensor.metricTensorField (I := I) G x v = gplus.inner (J x)
        (mfderiv I I J x (v 0)) (mfderiv I I J x (v 1)) := by
    intro x hx v
    rw [Connection.MetricCompatibility.Tensor.metricTensorField_apply]
    exact hG x (hUK hx) (v 0) (v 1)
  exact ⟨Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn.ofMetricDerivNorm (K := (U : Set M)) (p := k)
    (F := (J : M → N)) G (h t) gplus hδ'0 hδ'1
    (J.contMDiffOn_toFun.mono (hUK.trans hKJ)) happly hderiv⟩


end DifferentialGeometry.Geometry.Metric.Convergence
