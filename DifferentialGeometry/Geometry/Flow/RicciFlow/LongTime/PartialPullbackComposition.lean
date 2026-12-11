module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross

public section

section

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Geom

variable (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

theorem subset_partialImage
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source) :
    (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier) ⊆
      (partialImage Φ U hU : Set H.Carrier) := fun _ hy => hy

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
theorem contMDiffOn_partial
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ : H.Carrier → H.Carrier) U :=
  Φ.contMDiffOn_toFun.mono hU

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiffOn_comp_partial
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (f : H.Carrier → N)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier))) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f ∘ (Φ : H.Carrier → H.Carrier)) U :=
  hf.comp (contMDiffOn_partial H Φ U hU) (fun x hx => ⟨x, hx, rfl⟩)

omit [IsManifold (𝓡 3) ∞ N] in
theorem mfderiv_comp_partial
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (f : H.Carrier → N)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier)))
    (x : U) (v : TangentSpace (𝓡 3) (x : H.Carrier)) :
    mfderiv (𝓡 3) (𝓡 3) (f ∘ (Φ : H.Carrier → H.Carrier)) (x : H.Carrier) v =
      mfderiv (𝓡 3) (𝓡 3) f (Φ x)
        (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x v) := by
  have hf' : MDifferentiableAt (𝓡 3) (𝓡 3) f (Φ x) :=
    (hf.contMDiffAt ((partialImage Φ U hU).isOpen.mem_nhds ⟨x, x.2, rfl⟩)).mdifferentiableAt
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have he' : MDifferentiableAt (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x :=
    ((contMDiffOn_partial H Φ U hU).contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  exact mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (x : H.Carrier) hf' he' (v := v)

omit [IsManifold (𝓡 3) ∞ N] in
theorem mfderiv_inj_comp_partial
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (hΦ : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) y))
    (f : H.Carrier → N)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier)))
    (hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) :
    ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f ∘ (Φ : H.Carrier → H.Carrier)) y) := by
  intro y hy v w hvw
  have h1 := mfderiv_comp_partial H Φ U hU f hf ⟨y, hy⟩ v
  have h2 := mfderiv_comp_partial H Φ U hU f hf ⟨y, hy⟩ w
  exact hΦ y hy (hinj (Φ y) ⟨y, hy, rfl⟩ (h1.symm.trans (hvw.trans h2)))

theorem pullbackRestrict_self_eq_local
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ : H.Carrier → H.Carrier) U)
    (hinj : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) y)) :
    pullbackRestrict H (scaleMetric (I := 𝓡 3) 1 one_pos H.metric)
        (Φ : H.Carrier → H.Carrier) U he hinj =
      localPullbackMetric Φ U hU (partialImage Φ U hU) (subset_partialImage H Φ U hU)
        (H.metric.restrictOpen (partialImage Φ U hU)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullbackMetric_inner]
  simp only [pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner,
    scaleMetric_inner, one_mul, Geometry.Metric.Pullback.mfderiv_comp_val (Φ : H.Carrier → H.Carrier) U he x]
  rfl

theorem pullbackRestrict_comp_eq_local (g : SmoothRiemannianMetric (𝓡 3) N)
    (f : H.Carrier → N)
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (hΦ : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) y))
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier)))
    (hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) :
    pullbackRestrict H g (f ∘ (Φ : H.Carrier → H.Carrier)) U
        (contMDiffOn_comp_partial H Φ U hU f hf)
        (mfderiv_inj_comp_partial H Φ U hU hΦ f hf hinj) =
      localPullbackMetric Φ U hU (partialImage Φ U hU) (subset_partialImage H Φ U hU)
        (pullbackRestrict H g f (partialImage Φ U hU) hf hinj) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullbackMetric_inner]
  have hL := SmoothRiemannianMetric.pullbackOfImmersion_inner (I := 𝓡 3) g
    (fun z : U => (f ∘ (Φ : H.Carrier → H.Carrier)) z)
    (Geometry.Metric.Pullback.contMDiff_restrict (f ∘ (Φ : H.Carrier → H.Carrier)) U
      (contMDiffOn_comp_partial H Φ U hU f hf))
    (fun z => immersion_restrict_inj H (f ∘ (Φ : H.Carrier → H.Carrier)) U
      (contMDiffOn_comp_partial H Φ U hU f hf)
      (mfderiv_inj_comp_partial H Φ U hU hΦ f hf hinj) z) x v w
  have hR := SmoothRiemannianMetric.pullbackOfImmersion_inner (I := 𝓡 3) g
    (fun z : partialImage Φ U hU => f z) (Geometry.Metric.Pullback.contMDiff_restrict f _ hf)
    (fun z => immersion_restrict_inj H f (partialImage Φ U hU) hf hinj z)
    ⟨Φ x, x, x.2, rfl⟩ (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x v)
    (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x w)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [Geometry.Metric.Pullback.mfderiv_comp_val (f ∘ (Φ : H.Carrier → H.Carrier)) U
      (contMDiffOn_comp_partial H Φ U hU f hf) x v,
    Geometry.Metric.Pullback.mfderiv_comp_val (f ∘ (Φ : H.Carrier → H.Carrier)) U
      (contMDiffOn_comp_partial H Φ U hU f hf) x w]
  have e1 := Geometry.Metric.Pullback.mfderiv_comp_val f (partialImage Φ U hU) hf ⟨Φ x, x, x.2, rfl⟩
    (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x v)
  have e2 := Geometry.Metric.Pullback.mfderiv_comp_val f (partialImage Φ U hU) hf ⟨Φ x, x, x.2, rfl⟩
    (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) x w)
  exact congrArg₂ (fun a b => g.inner (f (Φ x)) a b)
    ((mfderiv_comp_partial H Φ U hU f hf x v).trans e1.symm)
    ((mfderiv_comp_partial H Φ U hU f hf x w).trans e2.symm)

end Geom

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ckErr_comp_bridge (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c) (f : H.Carrier → N)
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (hΦ : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) y))
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier)))
    (hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {δ ε : ℝ} {p : ℕ}
    (habs : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤ δ) →
      (∀ x : U, ∀ q : ℕ, q ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤ δ) →
      ∀ x : U, ∀ q : ℕ, q ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε)
    (hE : ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H H.metric 1 (Φ : H.Carrier → H.Carrier) q x ≤ δ)
    (hF : ∀ q : ℕ, q ≤ p → ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c f q y ≤ δ) :
    ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c (f ∘ (Φ : H.Carrier → H.Carrier)) q x ≤ ε := by
  intro q hq x hx
  have he := contMDiffOn_partial H Φ U hU
  have hFe := contMDiffOn_comp_partial H Φ U hU f hf
  have hinjFe := mfderiv_inj_comp_partial H Φ U hU hΦ f hf hinj
  have h1 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) r
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        (H.metric.restrictOpen U) (H.metric.restrictOpen U) y ≤ δ := by
    intro y r hr
    rw [← pullbackRestrict_self_eq_local H Φ U hU he hΦ,
      ← metricPullbackError_eq_metricDerivNorm H H.metric 1 one_pos (Φ : H.Carrier → H.Carrier) U he hΦ
        r y]
    exact hE r hr y y.2
  have h2 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) r
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU)
          (pullbackRestrict H (scaleMetric (I := 𝓡 3) c hc g') f (partialImage Φ U hU)
            hf hinj))
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        y ≤ δ := by
    intro y r hr
    rw [metricDerivNorm_localPullback Φ U hU (partialImage Φ U hU)
      (subset_partialImage H Φ U hU) _ _ _ r y,
      ← metricPullbackError_eq_metricDerivNorm H g' c hc f (partialImage Φ U hU) hf hinj r
        ⟨Φ y, y, y.2, rfl⟩]
    exact hF r hr (Φ y) ⟨y, y.2, rfl⟩
  have key := habs _ _ _ h1 h2 ⟨x, hx⟩ q hq
  rw [metricPullbackError_eq_metricDerivNorm H g' c hc (f ∘ (Φ : H.Carrier → H.Carrier)) U hFe hinjFe q
      ⟨x, hx⟩,
    pullbackRestrict_comp_eq_local H (scaleMetric (I := 𝓡 3) c hc g') f Φ U hU hΦ hf hinj]
  exact key

end DifferentialGeometry.RicciFlow.LongTime
