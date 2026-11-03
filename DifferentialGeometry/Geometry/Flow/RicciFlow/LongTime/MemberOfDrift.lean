module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Riemannian.Covering
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem member_of_drift (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T3Space N] (G : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : TopologicalSpace.Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U : Set H.Carrier))
    (hinj : Set.InjOn f (U : Set H.Carrier)) {δ : ℝ} (hδ : δ < 1)
    (hlow : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 - δ) * H.metric.inner p w w ≤
        G.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w))
    {R L A : ℝ} (hL : 0 < L)
    (hRU : riemannianClosedBallOf H.metric H.basepoint R ⊆ (U : Set H.Carrier))
    (hAL : A < L * Real.sqrt (1 - δ)) {y : N}
    (hy : ∃ q ∈ riemannianBallOf H.metric H.basepoint (R - L),
      riemannianEDistOf G (f q) y < ENNReal.ofReal A) :
    y ∈ f '' riemannianBallOf H.metric H.basepoint R := by
  obtain ⟨q, hq, hd⟩ := hy
  let : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  let : RegularSpace H.Carrier := inferInstance
  have hsq : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hc : A / Real.sqrt (1 - δ) < L := by
    rw [div_lt_iff₀ hsq]
    linarith
  set R' : ℝ := (A / Real.sqrt (1 - δ) + (R - L) + R) / 2 with hR'
  have hR1 : A / Real.sqrt (1 - δ) + (R - L) < R' := by rw [hR']; linarith
  have hR2 : R' < R := by rw [hR']; linarith
  have hRU' : riemannianClosedBallOf H.metric H.basepoint R' ⊆ (U : Set H.Carrier) :=
    (riemannianClosedBallOf_mono H.metric H.basepoint hR2.le).trans hRU
  have hcompact : IsCompact (riemannianClosedBallOf H.metric H.basepoint R') :=
    DifferentialGeometry.isCompact_riemannianClosedBallOf H.complete H.basepoint R'
  have hcover := DifferentialGeometry.Geometry.Riemannian.ball_subset_image_of_lower_metric_bound
    H.metric G f U.isOpen hf hinj rfl hδ hcompact hRU' hlow hq hR1
  obtain ⟨x, hx, rfl⟩ := hcover hd
  refine ⟨x, ?_, rfl⟩
  have hRL : 0 < R - L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq)
  have hR0 : 0 < R := by linarith
  exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr hR2)

end DifferentialGeometry.RicciFlow.LongTime
