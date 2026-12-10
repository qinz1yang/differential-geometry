module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricCompare
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RicciNormDefect
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedGeom
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakBootstrap

public section
section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem sectional_seed (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1)) {s η a : ℝ}
    (hs : 0 < s) (hη : η ≤ 1) (q : (K.stage j).Carrier)
    (hdef : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, DefectAt K j q V η s) (ha : 0 < a)
    (ha2 : 189 * a ^ 2 ≤ 1) :
    SectionalBoundedBelowAt (scaleMetric s⁻¹ (inv_pos.mpr hs) (K.stageMetric j s)) q
      (-(a ^ 2)⁻¹) := by
  rw [SectionalBoundedBelowAt.scaleMetric_iff (inv_pos.mpr hs)]
  have hrm := sqrt_normSq_riemann_le_of_ricci_defect (K.stageMetric j s) q hs hη hdef
  have hC : 189 / s ≤ (a ^ 2)⁻¹ * s⁻¹ := by
    have ha2' : 189 ≤ (a ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity), ← one_div, le_div_iff₀ (by norm_num)]
      linarith
    calc 189 / s = 189 * s⁻¹ := div_eq_mul_inv _ _
      _ ≤ (a ^ 2)⁻¹ * s⁻¹ := mul_le_mul_of_nonneg_right ha2' (inv_nonneg.mpr hs.le)
  have := sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le (K.stageMetric j s) q (C := (a ^ 2)⁻¹ * s⁻¹)
    (hrm.trans hC)
  convert this using 1
  ring

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hreg (H : FiniteVolumeHyperbolicModel.{u}) (K : EventData.ObservedHistory.{u})
    (j0 : Fin (K.eventCount + 1)) (J : H.Carrier → (K.stage j0).Carrier) {R η t a₀ v T' : ℝ}
    (hR : 0 < R) (hη1 : η ≤ 1) (ht0 : 0 < t) (h2t : 2 * t ≤ K.horizon)
    (hj0 : actS K t = j0) (ha₀ : 0 < a₀) (ha₀R : a₀ ≤ R / 8) (ha₀1 : 189 * a₀ ^ 2 ≤ 1)
    (hv : ENNReal.ofReal (v * a₀ ^ 3) ≤
      ENNReal.ofReal (1 / 8) * DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (a₀ / 2))
    (hJ : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J (riemannianBallOf H.metric H.basepoint (2 * R)))
    (hJinj : Set.InjOn J (riemannianBallOf H.metric H.basepoint (2 * R)))
    (hck : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (K.stageMetric j0 t) t⁻¹ J 0 p < 1 / 2)
    (hTt : T' ≤ t)
    (hK : ∀ s' : ℝ, T' ≤ s' → ∀ hs' : 0 < s', s' ≤ K.horizon → K.time (actS K s') < s' →
      ∀ p' : (K.stage (actS K s')).Carrier,
        (∀ q ∈ riemannianBallOf
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') (K.stageMetric (actS K s') s')) p' a₀,
          SectionalBoundedBelowAt
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') (K.stageMetric (actS K s') s')) q
            (-(a₀ ^ 2)⁻¹)) →
        ENNReal.ofReal (v * a₀ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s'⁻¹ (inv_pos.mpr hs') (K.stageMetric (actS K s') s')) p' a₀ →
        ∀ q ∈ riemannianBallOf
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') (K.stageMetric (actS K s') s')) p' (4 * R),
          ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
            |2 * s' * ricciTensor (K.stageMetric (actS K s') s') q V V +
                (K.stageMetric (actS K s') s').inner q V V| ≤
              (η / 2) * (K.stageMetric (actS K s') s').inner q V V) :
    ∀ s ∈ Icc t (2 * t), K.time (actS K s) < s →
      (∀ r ∈ Icc t s,
        WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) η r) →
      WeakAt K j0 J (riemannianBallOf H.metric H.basepoint (2 * R)) (η / 2) s := by
  intro s hs hreg hW
  have hBopen : IsOpen (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R)
  have hs0 : 0 < s := ht0.trans_le hs.1
  have hsh : s ≤ K.horizon := hs.2.trans h2t
  have hnon : (riemannianBallOf H.metric H.basepoint (2 * R)).Nonempty := by
    refine ⟨H.basepoint, ?_⟩
    change riemannianEDistOf H.metric H.basepoint H.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos two_pos hR)
  have hWs := hW s ⟨hs.1, le_rfl⟩
  obtain ⟨hle, φ, hφ, hφall⟩ := exists_lift_of_surv H K j0 J
    ⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ hJ hnon hWs.1
  have hcmp := metric_compare H K j0 J ht0 hs.1 hs.2 hsh hη1 hj0 (last := actS K s) rfl hle
    hBopen (fun r hr => (hW r hr).2) φ hφ (fun p hp => (hφall p hp).1) hck
  let f : H.Carrier → (K.stage (actS K s)).Carrier := fun p => (φ p).val
  let gb := scaleMetric s⁻¹ (inv_pos.mpr hs0) (K.stageMetric (actS K s) s)
  have hdf : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R), ∀ w : TangentSpace (𝓡 3) p,
      mfderiv (𝓡 3) (𝓡 3) f p w = mfderiv (𝓡 3) (𝓡 3) φ p w := by
    intro p hp w
    have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ p :=
      (hφ.contMDiffAt (hBopen.mem_nhds hp)).mdifferentiableAt (by decide)
    have hval := (hasMFDerivAt_subtype_val (I := 𝓡 3) (K.backwardSurvivorDomain j0 (actS K s) hle)
      (φ p)).mdifferentiableAt
    have hc : mfderiv (𝓡 3) (𝓡 3) f p =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : K.backwardSurvivorDomain j0 (actS K s) hle → _)
          (φ p)).comp (mfderiv (𝓡 3) (𝓡 3) φ p) := mfderiv_comp p hval hφd
    rw [hc]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
    rfl
  have hgb : ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R), ∀ w : TangentSpace (𝓡 3) p,
      gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) =
        s⁻¹ * (K.stageMetric (actS K s) s).inner (φ p).val
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ p w) := by
    intro p hp w
    rw [hdf p hp w]
    exact scaleMetric_inner _ _ _ _ _ _
  have hlow : ∀ p ∈ ((⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ :
      TopologicalSpace.Opens H.Carrier) : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 / 4 : ℝ) * H.metric.inner p w w ≤
        gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) := by
    intro p hp w
    rw [hgb p hp w]
    exact (hcmp p hp w).1
  have hup : ∀ p ∈ ((⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ :
      TopologicalSpace.Opens H.Carrier) : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
        3 * H.metric.inner p w w := by
    intro p hp w
    rw [hgb p hp w]
    exact (hcmp p hp w).2
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    contMDiff_subtype_val.comp_contMDiffOn hφ
  have hinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint (2 * R)) := by
    intro p hp q hq hpq
    have h1 : φ p = φ q := Subtype.ext hpq
    exact hJinj hp hq (by rw [← (hφall p hp).1, ← (hφall q hq).1, h1])
  obtain ⟨hcov, hvol, hlip⟩ := seed_geom H gb f
    ⟨riemannianBallOf H.metric H.basepoint (2 * R), hBopen⟩ hf hinj hlow hup ha₀ ha₀R subset_rfl
  have hsect : ∀ q ∈ riemannianBallOf gb (f H.basepoint) a₀,
      SectionalBoundedBelowAt gb q (-(a₀ ^ 2)⁻¹) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hcov hq
    exact sectional_seed K (actS K s) hs0 hη1 (f p)
      (fun V => hWs.2 hle p hp (φ p).val (hφall p hp).2 V) ha₀ ha₀1
  have hK3 := hK s (hTt.trans hs.1) hs0 hsh hreg (f H.basepoint) hsect (hv.trans hvol)
  refine ⟨⟨hle, fun x hx => ⟨_, (hφall x hx).2⟩⟩, ?_⟩
  intro h' x hx z hz V
  have hzf : z = f x := tracked_unique K h' J x hz (hφall x hx).2
  subst hzf
  exact hK3 (f x) (hlip x hx) V

end DifferentialGeometry.RicciFlow.LongTime
