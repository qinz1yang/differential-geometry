module

public import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Bundle.VectorField.Pushforward
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.LieDerivative

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem hasDerivAt_pullbackMetric_eq_lieDerivMetric
    (J : Set Real) (hJopen : IsOpen J)
    (gbar : SmoothRiemannianMetric I M)
    (Phi : Real → M ≃ₘ⟮I, I⟯ M)
    (V : Real → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hPhiDeriv : ∀ t ∈ J, ∀ x : M,
      HasMFDerivAt 𝓘(Real, Real) I (fun s : Real => (Phi s : M → M) x) t
        ((1 : Real →L[Real] Real).smulRight
          (mfderiv I I (Phi t : M → M) x (V t x))))
    (hPhiJoint : ContMDiffOn (𝓘(Real, Real).prod I) I ∞
      (fun q : Real × M => (Phi q.1 : M → M) q.2) (J ×ˢ Set.univ))
    {t : Real} (ht : t ∈ J) (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun s : Real =>
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi s)).inner x v w)
      (lieDerivMetric (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t))
        (V t) x v w) t := by
  classical
  obtain ⟨a, b, htab, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hJopen.mem_nhds ht)
  let PhiShift : Real → M ≃ₘ⟮I, I⟯ M := fun r => Phi (a + r)
  let Y : Real → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun r =>
    ⟨DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Phi (a + r)) (V (a + r)),
      DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (Phi (a + r)) (V (a + r)).contMDiff⟩
  have htime : ∀ r ∈ Ioo (0 : Real) (b - a), a + r ∈ J := by
    intro r hr
    apply hab
    constructor <;> linarith [hr.1, hr.2]
  have hPhiOde : ∀ z : M, ∀ r ∈ Ioo (0 : Real) (b - a),
      HasMFDerivWithinAt 𝓘(Real, Real) I
        (fun s : Real => (PhiShift s : M → M) z) (Ici (0 : Real)) r
        ((1 : Real →L[Real] Real).smulRight (Y r (PhiShift r z))) := by
    intro z r hr
    have hraw := hPhiDeriv (a + r) (htime r hr) z
    have htrans : HasDerivAt (fun s : Real => a + s) 1 r :=
      (hasDerivAt_id r).const_add a
    have hcomp := hraw.comp r htrans.hasFDerivAt.hasMFDerivAt
    have hder :
        ((1 : Real →L[Real] Real).smulRight
            (mfderiv I I (Phi (a + r) : M → M) z (V (a + r) z))) ∘SL
          ContinuousLinearMap.toSpanSingleton Real 1 =
        (1 : Real →L[Real] Real).smulRight (Y r (PhiShift r z)) := by
      apply ContinuousLinearMap.ext
      intro q
      rw [show Y r (PhiShift r z) =
          mfderiv I I (Phi (a + r) : M → M) z (V (a + r) z) by
        exact DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) (Phi (a + r)) (V (a + r)) z]
      change (q * 1) •
          mfderiv I I (Phi (a + r) : M → M) z (V (a + r) z) =
        q • mfderiv I I (Phi (a + r) : M → M) z (V (a + r) z)
      rw [mul_one]
    have hcomp' := hcomp.congr_mfderiv hder
    have hfun : (fun s : Real => (PhiShift s : M → M) z) =
        (fun s : Real => (Phi s : M → M) z) ∘ (fun s : Real => a + s) := by
      funext s
      rfl
    rw [hfun]
    exact hcomp'.hasMFDerivWithinAt
  have hPhiShiftJoint : ContMDiffOn (𝓘(Real, Real).prod I) I ∞
      (fun q : Real × M => (PhiShift q.1 : M → M) q.2)
      (Ioo (0 : Real) (b - a) ×ˢ (Set.univ : Set M)) := by
    intro q hq
    have hmem : (a + q.1, q.2) ∈ J ×ˢ (Set.univ : Set M) :=
      ⟨htime q.1 hq.1, Set.mem_univ _⟩
    have hbase : ContMDiffAt (𝓘(Real, Real).prod I) I ∞
        (fun p : Real × M => (Phi p.1 : M → M) p.2) (a + q.1, q.2) :=
      (hPhiJoint _ hmem).contMDiffAt
        ((hJopen.prod isOpen_univ).mem_nhds hmem)
    have hpair : ContMDiffAt (𝓘(Real, Real).prod I)
        (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (a + p.1, p.2)) q :=
      (contMDiffAt_const.add contMDiffAt_fst).prodMk contMDiffAt_snd
    have hcomp := hbase.comp q hpair
    exact hcomp.contMDiffWithinAt
  have hr : t - a ∈ Ioo (0 : Real) (b - a) := by
    constructor <;> linarith [htab.1, htab.2]
  have hslot := DifferentialGeometry.Geometry.Metric.LieDerivative.flow_metric_pairing_hasDerivWithinAt (I := I) gbar Y (b - a) PhiShift
    hPhiOde hPhiShiftJoint (t - a) hr x v w
  have hslotAt := hslot.hasDerivAt (Ici_mem_nhds hr.1)
  have hback := hslotAt.comp t ((hasDerivAt_id t).sub_const a)
  have htimeEq : a + (t - a) = t := by ring
  have hnat :=
    Metric.lie_derivative_metric_pullback_natural_under_diffeomorphism_pointwise
      (I := I) gbar (Phi t) (V t) (V t).contMDiff
      (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (Phi t) (V t).contMDiff) x v w
  have hvalue :
      lieDerivMetric (I := I) gbar (Y (t - a)) (PhiShift (t - a) x)
          (mfderiv I I (PhiShift (t - a) : M → M) x v)
          (mfderiv I I (PhiShift (t - a) : M → M) x w) * 1 =
        lieDerivMetric (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t))
          (V t) x v w := by
    rw [mul_one]
    rw [show PhiShift (t - a) = Phi t by
      simp only [PhiShift, htimeEq]]
    have hY : Y (t - a) =
        ⟨DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Phi t) (V t),
          DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_contMDiff (Phi t) (V t).contMDiff⟩ := by
      apply ContMDiffSection.coe_inj
      simp only [Y, htimeEq]
    rw [hY]
    have hV :
        ({ toFun := (V t : ∀ y : M, TangentSpace I y)
           contMDiff_toFun := (V t).contMDiff } :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = V t :=
      ContMDiffSection.coe_inj rfl
    rw [hV] at hnat
    exact hnat.symm
  have hback' := hback.congr_deriv hvalue
  have hfun :
      ((fun r : Real =>
        gbar.inner (PhiShift r x)
          (mfderiv I I (PhiShift r : M → M) x v)
          (mfderiv I I (PhiShift r : M → M) x w)) ∘
          (fun s : Real => id s - a)) =
        (fun s : Real =>
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi s)).inner x v w) := by
    funext s
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    simp only [Function.comp_apply, id_eq, PhiShift]
    rw [show a + (s - a) = s by ring]
    rfl
  rw [hfun] at hback'
  exact hback'

end DifferentialGeometry.Geometry.Metric
