module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Basic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop

@[expose] public section

section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem transDens_eq_rigid
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {v : TangentSpace I x}
    (hv : v ∈ Domain.SegmentDom (I := I) g hEnorm x) (hvne : v ≠ 0)
    (w : Fin (Module.finrank ℝ E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (w i) (w j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner x v (w i) = 0)
    (q : ℝ) (hq : 0 ≤ q) (hd : 0 < Module.finrank ℝ E - 1)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (heq : Gram.curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm x v)
        (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x v (w i)) 1 =
      HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner x v v)) (Module.finrank ℝ E - 1) 1) :
    let γ := intrinsicGeodesic (I := I) g hEnorm x v
    let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x v (w i)
    let d := Module.finrank ℝ E - 1
    let ℓ := Real.sqrt (g.inner x v v)
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity (q * ℓ) d t = 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ricciTensor (I := I) g (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = -((d : ℝ) * (q * ℓ) ^ 2) ∧
        curveShape (I := I) g γ V t =
          (curveMean (I := I) g γ V t / (d : ℝ)) •
            (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  let γ := intrinsicGeodesic (I := I) g hEnorm x v
  let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm x v (w i)
  let d := Module.finrank ℝ E - 1
  let ℓ := Real.sqrt (g.inner x v v)
  let R := fun t => Gram.curveDensity (I := I) g γ V t / HyperbolicModel.hyperbolicDensity (q * ℓ) d t
  change (∀ t ∈ Set.Ioo (0 : ℝ) 1, R t = 1) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, _
  have hℓ : 0 < ℓ := Real.sqrt_pos.2 (g.pos x v hvne)
  have hqℓ : 0 ≤ q * ℓ := mul_nonneg hq hℓ.le
  have hno : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm x ((t • v : TangentSpace I x) : E) :=
    fun t ht => segmentDom_not_conj (I := I) g hEnorm x hv ht
  have hanti : AntitoneOn R (Set.Ioo (0 : ℝ) 1) := by
    simpa only [R, γ, V, d, ℓ] using intrinsicRatioOfFrame (I := I) g hEnorm x v q 1
      hq hd (g.pos x v hvne) w hON hperp hno hRic
  have hlim₀ : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [R, γ, V, d, ℓ] using poleLimit (I := I) g hEnorm x v q hq w hON
  have hden₁ : 0 < HyperbolicModel.hyperbolicDensity (q * ℓ) d 1 := hyperbolicDensity_pos hqℓ (by norm_num)
  have hR₁ : R 1 = 1 := by
    simp only [R, γ, V, d, ℓ]
    rw [heq, div_self hden₁.ne']
  have hwLI : LinearIndependent ℝ w := linIndep_of_ortho (E := E) (I := I) (M := M) g x w hON
  have hLI : ∀ t ∈ Set.Ioo (0 : ℝ) 1, LinearIndependent ℝ fun i => V i t := by
    intro t ht
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I
      (fun z : E => expMapIntrinsic (I := I) g hEnorm x (show TangentSpace I x from z))
      (t • (v : E))
    have hLinj : Function.Injective L := by
      unfold ConjugatePoint.IsConjVec at hno
      exact Classical.not_not.mp (hno t ht)
    have hscaled : LinearIndependent ℝ fun i => t • w i := by
      have hscaled' := hwLI.units_smul (fun _ => Units.mk0 t ht.1.ne')
      change LinearIndependent ℝ (fun i => t • w i) at hscaled'
      exact hscaled'
    have hmapped := hscaled.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hLinj)
    have he : (fun i => V i t) = fun i => L (t • (w i : E)) := by
      funext i
      with_unfolding_all exact
        (Exponential.Variation.intrinsic_jacobi_at (I := I) g hEnorm x (v : E) (w i : E) t)
    rwa [he]
  have hfcont : ContinuousOn
      (fun t : ℝ => Gram.curveDensity (I := I) g γ V t) (Set.Ioc (0 : ℝ) 1) := by
    intro t ht
    exact (curveDensity_jacobiFrame_continuousAt (I := I) g hEnorm x v w t).continuousWithinAt
  have hgcont : ContinuousOn
      (fun t : ℝ => HyperbolicModel.hyperbolicDensity (q * ℓ) d t) (Set.Ioc (0 : ℝ) 1) :=
    (hyperbolicDen_continuous (q * ℓ) d).continuousOn
  have hposdens : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < Gram.curveDensity (I := I) g γ V t ∧ 0 < HyperbolicModel.hyperbolicDensity (q * ℓ) d t := by
    intro t ht
    exact ⟨curveDensity_pos (I := I) g γ V t (hLI t ht),
      hyperbolicDensity_pos hqℓ ht.1⟩
  have hdiv_one : Gram.curveDensity (I := I) g γ V 1 =
      HyperbolicModel.hyperbolicDensity (q * ℓ) d 1 :=
    (div_eq_one_iff_eq hden₁.ne').mp (by simpa [R, γ, V, d, ℓ] using hR₁)
  have hratio : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R t = 1 := by
    have h := eq_of_ratio_antitone_of_tendsto_one
      (f := fun t : ℝ => Gram.curveDensity (I := I) g γ V t)
      (g := fun t : ℝ => HyperbolicModel.hyperbolicDensity (q * ℓ) d t)
      hfcont hgcont hposdens (by simpa [R, γ, V, d, ℓ] using hanti)
      (by simpa [R, γ, V, d, ℓ] using hlim₀) hdiv_one hden₁
    intro t ht
    exact (div_eq_one_iff_eq (ne_of_gt (hposdens t ht).2)).mpr (h t ht)
  refine ⟨hratio, ?_⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := Exponential.isGeodesic_contMDiff (I := I) g
    (intrinsicGeodesic_isGeodesic (I := I) g hEnorm x v)
    (intrinsicGeodesic_continuous (I := I) g hEnorm x v)
  have hspeed (t : ℝ) : g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = ℓ ^ 2 := by
    calc
      _ = g.inner x v v := by
        with_unfolding_all exact
          Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm x v t
      _ = ℓ ^ 2 := (Real.sq_sqrt (g.pos x v hvne).le).symm
  have hVdiff (t : ℝ) (i : Fin d) :=
    (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm x v (w i) t).1
  have hDVdiff (t : ℝ) (i : Fin d) :=
    (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm x v (w i) t).2
  have hVperp (t : ℝ) (ht : t ≠ 0) (i : Fin d) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    simpa only [γ, V] using intrinsicJacobi_perp_ne (I := I) g hEnorm x v (w i) ht (hperp i)
  have hDVperp (t : ℝ) (ht : t ≠ 0) (i : Fin d) :
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    simpa only [γ, V] using Exponential.Variation.intrinsicJacobi_dperp (I := I) g hEnorm x v (w i) ht (hperp i)
  have hJ (t : ℝ) (i : Fin d) : IsJacobiAt (I := I) g γ (V i) t := by
    with_unfolding_all exact
      (Exponential.Variation.intrinsic_jacobi (I := I) g hEnorm x (v : E) (w i : E) t)
  have hW : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    exact wronskian_eq_zero (I := I) (by norm_num) g γ (V i) (V j) hγ
      (fun s _ => hVdiff s i) (fun s _ => hVdiff s j)
      (fun s _ => hDVdiff s i) (fun s _ => hDVdiff s j)
      (fun s _ => hJ s i) (fun s _ => hJ s j) (by simp [V]) (by simp [V])
      t ⟨ht.1.le, ht.2.le⟩
  have hmean : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      curveMean (I := I) g γ V t = HyperbolicModel.hyperbolicMeanCurv (q * ℓ) d t := by
    intro t ht
    have hder := hasDerivAt_denRatio (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ V (q * ℓ) t d hqℓ ht.1 (hγ.contMDiffAt.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      (hVdiff t) (curveGram_det_pos (I := I) g γ V t (hLI t ht)) (hW t ht)
    have hlocal : R =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hratio s hs
    have hz := hder.unique ((hasDerivAt_const (x := t) (c := (1 : ℝ))).congr_of_eventuallyEq hlocal)
    change R t * (curveMean (I := I) g γ V t - HyperbolicModel.hyperbolicMeanCurv (q * ℓ) d t) = 0 at hz
    rw [hratio t ht, one_mul] at hz
    exact sub_eq_zero.mp hz
  intro t ht
  obtain ⟨e, heON, heperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
    (curveVelocity (I := I) γ t) (by rw [hspeed t]; positivity)
  have hm := DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati.mean_riccati_le
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V t q ℓ (curveVelocity (I := I) γ t) rfl (Fintype.card_fin d) hd hℓ
    (hspeed t) (hVperp t ht.1.ne') (hDVperp t ht.1.ne')
    (hγ.contMDiffAt.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
    (hVdiff t) (hDVdiff t) (hLI t ht)
    (hW t ht) (hJ t) e heON heperp hRic
  have hlocal : (curveMean (I := I) g γ V) =ᶠ[𝓝 t] HyperbolicModel.hyperbolicMeanCurv (q * ℓ) d := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hmean s hs
  have heqDer := hm.1.unique
    ((hasDerivAt_hyperbolicMean hqℓ ht.1 hd).congr_of_eventuallyEq hlocal)
  rw [← hmean t ht] at heqDer
  exact (DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati.mean_riccati_eq_iff
    (I := I) g γ V t q ℓ
    (curveVelocity (I := I) γ t) rfl (Fintype.card_fin d) hd hℓ (hspeed t)
    (hVperp t ht.1.ne') (hDVperp t ht.1.ne') (hLI t ht) (hW t ht)
    e heON heperp hRic).mp heqDer

end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar
end
end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

local instance instMeasurableSpaceRigidity : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem expJacobian_lt_of_ricci
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {v : TangentSpace I x}
    (hv : v ∈ Domain.SegmentDom (I := I) g hEnorm x) (hvne : v ≠ 0)
    (q : ℝ) (hq : 0 ≤ q) (hd : 0 < Module.finrank ℝ E - 1)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ricciTensor (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm x v t)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm x v) t)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm x v) t) ≠
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (q * Real.sqrt (g.inner x v v)) ^ 2)) :
    expJacobianDensity (I := I) g hEnorm x (v : E) <
      normalChartDensity (I := I) g x 0 *
        HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner x v v)) (Module.finrank ℝ E - 1) 1 := by
  refine lt_of_le_of_ne
    (expJacobianDensity_le (I := I) g hEnorm x hv hvne q hq hd hRic) ?_
  intro heq
  obtain ⟨w, hON, hperp'⟩ :=
    Variation.PerpendicularFrame.exists_perp_pos (I := I) g x v (g.pos x v hvne)
  have hperp : ∀ i, g.inner x v (w i) = 0 := by
    intro i
    rw [← g.symm x (w i) v]
    exact hperp' i
  have hncd : 0 < normalChartDensity (I := I) g x 0 := by
    simpa only [normalChartDensity] using
      Analysis.Integration.Measure.Parametric.paramDensity_pos (I := I) g (expMapDiffeo (I := I) g x)
        (zero_mem_expMapDiffeo_source (I := I) g x)
  exact hne ((transDens_eq_rigid (I := I) g hEnorm x hv hvne w hON hperp
    q hq hd hRic (mul_left_cancel₀ hncd.ne'
      ((expJacobianDensity_eq_ncd0_mul_transverse (I := I) g hEnorm x hvne w hON hperp).symm.trans
        heq))).2 t ht).1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem segmentBall_vol_lt
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (y : M) ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hRicPos : ∀ (y : M) (u : TangentSpace I y), u ≠ 0 →
      0 < ricciTensor (I := I) g y u u) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal R}
      < (∫⁻ θ : Metric.sphere (0 : E) 1,
          ENNReal.ofReal (normalChartDensity (I := I) g x 0 *
            (Real.sqrt (g.inner x θ.1 θ.1) ^ (Module.finrank ℝ E))⁻¹)
          ∂(modelHaar (E := E)).toSphere)
        * ENNReal.ofReal (hyperbolicRadialVolume 0 (Module.finrank ℝ E - 1) R) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let : Measure.IsAddHaarMeasure (modelHaar (E := E)) :=
    isAddHaarMeasure_basis_addHaar
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
  have hRic : RicciBoundedBelow (I := I) g 0 := by
    intro y u
    by_cases hu : u = 0
    · subst u
      simp
    · simpa only [zero_mul] using (hRicPos y u hu).le
  let K : Set E :=
    {v : E | (show TangentSpace I x from v) ∈ Domain.SegmentDom (I := I) g hEnorm x} ∩
      closedGBall (I := I) g x R
  let F : E → ℝ := fun v => normalChartDensity (I := I) g x 0 *
    HyperbolicModel.hyperbolicDensity (0 * Real.sqrt (g.inner x (show TangentSpace I x from v)
      (show TangentSpace I x from v))) (Module.finrank ℝ E - 1) 1
  have hV := segmentBall_vol_le_int (I := I) g hEnorm x R
  have hncd : 0 < normalChartDensity (I := I) g x 0 := by
    simpa only [normalChartDensity] using
      Analysis.Integration.Measure.Parametric.paramDensity_pos (I := I) g (expMapDiffeo (I := I) g x)
        (zero_mem_expMapDiffeo_source (I := I) g x)
  have hpoint : ∀ v : E, v ∈ K → v ≠ 0 →
      expJacobianDensity (I := I) g hEnorm x v < F v := by
    intro v hv hvne
    let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x
      (show TangentSpace I x from v)
    have hvel : curveVelocity (I := I) γ (1 / 2 : ℝ) ≠ 0 := by
      simpa only [γ, curveVelocity] using
        Exponential.intrinsicGeo_velocity_ne (I := I) g hEnorm x (show TangentSpace I x from v) hvne (1 / 2 : ℝ)
    exact expJacobian_lt_of_ricci (I := I) g hEnorm x hv.1 hvne 0 (by positivity) hd
      (by simpa using hRic) (t := 1 / 2) (by norm_num)
      (by simpa [γ] using (hRicPos (γ (1 / 2 : ℝ))
        (curveVelocity (I := I) γ (1 / 2 : ℝ)) hvel).ne')
  have hFapply (v : E) : F v = normalChartDensity (I := I) g x 0 := by
    simp [F, HyperbolicModel.hyperbolicDensity, HyperbolicModel.hyperbolicSn]
  have hFpos (v : E) : 0 < F v := by
    rw [hFapply v]
    exact hncd
  have hKcomp : IsCompact K := by
    have hclosed : IsClosed {v : E | (show TangentSpace I x from v) ∈
        Domain.SegmentDom (I := I) g hEnorm x} := by
      with_unfolding_all exact
        (Domain.isClosed_segmentDom (I := I) g hEnorm x).preimage continuous_id
    exact (isCompact_closedGBall (I := I) g x R).of_isClosed_subset
      (hclosed.inter (isClosed_closedGBall (I := I) g x R))
      (Set.inter_subset_right : K ⊆ closedGBall (I := I) g x R)
  have hKmeas : MeasurableSet K := hKcomp.measurableSet
  obtain ⟨ρ, hρ, hradial⟩ := Exponential.riemannianEDist_expMapIntrinsic_eq_norm_of_small (I := I) g hEnorm x
  let δ : ℝ := min ρ R / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min hρ hR) (by norm_num)
  have hδρ : δ < ρ := by
    dsimp only [δ]
    exact lt_of_lt_of_le (div_lt_self (lt_min hρ hR) (by norm_num)) (min_le_left ρ R)
  have hδR : δ < R := by
    dsimp only [δ]
    exact lt_of_lt_of_le (div_lt_self (lt_min hρ hR) (by norm_num)) (min_le_right ρ R)
  have hsmall : Domain.gBall (I := I) g x δ ⊆ K := by
    intro v hv
    change Real.sqrt (g.inner x v v) < δ at hv
    let r : ℝ := Real.sqrt (g.inner x v v)
    have hvr : r < δ := hv
    have hvseg : (show TangentSpace I x from v) ∈ Domain.SegmentDom (I := I) g hEnorm x := by
      rw [Domain.mem_segmentDom, hradial (hvr.trans hδρ),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg (g.inner x v v))]
    refine ⟨hvseg, ?_⟩
    change r ≤ R
    exact (hvr.trans hδR).le
  have hsmall_ne : (Domain.gBall (I := I) g x δ).Nonempty := by
    refine ⟨0, ?_⟩
    change Real.sqrt (g.inner x (0 : E) 0) < δ
    simpa using hδ
  have hsmall_ne0 : (modelHaar (E := E)) (Domain.gBall (I := I) g x δ) ≠ 0 :=
    (isAddHaarMeasure_basis_addHaar
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)).toIsOpenPosMeasure.open_pos _
        (Domain.isOpen_gBall (I := I) g x δ) hsmall_ne
  have hsmall_pos : 0 < (modelHaar (E := E)) (Domain.gBall (I := I) g x δ) :=
    hsmall_ne0.bot_lt
  have hKne : (modelHaar (E := E)) K ≠ 0 :=
    (hsmall_pos.trans_le (measure_mono hsmall)).ne'
  have hFconst : (fun v : E => ENNReal.ofReal (F v)) =
      fun _ : E => ENNReal.ofReal (normalChartDensity (I := I) g x 0) := by
    funext v
    rw [hFapply v]
  have hGmeas : Measurable (fun v : E => ENNReal.ofReal (F v)) := by
    rw [hFconst]
    exact measurable_const
  have hmono : (∫⁻ v in K,
      ENNReal.ofReal (expJacobianDensity (I := I) g hEnorm x v) ∂(modelHaar (E := E)))
      ≤ ∫⁻ v in K, ENNReal.ofReal (F v) ∂(modelHaar (E := E)) := by
    apply setLIntegral_mono_ae' hKmeas
    filter_upwards [Measure.ae_ne (modelHaar (E := E)) (0 : E)] with v hvne hvK
    exact ENNReal.ofReal_le_ofReal (hpoint v hvK hvne).le
  have hFfin : (∫⁻ v in K, ENNReal.ofReal (F v) ∂(modelHaar (E := E))) < ⊤ := by
    rw [hFconst, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKcomp.measure_lt_top
  have hfin := (hmono.trans_lt hFfin).ne
  have hstrict : (∫⁻ v in K,
      ENNReal.ofReal (expJacobianDensity (I := I) g hEnorm x v) ∂(modelHaar (E := E)))
      < ∫⁻ v in K, ENNReal.ofReal (F v) ∂(modelHaar (E := E)) := by
    apply setLIntegral_strict_mono hKmeas hKne hGmeas hfin
    filter_upwards [Measure.ae_ne (modelHaar (E := E)) (0 : E)] with v hvne hvK
    exact (ENNReal.ofReal_lt_ofReal_iff (hFpos v)).2 (hpoint v hvK hvne)
  have hmodel := gBall_model_int (I := I) g x 0 R (by positivity) hR
  exact lt_of_le_of_lt hV
    (lt_of_lt_of_le hstrict
      ((lintegral_mono_set (Set.inter_subset_right : K ⊆ closedGBall (I := I) g x R)).trans_eq hmodel))

end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar
