import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Connection.CovariantDerivative.Continuity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a b : Real)
    (alpha : Real → M) (Y W : ∀ s, TangentSpace I (alpha s))
    {Ω : Set Real} (hΩ : IsOpen Ω) (hseg : uIcc a b ⊆ Ω)
    (hY : ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (Y s) : TangentBundle I M)) Ω)
    (hW : ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (W s) : TangentBundle I M)) Ω)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume a b := by
  classical
  have halpha : ContMDiffOn (modelWithCornersSelf Real Real) I 2 alpha Ω := by
    intro t ht
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (hY t ht)).1
  let K := uIcc a b
  let P := {s : Real // s ∈ K}
  let tau : P → Real := fun z ↦ T - (z : Real) ^ 2
  let base : P → M := fun z ↦ alpha z
  let A : (z : P) → TangentSpace I (base z) := fun z ↦
    lVelocity (I := I) alpha z
  let DY : (z : P) → TangentSpace I (base z) := fun z ↦
    covDerivAlong (I := I) (S.base.metric (tau z)) alpha Y z
  let DW : (z : P) → TangentSpace I (base z) := fun z ↦
    covDerivAlong (I := I) (S.base.metric (tau z)) alpha W z
  have hz : Continuous (fun z : P ↦ (z : Real)) := continuous_subtype_val
  have htau : Continuous tau := by
    have hconst : Continuous (fun _ : P ↦ T) := continuous_const
    have hpow : Continuous (fun z : P ↦ (z : Real) ^ 2) := hz.pow 2
    with_unfolding_all exact hconst.sub hpow
  have hbase : Continuous base := by
    have h := (halpha.continuousOn.mono hseg).domRestrict
    with_unfolding_all exact h
  have hYsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (base z) (Y z) : TangentBundle I M)) := by
    have h := (hY.continuousOn.mono hseg).domRestrict
    with_unfolding_all exact h
  have hWsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (base z) (W z) : TangentBundle I M)) := by
    have h := (hW.continuousOn.mono hseg).domRestrict
    with_unfolding_all exact h
  have hAsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (base z) (A z) : TangentBundle I M)) := by
    have htangent := halpha.contMDiffOn_tangentMapWithin
      (m := 0) (by norm_num) hΩ.uniqueMDiffOn
    have hone : ContMDiff (modelWithCornersSelf Real Real)
        (modelWithCornersSelf Real Real).tangent 0
        (fun s : Real ↦ (⟨s, 1⟩ : TangentBundle
          (modelWithCornersSelf Real Real) Real)) := by
      rw [contMDiff_vectorSpace_iff_contDiff]
      exact contDiff_const
    have hcomp : ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 0
        (fun s : Real ↦ tangentMapWithin (modelWithCornersSelf Real Real) I
          alpha Ω (⟨s, 1⟩ : TangentBundle
            (modelWithCornersSelf Real Real) Real)) Ω :=
      htangent.comp hone.contMDiffOn (fun _ hs ↦ hs)
    have hvel : ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 0
        (fun s : Real ↦
          (TotalSpace.mk' E (alpha s) (lVelocity (I := I) alpha s) :
            TangentBundle I M)) Ω := by
      refine hcomp.congr ?_
      intro s hs
      have hwithin : mfderivWithin (modelWithCornersSelf Real Real) I
          alpha Ω s = mfderiv (modelWithCornersSelf Real Real) I alpha s :=
        mfderivWithin_of_isOpen hΩ hs
      simp only [tangentMapWithin, lVelocity, hwithin]
      rfl
    have h := (hvel.continuousOn.mono hseg).domRestrict
    with_unfolding_all exact h
  have hDYsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (base z) (DY z) : TangentBundle I M)) := by
    have h := DifferentialGeometry.Geometry.Connection.continuousOn_covDerivAlong_of_contMDiff
      (I := I) (M := M) (D := D) (g := S.family.metric)
      hS.smoothMetric
      (τ := fun s : Real => T - s ^ 2) (α := alpha) (Y := Y)
      (K := K) (Ω := Ω)
      (continuous_const.sub (continuous_id.pow 2)).continuousOn
      (fun s hs => hreg s (by simpa only [K] using hs))
      hΩ hseg halpha hY
    have h' := h.domRestrict
    with_unfolding_all exact h'
  have hDWsec : Continuous (fun z : P ↦
      (TotalSpace.mk' E (base z) (DW z) : TangentBundle I M)) := by
    have h := DifferentialGeometry.Geometry.Connection.continuousOn_covDerivAlong_of_contMDiff
      (I := I) (M := M) (D := D) (g := S.family.metric)
      hS.smoothMetric
      (τ := fun s : Real => T - s ^ 2) (α := alpha) (Y := W)
      (K := K) (Ω := Ω)
      (continuous_const.sub (continuous_id.pow 2)).continuousOn
      (fun s hs => hreg s (by simpa only [K] using hs))
      hΩ hseg halpha hW
    have h' := h.domRestrict
    with_unfolding_all exact h'
  have hInner : Continuous (fun z : P ↦
      (S.base.metric (tau z)).inner (base z) (DY z) (DW z)) := by
    have h := hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := P) htau
      (fun z ↦ D.regular_subset (hreg z (by simpa only [K] using z.2))) hbase
      (v := fun i z ↦ vec2 (DY z) (DW z) i) (by
        intro i
        fin_cases i
        · with_unfolding_all
            simpa [vec2] using hDYsec
        · with_unfolding_all
            simpa [vec2] using hDWsec)
    refine h.congr (fun z ↦ ?_)
    rw [Tensor0SBundle.metricTensorField_apply]
    simp [SolutionOn.family_metric, vec2]
  have hRm : Continuous (fun z : P ↦
      S.base.rm04 (tau z) (base z) (vec4 (Y z) (A z) (A z) (W z))) := by
    apply hS.rm04Cont.eval_continuous (P := P) htau
      (fun z ↦ D.regular_subset (hreg z (by simpa only [K] using z.2))) hbase
    intro i
    fin_cases i
    · with_unfolding_all
        simpa [vec4] using hYsec
    · with_unfolding_all
        simpa [vec4] using hAsec
    · with_unfolding_all
        simpa [vec4] using hAsec
    · with_unfolding_all
        simpa [vec4] using hWsec
  have hHess : Continuous (fun z : P ↦
      hessianSec (I := I) (S.base.connection (tau z))
        (metricCov_smooth (I := I) (S.base.metric (tau z)))
        (S.scalar (tau z)) (scalarSmoothOfSolution (I := I) S (tau z)) (base z)
        (vec2 (Y z) (W z))) := by
    apply (scalarHess_cont (I := I) S hS).eval_continuous
      (P := P) htau (fun z ↦ hreg z (by simpa only [K] using z.2)) hbase
    intro i
    fin_cases i
    · with_unfolding_all
        simpa [vec2] using hYsec
    · with_unfolding_all
        simpa [vec2] using hWsec
  have hRic1 : Continuous (fun z : P ↦
      totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (base z)
        (vec3 (A z) (Y z) (W z))) := by
    apply (nablaRicci_cont (I := I) S hS).eval_continuous
      (P := P) htau (fun z ↦ hreg z (by simpa only [K] using z.2)) hbase
    intro i
    fin_cases i
    · with_unfolding_all
        simpa [vec3] using hAsec
    · with_unfolding_all
        simpa [vec3] using hYsec
    · with_unfolding_all
        simpa [vec3] using hWsec
  have hRic2 : Continuous (fun z : P ↦
      totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (base z)
        (vec3 (Y z) (A z) (W z))) := by
    apply (nablaRicci_cont (I := I) S hS).eval_continuous
      (P := P) htau (fun z ↦ hreg z (by simpa only [K] using z.2)) hbase
    intro i
    fin_cases i
    · with_unfolding_all
        simpa [vec3] using hYsec
    · with_unfolding_all
        simpa [vec3] using hAsec
    · with_unfolding_all
        simpa [vec3] using hWsec
  have hRic3 : Continuous (fun z : P ↦
      totalNabla0SFun (𝕜 := Real) (I := I) 2
        (S.base.connection (tau z)) (S.ricci (tau z)) (base z)
        (vec3 (W z) (A z) (Y z))) := by
    apply (nablaRicci_cont (I := I) S hS).eval_continuous
      (P := P) htau (fun z ↦ hreg z (by simpa only [K] using z.2)) hbase
    intro i
    fin_cases i
    · with_unfolding_all
        simpa [vec3] using hWsec
    · with_unfolding_all
        simpa [vec3] using hAsec
    · with_unfolding_all
        simpa [vec3] using hYsec
  have hhalf : Continuous (fun _ : P ↦ (1 / 2 : Real)) := continuous_const
  have hsq : Continuous (fun z : P ↦ (z : Real) ^ 2) := hz.pow 2
  have hall := ((hhalf.mul (hInner.sub hRm)).add (hsq.mul hHess)).add
    (hz.mul ((hRic1.sub hRic2).sub hRic3))
  have hcont : ContinuousOn (lRegularizedIndexIntegrand S T alpha Y W) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hall.congr (fun z ↦ ?_)
    change _ = lRegularizedIndexIntegrand S T alpha Y W (z : Real)
    rfl
  exact hcont.intervalIntegrable

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a b : Real)
    (alpha : Real → M) (Y W : ∀ s, TangentSpace I (alpha s))
    (hY : ContMDiff (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (Y s) : TangentBundle I M)))
    (hW : ContMDiff (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (W s) : TangentBundle I M)))
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    IntervalIntegrable (lRegularizedIndexIntegrand S T alpha Y W)
      MeasureTheory.volume a b :=
  intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn S hS T a b alpha Y W isOpen_univ
    (Set.subset_univ (uIcc a b)) hY.contMDiffOn hW.contMDiffOn hreg

end DifferentialGeometry.RicciFlow.Perelman
