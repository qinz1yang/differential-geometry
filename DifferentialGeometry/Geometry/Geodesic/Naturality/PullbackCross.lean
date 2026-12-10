module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackCross

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Geodesic.Naturality




open _root_.Bundle Filter Manifold Set
open scoped _root_.Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  [NeZero (Module.finrank ℝ F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem geoEq_of_covVelocity_C2
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma t)
    (hzero :
      covDerivAlong (I := I) g gamma
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I gamma s :
          ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)) t = 0) :
    Equation.HasGeodesicEquationAt (I := I) g gamma t  := by
  exact Derivative.hasGeodesicEquationAt_of_covDerivAlong_velocity_eq_zero_of_contMDiffAt_two
    (I := I) g gamma t hgamma hzero
omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geoEq_mapCrossAt
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ gamma t)
    (hgeo : Equation.HasGeodesicEquationAt (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma t) :
    Equation.HasGeodesicEquationAt (I := J) g (fun s => Phi (gamma s)) t := by
  let delta : ℝ → N := fun s => Phi (gamma s)
  have hdelta : ContMDiffAt 𝓘(ℝ, ℝ) J ∞ delta t :=
    Phi.contMDiff.contMDiffAt.comp t hgamma
  let V : ∀ s, TangentSpace I (gamma s) :=
    fun s => (mfderiv 𝓘(ℝ, ℝ) I gamma s :
      ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)
  let W : ∀ s, TangentSpace J (delta s) :=
    fun s => mfderiv I J (Phi : M → N) (gamma s) (V s)
  have hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) gamma V t) t := by
    simpa [V] using Derivative.differentiableAt_chartRepAt_curveVelocity (I := I) (γ := gamma) (t := t)
      (hgamma.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hsourceZero : covDerivAlong (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      gamma V t = 0 := by
    exact Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      gamma t
      (hgamma.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hgeo
  have hnat := Naturality.covAlong_natCrossAt
    (I := I) (J := J) g Phi gamma V t hgamma hVdiff
  have htargetZero : covDerivAlong (I := J) g delta W t = 0 := by
    rw [← hnat, hsourceZero, map_zero]
  have hgamma2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma t :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hgammaEv : ∀ᶠ s in nhds t,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hgamma2
  have hWvel : W =ᶠ[nhds t] fun s =>
      (mfderiv 𝓘(ℝ, ℝ) J delta s : ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ) := by
    filter_upwards [hgammaEv] with s hs
    have hPhi : MDifferentiableAt I J (Phi : M → N) (gamma s) :=
      Phi.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hgammaAt : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma s :=
      hs.mdifferentiableAt (by decide)
    have hcomp := mfderiv_comp_apply
      (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
      (g := (Phi : M → N)) (f := gamma) (x := s)
      hPhi hgammaAt (1 : ℝ)
    simpa [W, V, delta, Function.comp_def,
      tangentSpaceModelContinuousLinearEquiv_apply] using
      congrArg
        (tangentSpaceModelContinuousLinearEquiv (I := J) (Phi (gamma s))) hcomp.symm
  have hrep : chartRepAt (I := J) delta W t =ᶠ[nhds t]
      chartRepAt (I := J) delta
        (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
          ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t := by
    filter_upwards [hWvel] with s hs
    rw [chartRepAt_apply, chartRepAt_apply, hs]
  have hcovEq : covDerivAlong (I := J) g delta W t =
      covDerivAlong (I := J) g delta
        (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
          ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t := by
    rw [covDerivAlong_def, covDerivAlong_def,
      chartCovDerivAlong_def, chartCovDerivAlong_def,
      hrep.deriv_eq, hrep.eq_of_nhds]
  have htargetVelocityZero : covDerivAlong (I := J) g delta
      (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
        ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t = 0 := by
    rw [← hcovEq]
    exact htargetZero
  exact geoEq_of_covVelocity_C2 (I := J) g delta t
    (hdelta.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) htargetVelocityZero

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geoEq_of_mapCrossAt
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ gamma t)
    (hgeo : Equation.HasGeodesicEquationAt (I := J) g
      (fun s => Phi (gamma s)) t) :
    Equation.HasGeodesicEquationAt (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma t := by
  let delta : ℝ → N := fun s => Phi (gamma s)
  have hdelta : ContMDiffAt 𝓘(ℝ, ℝ) J ∞ delta t :=
    Phi.contMDiff.contMDiffAt.comp t hgamma
  let V : ∀ s, TangentSpace I (gamma s) :=
    fun s => (mfderiv 𝓘(ℝ, ℝ) I gamma s :
      ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)
  let W : ∀ s, TangentSpace J (delta s) :=
    fun s => mfderiv I J (Phi : M → N) (gamma s) (V s)
  have hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) gamma V t) t := by
    simpa [V] using Derivative.differentiableAt_chartRepAt_curveVelocity (I := I) (γ := gamma) (t := t)
      (hgamma.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hnat := Naturality.covAlong_natCrossAt
    (I := I) (J := J) g Phi gamma V t hgamma hVdiff
  have hgamma2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma t :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hgammaEv : ∀ᶠ s in nhds t,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hgamma2
  have hWvel : W =ᶠ[nhds t] fun s =>
      (mfderiv 𝓘(ℝ, ℝ) J delta s :
        ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ) := by
    filter_upwards [hgammaEv] with s hs
    have hPhi : MDifferentiableAt I J (Phi : M → N) (gamma s) :=
      Phi.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hgammaAt : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma s :=
      hs.mdifferentiableAt (by decide)
    have hcomp := mfderiv_comp_apply
      (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
      (g := (Phi : M → N)) (f := gamma) (x := s)
      hPhi hgammaAt (1 : ℝ)
    simpa [W, V, delta, Function.comp_def,
      tangentSpaceModelContinuousLinearEquiv_apply] using
      congrArg
        (tangentSpaceModelContinuousLinearEquiv (I := J) (Phi (gamma s))) hcomp.symm
  have hrep : chartRepAt (I := J) delta W t =ᶠ[nhds t]
      chartRepAt (I := J) delta
        (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
          ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t := by
    filter_upwards [hWvel] with s hs
    rw [chartRepAt_apply, chartRepAt_apply, hs]
  have hcovEq : covDerivAlong (I := J) g delta W t =
      covDerivAlong (I := J) g delta
        (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
          ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t := by
    rw [covDerivAlong_def, covDerivAlong_def,
      chartCovDerivAlong_def, chartCovDerivAlong_def,
      hrep.deriv_eq, hrep.eq_of_nhds]
  have htargetVelocityZero : covDerivAlong (I := J) g delta
      (fun s => (mfderiv 𝓘(ℝ, ℝ) J delta s :
        ℝ →L[ℝ] TangentSpace J (delta s)) (1 : ℝ)) t = 0 :=
    Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := J) g delta t
      (hdelta.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hgeo
  have htargetZero : covDerivAlong (I := J) g delta W t = 0 := by
    rw [hcovEq]
    exact htargetVelocityZero
  have hpushZero :
      mfderiv I J (Phi : M → N) (gamma t)
        (covDerivAlong (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
          gamma V t) = 0 := by
    rw [hnat, htargetZero]
  have hinj :
      Function.Injective (mfderiv I J (Phi : M → N) (gamma t)) := by
    intro v w hvw
    let hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
    let dPhi := Phi.mfderivToContinuousLinearEquiv
      hn (gamma t)
    apply dPhi.injective
    have hcoe := Diffeomorph.mfderivToContinuousLinearEquiv_coe
      (Φ := Phi) (x := gamma t) hn
    have hcoev : dPhi v = mfderiv I J (Phi : M → N) (gamma t) v :=
      congrArg
        (fun L : TangentSpace I (gamma t) →L[Real]
          TangentSpace J (Phi (gamma t)) => L v) hcoe
    have hcoew : dPhi w = mfderiv I J (Phi : M → N) (gamma t) w :=
      congrArg
        (fun L : TangentSpace I (gamma t) →L[Real]
          TangentSpace J (Phi (gamma t)) => L w) hcoe
    exact hcoev.trans (hvw.trans hcoew.symm)
  have hsourceZero : covDerivAlong (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
      gamma V t = 0 := by
    apply hinj
    rw [hpushZero, map_zero]
  exact geoEq_of_covVelocity_C2 (I := I)
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi)
    gamma t hgamma2 (by simpa [V] using hsourceZero)

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geoEq_mapCross
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : Equation.HasGeodesicEquationAt (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma t) :
    Equation.HasGeodesicEquationAt (I := J) g (fun s => Phi (gamma s)) t :=
  geoEq_mapCrossAt (I := I) (J := J) g Phi gamma t
    hgamma.contMDiffAt hgeo

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geodesic_mapCross
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : Equation.IsGeodesic (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma) :
    Equation.IsGeodesic (I := J) g (fun s => Phi (gamma s)) :=
  fun t => geoEq_mapCross (I := I) (J := J) g Phi gamma t hgamma (hgeo t)

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geodesicOn_mapCross
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (s : Set ℝ)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : Equation.IsGeodesicOn (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma s) :
    Equation.IsGeodesicOn (I := J) g (fun t => Phi (gamma t)) s :=
  fun t ht => geoEq_mapCross (I := I) (J := J) g Phi gamma t hgamma (hgeo t ht)

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    [CompleteSpace E] [CompleteSpace F] in
theorem geodesicOn_mapLocal
    [I.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    [IsManifold I 1 M]
    [IsManifold J 1 N]
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (gamma : ℝ → M) (s : Set ℝ) (hs : IsOpen s)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ gamma s)
    (hgeo : Equation.IsGeodesicOn (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J) g Phi) gamma s) :
    Equation.IsGeodesicOn (I := J) g (fun t => Phi (gamma t)) s :=
  fun t ht => geoEq_mapCrossAt (I := I) (J := J) g Phi gamma t
    (hgamma.contMDiffAt (hs.mem_nhds ht)) (hgeo t ht)




end DifferentialGeometry.Geometry.Geodesic.Naturality
