module

public import DifferentialGeometry.Geometry.Curvature.RicciPullbackDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge
public import DifferentialGeometry.Geometry.Curvature.PIdentities
public import DifferentialGeometry.Geometry.Curvature.HamiltonPIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem exists_uhlenbeck_hamiltonP_on_interval
    [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {J : Set Real} {s : Real} (hJ : J.OrdConnected) (hs : s ∈ J)
    (hJD : J ⊆ D.regular)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (gSource : SmoothRiemannianMetric I M)
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[Real] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[Real] E)
          (fun x => TangentSpace I x →L[Real] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric s).inner x (ι₀ x v) (ι₀ x w) =
      gSource.inner x v w) :
    ∃ (ι : Real → ∀ x : M, TangentSpace I x ≃L[Real] TangentSpace I x)
      (hι : ∀ t ∈ J, ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun x => (⟨x, (ι t x).toContinuousLinearMap⟩ :
          TotalSpace (E →L[Real] E)
            (fun x => TangentSpace I x →L[Real] TangentSpace I x)))),
      (∀ x, ι s x = ι₀ x) ∧
      ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun p : Real × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (E →L[Real] E)
            (fun x => TangentSpace I x →L[Real] TangentSpace I x)))
        (J ×ˢ (Set.univ : Set M)) ∧
      ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun p : Real × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[Real] E)
            (fun x => TangentSpace I x →L[Real] TangentSpace I x)))
        (J ×ˢ (Set.univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun r => ι r x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      (∀ t ∈ J, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = gSource.inner x v w) ∧
      ∀ (t : Real) (ht : t ∈ J),
        let φ := ι t
        let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ y).toLinearEquiv)
          ((hι t ht).of_le (by norm_num)).clm_bundle_map
          (metricCov (S.family.metric t))
        let fixedRic := fun x => tensor0SPullbackCLE 2 (φ x).toLinearEquiv
          (metricRicci (S.family.metric t) x)
        let fixedNablaRic := fun x => tensor0SPullbackCLE 3 (φ x).toLinearEquiv
          (metricNablaRic (S.family.metric t) x)
        let fixedP := fun x => tensor0SPullbackCLE 3 (φ x).toLinearEquiv
          (hamiltonPAt (S.family.metric t) x)
        let fixedRm := fun x => tensor0SPullbackCLE 4 (φ x).toLinearEquiv
          (metricRm04 (S.family.metric t) x)
        (∀ (x : M) (X : TangentSpace I x) (tail : Fin 2 → TangentSpace I x),
          cov.multilinear 2 fixedRic x (φ x X) tail =
            fixedNablaRic x (Fin.cons X tail)) ∧
        (∀ (x : M) (X Y Z : TangentSpace I x),
          fixedP x (vec3 X Y Z) =
            cov.multilinear 2 fixedRic x (φ x X) (vec2 Y Z) -
              cov.multilinear 2 fixedRic x (φ x Y) (vec2 X Z)) ∧
        (∀ (x : M) (X Y Z : TangentSpace I x),
          fixedP x (vec3 X Y Z) = -fixedP x (vec3 Y X Z)) ∧
        (∀ (x : M) (X Y Z : TangentSpace I x),
          fixedP x (vec3 X Y Z) + fixedP x (vec3 Y Z X) +
            fixedP x (vec3 Z X Y) = 0) ∧
        ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
          (gInv : Idx → Idx → Real),
          MetricInverseInBasis (I := I) gSource x basis gInv →
          (∀ X : TangentSpace I x,
            (∑ i, ∑ j, gInv i j * fixedP x (vec3 (basis i) X (basis j))) =
                -(1 / 2 : Real) *
                  differential1FormFun (I := I) (fun z => metricScalarAt (S.family.metric t) z) x
                    (fun _ : Fin 1 => φ x X) ∧
              (∑ i, ∑ j, gInv i j * fixedP x (vec3 X (basis i) (basis j))) =
                (1 / 2 : Real) *
                  differential1FormFun (I := I) (fun z => metricScalarAt (S.family.metric t) z) x
                    (fun _ : Fin 1 => φ x X)) ∧
          ∀ A B Z : TangentSpace I x,
            (∑ i, ∑ j, gInv i j * cov.multilinear 4 fixedRm x
              (φ x (basis i)) (vec4 (basis j) Z A B)) = fixedP x (vec3 B A Z) := by
  obtain ⟨ι, hinit, hjoint, hinv, hderiv, hiso⟩ :=
    exists_uhlenbeck_isometry_on_interval S hS hJ hs hJD
      gSource.toRiemannianMetric ι₀ hι₀ h₀
  have hι : ∀ t ∈ J, ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun x => (⟨x, (ι t x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[Real] E)
          (fun x => TangentSpace I x →L[Real] TangentSpace I x))) := by
    intro t ht
    exact hjoint.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, Set.mem_univ x⟩)
  refine ⟨ι, hι, hinit, hjoint, hinv, hderiv, hiso, ?_⟩
  intro t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x X tail
    exact multilinear_pullback_metricRicci_eq_metricNablaRic (S.family.metric t)
      (ι t) ((hι t ht).of_le (by norm_num)) x X tail
  · intro x X Y Z
    exact hamiltonPAt_tensor0SPullbackCLE_eq_multilinear (S.family.metric t)
      (ι t) ((hι t ht).of_le (by norm_num)) x X Y Z
  · intro x X Y Z
    exact hamiltonPAt_tensor0SPullbackCLE_skew (S.family.metric t)
      (ι t x).toLinearEquiv X Y Z
  · intro x X Y Z
    exact hamiltonPAt_tensor0SPullbackCLE_cyclic (S.family.metric t)
      (ι t x).toLinearEquiv X Y Z
  · intro x basis gInv hmetric
    refine ⟨?_, ?_⟩
    · intro X
      exact hamiltonPAt_tensor0SPullbackCLE_traces gSource (S.family.metric t)
        (ι t x).toLinearEquiv (hiso t ht x) basis gInv hmetric X
    · intro A B Z
      exact multilinear_pullback_metricRm04_divergence_eq_hamiltonPAt
        gSource (S.family.metric t) (ι t) ((hι t ht).of_le (by norm_num)) x
        (hiso t ht x) basis gInv hmetric A B Z

end DifferentialGeometry.RicciFlow
