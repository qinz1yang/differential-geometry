module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Smoothness
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates


open _root_.Bundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section NormalCoordinateSmoothness

open Set _root_.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential

variable {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [T2Space M'] [T2Space (TangentBundle I M')] [SigmaCompactSpace M']
  [ConnectedSpace M'] [T3Space M']
variable [RiemannianBundle (fun x : M' => TangentSpace I x)]
variable [PseudoEMetricSpace M'] [IsRiemannianManifold I M'] [CompleteSpace M']

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] in
theorem normalChartCenterOfMass_contDiffOn
    [Module.Finite ℝ E]
    [IsContinuousRiemannianBundle E (fun x : M' => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M')
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M') g)
    (p : M') {ι : Type} [Fintype ι] (join : M' → M' → ℝ → M') (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    {V : Set ((ι → ℝ) × (ι → E))}
    (hchz : ∀ params₀ ∈ V, ∀ n : ℕ, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z)
      (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params₀.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
          join p r (H params₀))))
    (hchξ : ∀ params₀ ∈ V, ∀ n : ℕ, ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ params₀ ∈ V, ∀ n : ℕ, ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M' × M' => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params₀.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
            join p r (H params₀))),
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∀ params₀ ∈ V, ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E)
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params₀.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
            join p r (H params₀))))
    (hz₀' : ∀ params₀ ∈ V,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params₀.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
            join p r (H params₀))) params₀ = 0)
    (hc_solves : ∀ params₀ ∈ V, ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params))) params = 0)
    (hc_cont : ∀ params₀ ∈ V, Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E))
      (nhds params₀)
      (nhds (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params₀.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
          join p r (H params₀))))) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E)) V := by
  rw [contDiffOn_infty]
  intro n params₀ hp
  let z₀ : E := NormalCoordinates.normalChartAt (I := I) g p
    (centerOfMass (I := I) g params₀.1
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))
      join p r (H params₀))
  let P := (ι → ℝ) × (ι → E)
  let F : P × E → E := fun w =>
    normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.2 w.1
  let φ : P → E := fun params =>
    (NormalCoordinates.normalChartAt (I := I) g p
      (centerOfMass (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r (H params)) : E)
  have hF : ContDiffAt ℝ (((max 1 n : ℕ) : ℕ∞)) F (params₀, z₀) := by
    have hjoint := normalChartCenterOfMassEquationStandard_contDiffAt_order (I := I) g hEnorm p
      z₀ params₀ (max 1 n) (hchz params₀ hp (max 1 n)) (hchξ params₀ hp (max 1 n))
      (hsm params₀ hp (max 1 n))
    have hswap : ContDiffAt ℝ (((max 1 n : ℕ) : ℕ∞))
        (fun w : P × E => (w.2, w.1)) (params₀, z₀) :=
      (contDiff_snd.prodMk contDiff_fst).contDiffAt
    simpa only [F, Function.comp_def] using hjoint.comp (params₀, z₀) hswap
  have hφ0 : φ params₀ = z₀ := rfl
  have hcont : ContinuousAt φ params₀ := hc_cont params₀ hp
  have hzero : F (params₀, z₀) = 0 := by
    simpa only [F, z₀] using hz₀' params₀ hp
  have hsolve : ∀ᶠ params in 𝓝 params₀, F (params, φ params) = 0 := by
    simpa only [F, φ] using hc_solves params₀ hp
  have hinv : (fderiv ℝ F (params₀, z₀) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    obtain ⟨L, hL⟩ := hinv' params₀ hp
    have hpartial : HasFDerivAt (fun z : E => F (params₀, z)) (L : E →L[ℝ] E) z₀ := by
      simpa only [F, z₀] using hL
    have hdiff : DifferentiableAt ℝ F (params₀, z₀) :=
      hF.differentiableAt (by exact_mod_cast (show max 1 n ≠ 0 by omega))
    have hincl : HasFDerivAt (fun z : E => (params₀, z))
        (ContinuousLinearMap.inr ℝ P E) z₀ :=
      hasFDerivAt_prodMk_right params₀ z₀
    have hcomp : HasFDerivAt (F ∘ fun z : E => (params₀, z))
        ((fderiv ℝ F (params₀, z₀)).comp (ContinuousLinearMap.inr ℝ P E)) z₀ :=
      hdiff.hasFDerivAt.comp z₀ hincl
    have heq : (fderiv ℝ F (params₀, z₀)).comp (ContinuousLinearMap.inr ℝ P E) =
        (L : E →L[ℝ] E) := hcomp.unique hpartial
    exact ⟨L, heq.symm⟩
  have hcd := DifferentialGeometry.Analysis.contDiffAt_of_eventually_eq_zero_of_partialFDeriv_isInvertible
    (n := ((max 1 n : ℕ) : ℕ∞))
    (by exact_mod_cast (show max 1 n ≠ 0 by omega)) hF hzero hinv hφ0 hcont hsolve
  exact (hcd.of_le (by exact_mod_cast le_max_right 1 n)).contDiffWithinAt

end NormalCoordinateSmoothness


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates
