module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Cone.Dual
public import DifferentialGeometry.Analysis.InnerProductSpace.ProperConeFace
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Cone.DualStrong

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff RealInnerProductSpace

universe u uE uH uF

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]

def innerScalarization (u : Real → M → F) (y : F) : Real → M → Real :=
  fun t x ↦ ⟪u t x, y⟫

abbrev innerDualScalarization (u : Real → M → F) (y : F) : Real → M → Real :=
  innerScalarization u y

def IsInnerDualHeatPotSupersolutionOn
    (D : TimeInterval.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (potential : Real → M → Real)
    (C : ProperCone Real F)
    (u : Real → M → F) : Prop :=
  ∀ y : F, y ∈ ProperCone.innerDual (C : Set F) →
    IsHeatPotSupersolutionOn D G potential (innerScalarization u y)

abbrev IsInnerDualHeatSupersolutionOn
    (D : TimeInterval.RealTimeInterval)
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (C : ProperCone Real F)
    (u : Real → M → F) : Prop :=
  IsInnerDualHeatPotSupersolutionOn D G (fun _ _ ↦ 0) C u

omit [CompleteSpace E] in
theorem properCone_heat_pot_supersolution_mem_of_potential_le
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (potential : Real → M → Real)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (hsol : IsInnerDualHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G potential C u)
    (B : Real)
    (hpotential : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, potential t x ≤ B)
    (hinit : ∀ x : M, u 0 x ∈ C) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C := by
  have hsol' : IsDualHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G potential C u := by
    intro phi hphi
    let y : F := (InnerProductSpace.toDual Real F).symm phi
    have hy : y ∈ ProperCone.innerDual (C : Set F) := by
      rw [ProperCone.mem_innerDual]
      intro x hx
      change 0 ≤ ⟪x, (InnerProductSpace.toDual Real F).symm phi⟫
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact hphi x hx
    have heq : innerScalarization u y = dualScalarization u phi := by
      funext t x
      change ⟪u t x, (InnerProductSpace.toDual Real F).symm phi⟫ = phi (u t x)
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [← heq]
    exact hsol y hy
  exact properCone_mem_of_dual_heat_pot_supersolution_of_potential_le
    (I := I) G hT potential C u hsol' B hpotential hinit

omit [CompleteSpace E] in
theorem properCone_heat_supersolution_mem
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (hsol : IsInnerDualHeatSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G C u)
    (hinit : ∀ x : M, u 0 x ∈ C) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C := by
  exact properCone_heat_pot_supersolution_mem_of_potential_le
    (I := I) G hT (fun _ _ ↦ 0) C u hsol 0 (by simp) hinit

end

end DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open _root_.Bundle Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

universe u uE uH uF

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem properCone_innerDual_pairing_eq_zero_of_terminal_eq_zero
    [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (y : F) (hy : y ∈ ProperCone.innerDual (C : Set F))
    (V : Real → M → Real)
    (hsol : IsHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G V (innerScalarization u y))
    {tau : Real} (htau : tau ∈ Set.Ioo 0 T)
    (hmem : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, u t x ∈ C)
    (hgrad_cont : ∀ rho : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M ↦
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) tau))
    (hlaplacian_cont : ∀ rho : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M ↦
        Family.laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) tau))
    (L : Real)
    (hV : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, L ≤ V t x)
    {x₀ : M} (hzero : innerScalarization u y tau x₀ = 0) :
    ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M,
      innerScalarization u y t x = 0 := by
  let phi : StrongDual Real F := innerSL Real y
  have hphi : ProperCone.IsDualElement C phi := by
    intro z hz
    change 0 ≤ inner Real y z
    have hyz : 0 ≤ inner Real z y := hy hz
    exact (real_inner_comm z y) ▸ hyz
  have hscalar : dualScalarization u phi = innerScalarization u y := by
    funext t x
    change inner Real y (u t x) = inner Real (u t x) y
    exact real_inner_comm (u t x) y
  have hsol' : IsHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G V (dualScalarization u phi) := by
    rw [hscalar]
    exact hsol
  have hzero' : dualScalarization u phi tau x₀ = 0 := by
    rw [hscalar]
    exact hzero
  rw [← hscalar]
  exact properCone_dualScalarization_eq_zero_of_terminal_eq_zero
    (I := I) G hT C u phi hphi V hsol' htau hmem hgrad_cont
      hlaplacian_cont L hV hzero'

omit [CompleteSpace E] in
theorem properCone_mem_innerDualZeroFace_of_terminal_eq_zero
    [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (y : F) (hy : y ∈ ProperCone.innerDual (C : Set F))
    (V : Real → M → Real)
    (hsol : IsHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G V (innerScalarization u y))
    {tau : Real} (htau : tau ∈ Set.Ioo 0 T)
    (hmem : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, u t x ∈ C)
    (hgrad_cont : ∀ rho : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M ↦
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) tau))
    (hlaplacian_cont : ∀ rho : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M ↦
        Family.laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) tau))
    (L : Real)
    (hV : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, L ≤ V t x)
    {x₀ : M} (hzero : innerScalarization u y tau x₀ = 0) :
    ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M,
      u t x ∈ ProperCone.innerDualZeroFace C y := by
  have hpairing := properCone_innerDual_pairing_eq_zero_of_terminal_eq_zero
    (I := I) G hT C u y hy V hsol htau hmem hgrad_cont hlaplacian_cont
      L hV hzero
  intro t ht x
  exact ProperCone.mem_innerDualZeroFace.mpr
    ⟨hmem t ht x, by
      simpa [innerScalarization, real_inner_comm] using hpairing t ht x⟩

omit [CompleteSpace E] in
theorem properCone_innerDual_pairing_eq_zero_of_terminal_eq_zero_of_metricFamilySmoothOn
    [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (y : F) (hy : y ∈ ProperCone.innerDual (C : Set F))
    (V : Real → M → Real)
    (hsol : IsHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G V (innerScalarization u y))
    {tau : Real} (htau : tau ∈ Set.Ioo 0 T)
    (hmem : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, u t x ∈ C)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hslab : Set.Icc 0 tau ⊆ D.regular)
    (hconn : ∀ t ∈ Set.Icc 0 tau,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (L : Real)
    (hV : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, L ≤ V t x)
    {x₀ : M} (hzero : innerScalarization u y tau x₀ = 0) :
    ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M,
      innerScalarization u y t x = 0 := by
  apply properCone_innerDual_pairing_eq_zero_of_terminal_eq_zero
    (I := I) G hT C u y hy V hsol htau hmem (L := L) (x₀ := x₀)
  · intro rho hrho
    exact G.gradient_norm_sq_continuousOn hG hslab hrho
  · intro rho hrho
    exact G.laplacianAt_continuousOn
      hG hslab (uniqueDiffOn_Icc htau.1) hconn hrho
  · exact hV
  · exact hzero

omit [CompleteSpace E] in
theorem properCone_mem_innerDualZeroFace_of_terminal_eq_zero_of_metricFamilySmoothOn
    [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T)
    (C : ProperCone Real F)
    (u : Real → M → F)
    (y : F) (hy : y ∈ ProperCone.innerDual (C : Set F))
    (V : Real → M → Real)
    (hsol : IsHeatPotSupersolutionOn
      (TimeInterval.RealTimeInterval.closed 0 T hT) G V (innerScalarization u y))
    {tau : Real} (htau : tau ∈ Set.Ioo 0 T)
    (hmem : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, u t x ∈ C)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hslab : Set.Icc 0 tau ⊆ D.regular)
    (hconn : ∀ t ∈ Set.Icc 0 tau,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (L : Real)
    (hV : ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M, L ≤ V t x)
    {x₀ : M} (hzero : innerScalarization u y tau x₀ = 0) :
    ∀ t : Real, t ∈ Set.Icc 0 tau → ∀ x : M,
      u t x ∈ ProperCone.innerDualZeroFace C y := by
  have hpairing :=
    properCone_innerDual_pairing_eq_zero_of_terminal_eq_zero_of_metricFamilySmoothOn
      (I := I) G hT C u y hy V hsol htau hmem hG hslab hconn L hV hzero
  intro t ht x
  exact ProperCone.mem_innerDualZeroFace.mpr
    ⟨hmem t ht x, by
      simpa [innerScalarization, real_inner_comm] using hpairing t ht x⟩

end

end DifferentialGeometry.Analysis.Parabolic
