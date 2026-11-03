module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Hom
public import DifferentialGeometry.Geometry.Connection.Regularity

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

local instance differenceHomTopologicalSpace :
    TopologicalSpace (TotalSpace (E →L[ℝ] F)
      (fun x : M => TangentSpace I x →L[ℝ] V x)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ) E (TangentSpace I) F V

local instance differenceHomFiberBundle :
    FiberBundle (E →L[ℝ] F) (fun x : M => TangentSpace I x →L[ℝ] V x) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ) E (TangentSpace I) F V

local instance differenceHomVectorBundle :
    VectorBundle ℝ (E →L[ℝ] F) (fun x : M => TangentSpace I x →L[ℝ] V x) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ) E (TangentSpace I) F V

omit [IsManifold I ∞ M] in
private lemma exists_bump_tsupport_subset {U : Set M} (hU : IsOpen U) {x₀ : M}
    (hx₀ : x₀ ∈ U) :
    ∃ χ : SmoothBumpFunction I x₀, tsupport (χ : M → ℝ) ⊆ U := by
  have hUnhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  exact (SmoothBumpFunction.nhds_basis_support (I := I) (c := x₀) hUnhds).ex_mem

theorem difference_contMDiffOn_local
    (cov cov' : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (hcov' : ContMDiffCovariantDerivative cov' ∞)
    {U : Set M} (hU : IsOpen U) {σ : Π x : M, V x} {τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% τ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x ((cov.difference cov') x (σ x) (τ x))) U := by
  classical
  intro x₀ hx₀
  obtain ⟨χ, hχ_tsupport⟩ := exists_bump_tsupport_subset (I := I) hU hx₀
  set ψ : M → ℝ := (χ : M → ℝ) with hψ_def
  have hψ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ ψ U :=
    χ.contMDiff.contMDiffOn
  have hcut : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (ψ • σ)) :=
    ContMDiffOn.smul_section_of_tsupport (𝕜 := ℝ) (n := ∞)
      (V := V) hψ_smooth hU hχ_tsupport hσ
  have hcov_cut : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] F) x (cov (ψ • σ) x)) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiffOn (U := Set.univ) isOpen_univ (by simpa using hcut.contMDiffOn)
  have hcov'_cut : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] F) x (cov' (ψ • σ) x)) := by
    rw [← contMDiffOn_univ]
    exact hcov'.contMDiffOn (U := Set.univ) isOpen_univ (by simpa using hcut.contMDiffOn)
  have hg : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x ((cov (ψ • σ) x) (τ x))) U :=
    ContMDiffOn.clm_bundle_apply (b := id) (hcov_cut.contMDiffOn (s := U)) hτ
  have hg' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x ((cov' (ψ • σ) x) (τ x))) U :=
    ContMDiffOn.clm_bundle_apply (b := id) (hcov'_cut.contMDiffOn (s := U)) hτ
  have hConn : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x
        ((cov (ψ • σ) x) (τ x) - (cov' (ψ • σ) x) (τ x))) U :=
    hg.sub_section hg'
  have hConnAt : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x
        ((cov (ψ • σ) x) (τ x) - (cov' (ψ • σ) x) (τ x))) x₀ :=
    (hConn x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hψ_one : ψ =ᶠ[𝓝 x₀] (1 : M → ℝ) := χ.eventuallyEq_one
  have heventuallyEq :
      (fun x : M =>
        TotalSpace.mk' F x ((cov.difference cov') x (σ x) (τ x))) =ᶠ[𝓝 x₀]
      (fun x : M =>
        TotalSpace.mk' F x ((cov (ψ • σ) x) (τ x) - (cov' (ψ • σ) x) (τ x))) := by
    refine hψ_one.mono (fun x hx => ?_)
    have hx1 : ψ x = 1 := by simpa using hx
    have hσx : (ψ • σ) x = σ x := by
      change ψ x • σ x = σ x
      rw [hx1, one_smul]
    have hmd : MDiffAt (T% (ψ • σ)) x :=
      hcut.contMDiffAt.mdifferentiableAt (by simp)
    have hd := IsCovariantDerivativeOn.difference_apply
      (hcov := cov.isCovariantDerivativeOnUniv) (hcov' := cov'.isCovariantDerivativeOnUniv)
      (x := x) (hx := by trivial) (σ := ψ • σ) hmd
    have hd' : (cov.difference cov') x ((ψ • σ) x) (τ x) =
        (cov (ψ • σ) x) (τ x) - (cov' (ψ • σ) x) (τ x) := by
      simpa only [CovariantDerivative.difference, sub_apply] using
        congrArg (fun L : TangentSpace I x →L[ℝ] V x => L (τ x)) hd
    change TotalSpace.mk' F x ((cov.difference cov') x (σ x) (τ x)) =
      TotalSpace.mk' F x ((cov (ψ • σ) x) (τ x) - (cov' (ψ • σ) x) (τ x))
    rw [← hσx, ← hd']
  have hGoalAt : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M => TotalSpace.mk' F x ((cov.difference cov') x (σ x) (τ x))) x₀ :=
    hConnAt.congr_of_eventuallyEq heventuallyEq
  exact hGoalAt.contMDiffWithinAt

end CovariantDerivative
