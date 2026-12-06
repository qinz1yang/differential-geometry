module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Coordinates.LocalFrame

@[expose] public section


noncomputable section

namespace DifferentialGeometry.Geometry.Connection

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnection_homSection_contMDiffAt
    {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M)
    {σ : (x : M) → TangentSpace I x} {x : M}
    (hx : x ∈ e.baseSet)
    (hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y)
    (hσ : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% σ) x) :
    ContMDiffAt I (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun y : M =>
        (⟨y, leviCivitaConnection (I := I) g σ y⟩ :
          TotalSpace (E →L[Real] E)
            (fun y : M => TangentSpace I y →L[Real] TangentSpace I y))) x :=
  covariantDerivative_homSection_contMDiffAt_of_coeff
    (I := I) (leviCivitaConnection (I := I) g) e b hx hσdiff hσ
    (fun i k j =>
      (leviCivitaConnection_christoffel_contMDiffOn (I := I) e b g e.baseSet
        (subset_refl _) i j k).contMDiffAt
        (e.open_baseSet.mem_nhds hx))

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnection_homSection_contMDiffAt_one
    {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M)
    {σ : (x : M) → TangentSpace I x} {x : M}
    (hx : x ∈ e.baseSet)
    (hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y)
    (hσ : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : WithTop ℕ∞) (T% σ) x) :
    ContMDiffAt I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
      (fun y : M =>
        (⟨y, leviCivitaConnection (I := I) g σ y⟩ :
          TotalSpace (E →L[Real] E)
            (fun y : M => TangentSpace I y →L[Real] TangentSpace I y))) x := by
  exact covariantDerivative_homSection_contMDiffAt_of_coeff_one
    (I := I) (leviCivitaConnection (I := I) g) e b hx hσdiff hσ
    (fun i k j =>
      (leviCivitaConnection_christoffel_contMDiffOn (I := I) e b g e.baseSet
        (subset_refl _) i j k).contMDiffAt
        (e.open_baseSet.mem_nhds hx))

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnection_contMDiffCovariantDerivativeLocally
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M)
      (leviCivitaConnection (I := I) g) ∞ := by
  intro u hu
  refine ⟨?_⟩
  intro σ hσ x hx
  let e : Trivialization E
      (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M) :=
    trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis Real E
  have hxBase : x ∈ e.baseSet := by
    simp [e]
  have hσAtTop :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) x :=
    hσ.contMDiffAt (hu.mem_nhds hx)
  have hσAt :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% σ) x :=
    hσAtTop.of_le (by simp)
  have hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    filter_upwards [hu.mem_nhds hx] with y hy
    have hyTop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) y :=
      hσ.contMDiffAt (hu.mem_nhds hy)
    have hyOne :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞) (T% σ) y :=
      hyTop.of_le (by simp)
    exact hyOne.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact
    (leviCivitaConnection_homSection_contMDiffAt
      (I := I) e b g hxBase hσdiff hσAt).contMDiffWithinAt

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
instance leviCivitaConnection_contMDiffCovariantDerivative
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ :=
  haveI : CompleteSpace E := FiniteDimensional.completeSpace Real E
  ⟨leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g
    isOpen_univ⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M)
      (leviCivitaConnection (I := I) g) (1 : WithTop ℕ∞) := by
  intro u hu
  refine ⟨?_⟩
  intro σ hσ x hx
  let e : Trivialization E
      (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M) :=
    trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis Real E
  have hxBase : x ∈ e.baseSet := by
    simp [e]
  have hσAtTwo :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1) (T% σ) x :=
    hσ.contMDiffAt (hu.mem_nhds hx)
  have hσAt :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : WithTop ℕ∞) (T% σ) x := by
    norm_num at hσAtTwo
    exact hσAtTwo
  have hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    filter_upwards [hu.mem_nhds hx] with y hy
    have hyTwo :
        ContMDiffAt I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1) (T% σ) y :=
      hσ.contMDiffAt (hu.mem_nhds hy)
    have hyOne :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞) (T% σ) y :=
      hyTwo.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((1 : WithTop ℕ∞) + 1))
    exact hyOne.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact
    (leviCivitaConnection_homSection_contMDiffAt_one
      (I := I) e b g hxBase hσdiff hσAt).contMDiffWithinAt
end DifferentialGeometry.Geometry.Connection
