module

public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import DifferentialGeometry.Geometry.Operator.Laplacian.Barrier
public import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

def IsLaplacianLEViscosityAt
    (g : SmoothRiemannianMetric I M) (u : M → Real) (c : Real) (x : M) : Prop :=
  ∀ ψ : M → Real,
    ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ψ x →
    ψ x = u x →
    (∀ᶠ y in 𝓝 x, ψ y ≤ u y) →
    laplacian (I := I) (leviCivitaConnection (I := I) g) g ψ x ≤ c

def IsLaplacianLEViscosityOn
    (g : SmoothRiemannianMetric I M) (u b : M → Real) (s : Set M) : Prop :=
  ∀ x ∈ s, IsLaplacianLEViscosityAt (I := I) g u (b x) x

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem IsLaplacianLEBarrierAt.to_viscosity
    {g : SmoothRiemannianMetric I M} {u : M → Real} {c : Real} {x : M}
    (h : IsLaplacianLEBarrierAt (I := I) g u c x)
    (hx : I.IsInteriorPoint x) :
    IsLaplacianLEViscosityAt (I := I) g u c x := by
  intro ψ hψ hψx hψu
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ, hφ, hφx, hup, hlapφ⟩ := h ε hε
  have hmin : IsLocalMin (fun y : M => φ y - ψ y) x := by
    change ∀ᶠ y in 𝓝 x, φ x - ψ x ≤ φ y - ψ y
    filter_upwards [hup, hψu] with y huy hly
    rw [hφx, hψx, sub_self]
    exact sub_nonneg.mpr (hly.trans huy)
  have hsub := hφ.sub hψ
  have hsub_diff := hsub.mdifferentiableAt (by simp)
  have hsub_one :=
    hsub.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hsub_one_near :=
    (contMDiffAt_iff_contMDiffAt_nhds (I := I) (I' := 𝓘(Real, Real))
      (n := 1) (by decide)).mp hsub_one
  have hsub_diff_near :=
    hsub_one_near.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hgrad :=
    (gradientFun_contMDiffAt (I := I) g hsub).mdifferentiableAt (by simp)
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) (leviCivitaConnection (I := I) g) g := by
    simpa only [leviCivitaConnection] using
      (leviCivitaConnection_isMetricCompatible (I := I) g)
  have hlap_sub :=
    laplacian_nonneg_of_isLocalMin
      (I := I) (leviCivitaConnection (I := I) g) g hmc hmin hx hsub_diff
        hsub_diff_near hgrad
  rw [laplacian_sub_at_of_contMDiffAt (I := I) (leviCivitaConnection (I := I) g) g hφ hψ] at hlap_sub
  exact (sub_nonneg.mp hlap_sub).trans hlapφ

end DifferentialGeometry.Geometry.Operator
