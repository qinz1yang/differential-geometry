module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Metric
open scoped ContDiff Manifold
open scoped EuclideanSpace

namespace DifferentialGeometry
namespace Geometry

universe u uE uH

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [ConnectedSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_isometric_quotient_round_sphere_of_constant_positive_sectional_curvature
    {n : ℕ} [NeZero n] (hn : 1 < n)
    (hbdry : I.Boundaryless) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : Riemannian.IsMetricNorm (I := I) (M := M) g)
    (c : ℝ) (hc : 0 < c)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) x X Y Z =
        c • (g.inner x Y Z • X - g.inner x X Z • Y)) :
    ∃ data : RoundSphereQuotient.{0, u}
        (EuclideanSpace ℝ (Fin (n + 1))) n,
      Nonempty (M ≃ₘ⟮I, 𝓡 n⟯ data.Q) := by
  have hsec : ∀ (x : M) (X Y : TangentSpace I x),
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y) := by
    intro x X Y
    have hriem := eq_inner_riem (I := I) (M := M) g x X Y Y X
    simp only [Connection.LeviCivita_eq_leviCivitaConnection (I := I) g] at hriem
    rw [hriem, hR x X Y Y]
    simp only [map_sub, map_smul]
    ring
  have hdim2 : 2 ≤ Module.finrank ℝ E := by
    rw [hdim]
    omega
  have hsecLower : ∀ x : M, Riemannian.SectionalBoundedBelowAt (I := I) g x c := by
    intro x v w
    rw [hsec x v w]
    exact le_of_eq (by ring)
  have hRic' : Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * c) :=
    Riemannian.ricciLower_of_sectionalBoundedBelow (I := I) g (K := c) hsecLower
  have hcast : (((Module.finrank ℝ E - 1 : ℕ) : ℝ)) =
      ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E)]
    norm_num
  have hRic : Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g
      (((Module.finrank ℝ E : ℝ) - 1) * c) := by
    rw [← hcast]
    exact hRic'
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact NeZero.ne n⟩
  let : CompactSpace M :=
    Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_ricci_bound
      (I := I) (M := M) g hdim2 hc hRic hEnorm
  obtain ⟨data, Φ⟩ :=
    roundSphereQuotientOfConstantPositiveSectionalCurvature
      (I := I) (M := M) hn inferInstance inferInstance hbdry hdim g c hc hsec
  exact ⟨data, ⟨Φ⟩⟩

end Geometry
end DifferentialGeometry
