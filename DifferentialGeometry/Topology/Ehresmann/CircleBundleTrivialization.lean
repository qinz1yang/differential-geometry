module

public import DifferentialGeometry.Topology.Ehresmann.LocalTriviality
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem exists_circle_trivialization_of_proper_submersion
    [T2Space M] [SigmaCompactSpace M] [T2Space N]
    (f : M → N) (hf : ContMDiff I J ∞ f) (hproper : IsProperMap f)
    (hreg : ∀ x, Function.Surjective (mfderiv I J f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hconn : ∀ y, IsConnected {x | f x = y}) (y : N) :
    ∃ Q : TopologicalSpace.Opens N, y ∈ Q ∧
      ∃ Ψ : Diffeomorph I (J.prod (𝓡 1))
        (⟨f ⁻¹' Q, Q.isOpen.preimage hf.continuous⟩ : TopologicalSpace.Opens M)
        (Q × Circle) ∞, ∀ x, (Ψ x).1.1 = f x.1 := by
  obtain ⟨Q, hy, Θ, hΘf, -⟩ := ehresmann_local_triviality f hf hproper hreg y
  have hcpt : IsCompact {x | f x = y} := isCompact_fiber_of_isProperMap f hproper y
  obtain ⟨e⟩ :=
    DifferentialGeometry.Topology.Manifold.OneManifold.nonempty_circle_diffeomorph_regularFiber f
      y hf (fun x _ => hreg x) hdim hcpt (hconn y)
  refine ⟨Q, hy, ?_⟩
  let _ := DifferentialGeometry.Topology.Manifold.regularFiberChartedSpace f y hf
    (fun x _ => hreg x)
  let Φ := (e.prodCongr (Diffeomorph.refl J Q ∞)).trans Θ
  refine ⟨Φ.symm.trans (Diffeomorph.prodComm (𝓡 1) J Circle Q ∞), fun x => ?_⟩
  have hx : Φ (Φ.symm x) = x := Φ.apply_symm_apply x
  have h2 := hΘf ((e.prodCongr (Diffeomorph.refl J Q ∞)) (Φ.symm x))
  have h3 : Θ ((e.prodCongr (Diffeomorph.refl J Q ∞)) (Φ.symm x)) = x := hx
  rw [h3] at h2
  exact h2.symm

end DifferentialGeometry.Topology.Ehresmann
