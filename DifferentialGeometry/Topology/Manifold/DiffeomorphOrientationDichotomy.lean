module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OrientationSign

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace Diffeomorph

theorem preservesOrientation_or_preservesOrientation_opposite {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [PreconnectedSpace N] (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation (𝓡 n) M n)
    (oN : DifferentialGeometry.ManifoldOrientation (𝓡 n) N n) :
    f.preservesOrientation oM oN ∨ f.preservesOrientation oM oN.opposite := by
  by_cases h : f.preservesOrientation oM oN
  · exact Or.inl h
  · simp only [Diffeomorph.preservesOrientation] at h
    push Not at h
    obtain ⟨x₀, hx₀⟩ := h
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) (f x₀)) := by
      change Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
      simp
    have hfin : FiniteDimensional ℝ (TangentSpace (𝓡 n) (f x₀)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have hneg : Orientation.map (Fin n)
        ((f.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv)
        (oM.orientation x₀) = -oN.orientation (f x₀) :=
      (Orientation.ne_iff_eq_neg _ _ hcard).mp hx₀
    refine Or.inr (Diffeomorph.preservesOrientation_of_eq_at f oM oN.opposite x₀ ?_)
    rw [hneg, DifferentialGeometry.ManifoldOrientation.opposite_orientation]

theorem preservesOrientation_or_preservesOrientation_opposite_of_preconnected_source
    {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [PreconnectedSpace M] {n : ℕ} (f : M ≃ₘ⟮I, J⟯ N)
    (oM : DifferentialGeometry.ManifoldOrientation I M n)
    (oN : DifferentialGeometry.ManifoldOrientation J N n) :
    f.preservesOrientation oM oN ∨ f.preservesOrientation oM.opposite oN := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Or.inl fun x => (hM.false x).elim
  let Φ : _root_.PartialDiffeomorph I J M N (∞ : WithTop ℕ∞) :=
    { toPartialEquiv := f.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := fun x _ => f.contMDiff_toFun x
      contMDiffOn_invFun := fun _ _ => f.symm.contMDiffWithinAt }
  have hbij : ∀ p : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M),
      Function.Bijective
        (mfderiv I J (fun q : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) => Φ q.val)
          p) := by
    intro p
    change Function.Bijective (mfderiv I J (fun q : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) => f q.val) p)
    rw [DifferentialGeometry.mfderiv_restrict_open]
    rw [← f.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (f.mfderivToContinuousLinearEquiv (by simp) p.val).bijective
  have hconn : IsPreconnected Φ.source := by
    change IsPreconnected (Set.univ : Set M)
    exact isPreconnected_univ
  obtain ⟨O, hO, hmap⟩ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.exists_manifoldOrientation_eq_or_opposite
      Φ oM oN oM.dimension_eq hbij hconn x₀ (Set.mem_univ x₀)
  have hpres : f.preservesOrientation O oN := fun x => by
    let p : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) := ⟨x, Set.mem_univ x⟩
    have he : (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective I J
        (fun q : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) => Φ q.val)
        hbij p).toLinearEquiv =
        (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
      apply LinearEquiv.ext
      intro v
      change (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective I J
          (fun q : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) => Φ q.val)
          hbij p) v =
        (f.mfderivToContinuousLinearEquiv (by simp) x) v
      rw [DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective_apply]
      change mfderiv I J (fun q : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens M) => f q.val) p v =
        (f.mfderivToContinuousLinearEquiv (by simp) x) v
      rw [DifferentialGeometry.mfderiv_restrict_open]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (f x) => L v)
        (f.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)).symm
    rw [← he]
    exact hmap p
  rcases hO with rfl | rfl
  · exact Or.inl hpres
  · exact Or.inr hpres

end Diffeomorph
