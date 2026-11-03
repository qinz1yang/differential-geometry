module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Topology.Maps.SaturatedFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

variable {Y W B : Type*} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]

theorem exists_face_point [CompactSpace Y] [T2Space W] {ι : B → W} (hι : IsEmbedding ι)
    {π : Y → W} (hπ : Continuous π) {hg : Y → ℝ} (hgc : Continuous hg) {L : ℝ} {M₂ : Set Y}
    (D : B → Set Y) (hD : ∀ c, D c = {y | π y = ι c ∧ hg y ≤ L})
    (hconn : ∀ c, IsPreconnected (D c)) (hne : ∀ c, (D c).Nonempty)
    (hC : IsCompact {c : B | (D c ∩ M₂).Nonempty}) {c₀ : B}
    (hc₀ : c₀ ∈ frontier {c : B | (D c ∩ M₂).Nonempty}) : (D c₀ ∩ frontier M₂).Nonempty := by
  by_contra hno
  have hdisj : Disjoint (D c₀) (frontier M₂) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hno)
  rcases DifferentialGeometry.Topology.isPreconnected_subset_interior_or_subset_compl_closure
      (hconn c₀) hdisj with h | h
  · have hFc : IsClosed {y : Y | hg y ≤ L ∧ y ∉ interior M₂} :=
      (isClosed_le hgc continuous_const).inter isOpen_interior.isClosed_compl
    have hGc : IsClosed (π '' {y : Y | hg y ≤ L ∧ y ∉ interior M₂}) :=
      (hFc.isCompact.image hπ).isClosed
    have hc₀G : ι c₀ ∈ (π '' {y : Y | hg y ≤ L ∧ y ∉ interior M₂})ᶜ := by
      rintro ⟨y, ⟨hy1, hy2⟩, hyπ⟩
      exact hy2 (h (by rw [hD]; exact ⟨hyπ, hy1⟩))
    have hsub : ι ⁻¹' (π '' {y : Y | hg y ≤ L ∧ y ∉ interior M₂})ᶜ ⊆
        {c : B | (D c ∩ M₂).Nonempty} := by
      intro c hc
      obtain ⟨y, hy⟩ := hne c
      have hy' := hy
      rw [hD] at hy'
      have hyi : y ∈ interior M₂ := by
        by_contra hyi
        exact hc ⟨y, ⟨hy'.2, hyi⟩, hy'.1⟩
      exact ⟨y, hy, interior_subset hyi⟩
    have hint : c₀ ∈ interior {c : B | (D c ∩ M₂).Nonempty} :=
      mem_interior.mpr ⟨_, hsub, hGc.isOpen_compl.preimage hι.continuous, hc₀G⟩
    exact hc₀.2 hint
  · have hCcl : IsClosed {c : B | (D c ∩ M₂).Nonempty} := by
      have h1 : IsClosed (ι '' {c : B | (D c ∩ M₂).Nonempty}) :=
        (hC.image hι.continuous).isClosed
      have h2 : ι ⁻¹' (ι '' {c : B | (D c ∩ M₂).Nonempty}) = {c : B | (D c ∩ M₂).Nonempty} :=
        hι.injective.preimage_image _
      rw [← h2]
      exact h1.preimage hι.continuous
    have hc₀C : c₀ ∈ {c : B | (D c ∩ M₂).Nonempty} := hCcl.closure_eq ▸ hc₀.1
    obtain ⟨y, hyD, hyM⟩ := hc₀C
    exact h hyD (subset_closure hyM)

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
