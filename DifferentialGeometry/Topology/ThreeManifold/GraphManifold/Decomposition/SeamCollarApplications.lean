module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamCollar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCarrier

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_torusSeam_sides_of_regular_level (W : CompactCarrier.{u})
    (U : TopologicalSpace.Opens W.Carrier) (hU : (U : Set W.Carrier) ⊆ W.interior)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U)
    (param : Torus → W.Carrier) (hparam : IsSmoothEmbedding torusModel W.model ∞ param)
    (hSU : range param ⊆ U) (hlev : ∀ t, f (param t) = c)
    (hreg : ∀ t, mfderiv W.model 𝓘(ℝ, ℝ) f (param t) ≠ 0)
    (hiso : ∃ V₀ : Set W.Carrier, IsOpen V₀ ∧ range param ⊆ V₀ ∧
      ∀ x ∈ V₀ ∩ U, f x = c → x ∈ range param)
    (V : Set W.Carrier) (hV : IsOpen V) (hSV : range param ⊆ V) :
    ∃ S : TorusSeam W, S.collar.target ⊆ V ∩ U ∧ (∀ t, S.collar (t, 0) = param t) ∧
      (∀ t s, -1 < s → s ≤ 0 → f (S.collar (t, s)) ≤ c) ∧
      ∀ t s, 0 ≤ s → s < 1 → c ≤ f (S.collar (t, s)) := by
  obtain ⟨δ, hδ, S, hT, hzero, hval⟩ :=
    exists_torusSeam_of_regular_level W U hU f c hf param hparam hSU hlev hreg hiso V hV hSV
  refine ⟨S, hT, hzero, fun t s hs1 hs0 => ?_, fun t s hs0 hs1 => ?_⟩
  · have hside : f (S.collar (t, s)) = c + δ * s := hval (t, s) ⟨hs1, by linarith⟩
    rw [hside]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ) hs0)
  · have hside : f (S.collar (t, s)) = c + δ * s := hval (t, s) ⟨by linarith, hs1⟩
    rw [hside]
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hδ) hs0)

theorem exists_sphereCutCarrier_of_regular_sphere_level (W : CompactCarrier.{u})
    (U : TopologicalSpace.Opens W.Carrier) (hU : (U : Set W.Carrier) ⊆ W.interior)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U)
    (param : ClosureSphere.{u} → W.Carrier) (hparam : IsSmoothEmbedding (𝓡 2) W.model ∞ param)
    (hSU : range param ⊆ U) (hlev : ∀ z, f (param z) = c)
    (hreg : ∀ z, mfderiv W.model 𝓘(ℝ, ℝ) f (param z) ≠ 0)
    {n : ℕ} (E : Geometrization.GraphPresentation.BoundaryTori W n) (hE : W.model.boundary W.Carrier = E.image)
    (hport : ∀ i, Disjoint (closure (E.collar i).target) (range param)) :
    ∃ (S : SphereSeam W) (C : CompactCarrier.{u}) (B : MixedBoundaryCertificate C)
      (_ : B.torusCount = n) (h2 : B.sphereCount = 2) (fold : C.Carrier → W.Carrier),
      (∀ z, S.collar (z, 0) = param z) ∧ (∀ i, Disjoint (E.collar i).target S.collar.target) ∧
      C.kind = .withBoundary ∧ ContMDiff C.model W.model ∞ fold ∧ Surjective fold ∧
      ∀ i z s (hs0 : 0 ≤ s), s < 1 →
        fold (B.sphere (Fin.cast h2.symm i) (z, halfSpacePoint s hs0)) =
          S.collar (z, if i.val = 0 then s else -s) := by
  let V : Set W.Carrier := ⋂ i, (closure (E.collar i).target)ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isClosed_closure.isOpen_compl
  have hSV : range param ⊆ V :=
    fun x hx => mem_iInter.mpr fun i => fun hc => (hport i).le_bot ⟨hc, hx⟩
  obtain ⟨δ, -, S, hT, hzero, -⟩ :=
    exists_sphereSeam_of_regular_level W U hU f c hf param hparam hSU hlev hreg V hV hSV
  have havoid : ∀ i, Disjoint (E.collar i).target S.collar.target := fun i =>
    Set.disjoint_left.mpr fun y hy hyS => mem_iInter.mp (hT hyS).1 i (subset_closure hy)
  obtain ⟨C, B, hn, h2, fold, hkind, hsmooth, hsurj, -, -, hsphere, -⟩ :=
    exists_sphereCutCarrier W S.collar S.source_eq S.target_interior E hE havoid
  exact ⟨S, C, B, hn, h2, fold, hzero, havoid, hkind, hsmooth, hsurj, hsphere⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
