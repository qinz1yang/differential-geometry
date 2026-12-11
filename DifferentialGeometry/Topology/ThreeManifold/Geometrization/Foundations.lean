module

public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Inclusion
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.ClosedModel
public import DifferentialGeometry.Topology.Ehresmann.CircleFibreTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Transport
public import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest

@[expose] public section

section BoundaryAtlas

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

open DifferentialGeometry DifferentialGeometry.Topology
open _root_.Manifold
open scoped _root_.Manifold ContDiff

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {K : Set M}
  (A : SmoothBoundaryAtlas (𝓡 3) 3 K)
  (O : ManifoldOrientation (𝓡 3) M 3) (hK : IsCompact K)

abbrev ofBoundaryAtlas : CompactCarrier where
  kind := .withBoundary
  Carrier := K
  charts := A.toChartedSpace
  smooth := A.isManifold
  compact := isCompact_iff_compactSpace.mp hK
  secondCountable := by
    let _ := A.toChartedSpace
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) K
  orientation := A.orientation O

theorem ofBoundaryAtlas_isSmoothEmbedding :
    let _ := (ofBoundaryAtlas A O hK).charts
    IsSmoothEmbedding (ofBoundaryAtlas A O hK).model (𝓡 3) ∞
      (Subtype.val : (ofBoundaryAtlas A O hK).Carrier → M) := by
  let _ := (ofBoundaryAtlas A O hK).charts
  exact A.isSmoothEmbedding_subtype_val

theorem ofBoundaryAtlas_orientation_map (x : K) :
    let _ := (ofBoundaryAtlas A O hK).charts
    let _ := (ofBoundaryAtlas A O hK).smooth
    Orientation.map (Fin 3) (A.inclusionDifferentialEquiv x).toLinearEquiv
      ((ofBoundaryAtlas A O hK).orientation.orientation x) = O.orientation x.val := by
  let _ := (ofBoundaryAtlas A O hK).charts
  let _ := (ofBoundaryAtlas A O hK).smooth
  exact A.orientation_map_inclusion O x

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

end

end BoundaryAtlas

section CarrierCircleCut

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_circleCut_of_boundary_eq_empty (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [Nonempty F]
    (f : F → W.Carrier) (hf : IsSmoothEmbedding IF W.model ∞ f) (hr : range f = p ⁻¹' {1}) :
    ∃ (Ψ : F × ℝ → W.Carrier) (φ : F ≃ₘ⟮IF, IF⟯ F),
      ContMDiff (IF.prod 𝓘(ℝ, ℝ)) W.model ∞ Ψ ∧
      (∀ z, Ψ (z, 0) = f z) ∧
      (∀ z s, Ψ (z, s + 1) = Ψ (φ z, s)) ∧
      (∀ α, InjOn Ψ (univ ×ˢ Ico α (α + 1))) ∧
      (∀ α x, ∃ z, ∃ t ∈ Ico α (α + 1), Ψ (z, t) = x) ∧
      ∀ a b u v : ℝ, 0 < b → b * (v - u) ≤ 1 →
        ∃ d : PartialDiffeomorph (IF.prod 𝓘(ℝ, ℝ)) W.model (F × ℝ) W.Carrier ∞,
          d.source = univ ×ˢ Ioo u v ∧ (d : F × ℝ → W.Carrier) = fun q => Ψ (q.1, a + b * q.2) := by
  obtain ⟨Q, e, -⟩ := exists_closedModel_of_boundary_eq_empty W hW
  have hp' : ContMDiff (𝓡 3) (𝓡 1) ∞ (p ∘ e.symm) := hp.comp e.symm.contMDiff
  have hsub' : ∀ y, Surjective (mfderiv (𝓡 3) (𝓡 1) (p ∘ e.symm) y) := by
    intro y
    rw [mfderiv_comp y (hp.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp))]
    obtain ⟨L, hL⟩ := e.symm.isInvertible_mfderiv (x := y) (by simp)
    rw [ContinuousLinearMap.coe_comp, ← hL]
    exact (hsub _).comp L.surjective
  have hfc : ContMDiff IF (𝓡 3) ∞ (e ∘ f) := e.contMDiff.comp hf.isImmersion.contMDiff
  have hf' : IsSmoothEmbedding IF (𝓡 3) ∞ (e ∘ f) := by
    refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp) hfc
      fun z => ?_, e.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
    rw [mfderiv_comp z (e.contMDiff.mdifferentiableAt (by simp))
      (hf.isImmersion.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    obtain ⟨L, hL⟩ := e.isInvertible_mfderiv (x := f z) (by simp)
    rw [← hL]
    exact L.injective.comp ((hf.isImmersion.isImmersionAt z).mfderiv_injective (by simp))
  have hr' : range (e ∘ f) = (p ∘ e.symm) ⁻¹' {1} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have h : f z ∈ p ⁻¹' {1} := hr ▸ mem_range_self z
      change p (e.symm (e (f z))) = 1
      rw [e.symm_apply_apply]
      exact h
    · intro hy
      have h : e.symm y ∈ range f := by
        rw [hr]
        exact hy
      obtain ⟨w, hw⟩ := h
      exact ⟨w, by change e (f w) = y; rw [hw, e.apply_symm_apply]⟩
  obtain ⟨Ψ, φ, hΨ, h0, -, hper, hinj, hsurj, hchart⟩ :=
    DifferentialGeometry.Topology.Ehresmann.exists_circleCut (p ∘ e.symm) hp' hsub' (e ∘ f) hf' hr'
  refine ⟨fun q => e.symm (Ψ q), φ, e.symm.contMDiff.comp hΨ, fun z => ?_, fun z s => ?_,
    fun α => ?_, fun α x => ?_, fun a b u v hb hbv => ?_⟩
  · change e.symm (Ψ (z, 0)) = f z
    rw [h0]
    exact e.symm_apply_apply (f z)
  · change e.symm (Ψ (z, s + 1)) = e.symm (Ψ (φ z, s))
    rw [hper]
  · exact e.symm.injective.comp_injOn (hinj α)
  · obtain ⟨z, t, ht, hzt⟩ := hsurj α (e x)
    exact ⟨z, t, ht, by change e.symm (Ψ (z, t)) = x; rw [hzt, e.symm_apply_apply]⟩
  · obtain ⟨d, hds, hdf⟩ := hchart a b u v hb hbv
    refine ⟨d.trans e.symm.toPartialDiffeomorph, ?_, ?_⟩
    · rw [PartialDiffeomorph.trans_source, hds]
      exact inter_eq_left.mpr fun q _ => trivial
    · funext q
      change e.symm (d q) = e.symm (Ψ (q.1, a + b * q.2))
      rw [hdf]

end DifferentialGeometry.Topology.ThreeManifold

end

end CarrierCircleCut

section GraphPresentationTransport

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

theorem exists_rawGraphPresentation_of_carrierDiffeomorph {W W' : CompactCarrier.{u}}
    [PreconnectedSpace W.Carrier] (G : GraphPresentation.RawGraphPresentation W)
    (e : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier) :
    ∃ G' : GraphPresentation.RawGraphPresentation W', ∃ h : G'.externalCount = G.externalCount,
      G'.components.count = G.components.count ∧ G'.pairing.count = G.pairing.count ∧
      ∀ i t, G'.external.torusMap i t = e (G.external.torusMap (Fin.cast h i) t) := by
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite_of_preconnected_source
      e W.orientation W'.orientation with he | he
  · exact ⟨G.transport e he, rfl, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨G.opposite.transport (W := W.opposite) e he, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem nonempty_rawGraphPresentation_of_carrierDiffeomorph {W W' : CompactCarrier.{u}}
    [PreconnectedSpace W.Carrier] (G : GraphPresentation.RawGraphPresentation W)
    (e : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier) :
    Nonempty (GraphPresentation.RawGraphPresentation W') := by
  obtain ⟨G', -⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph G e
  exact ⟨G'⟩

end DifferentialGeometry.Topology.ThreeManifold.Geometrization

end

end GraphPresentationTransport

section StandardCertificates

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

def primeGeometricCertificate (P : ConnectedClosedOrientedManifold.{u} 3)
    (hp : IsPrime P) (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) :
    GeometrizationCertificate P where
  primeData := {
    factors := [P]
    factors_nonempty := by simp
    prime := by intro Q hQ; simpa only [List.mem_singleton.mp hQ] using hp
    reconstruction := ClosedOrientedManifold.OrientedDiffeomorph.refl _ }
  geometricFactors i := by simpa using Geometrization.geometricDecomposition P G

def elementaryGeometricStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (k : DifferentialGeometry.Geometry.ElementaryModel) (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hg : DifferentialGeometry.Geometry.ElementaryGeometry g k) : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier := by
  cases k with
  | spherical => exact ⟨.spherical, g, hg.1, hg.2, by intro h; cases h⟩
  | euclidean => exact ⟨.euclidean, g, hg.1, hg.2, by intro h; cases h⟩
  | sphericalProduct => exact ⟨.sphericalProduct, g, hg.1, hg.2, by intro h; cases h⟩

end DifferentialGeometry.Topology.ThreeManifold

end

end StandardCertificates
