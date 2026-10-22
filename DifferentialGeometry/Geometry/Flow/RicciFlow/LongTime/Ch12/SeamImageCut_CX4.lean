import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CutPresentationMain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeamImage_CX4

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem cutAlongTori_seamImage_CX4 (s : RegularSlice F.observation)
    (C : ConnectedComponents s.stage.Carrier)
    (A : CollaredTorusFamily_C2a (s.stage.toClosedOrientedManifold.component C).Carrier)
    (f : Fin A.count → Torus → (postStage F.observation s.time).Carrier)
    (reparam : Fin A.count → Torus ≃ Torus)
    (hcollar : ∀ i x, sliceCast_CX4 s (f i (reparam i x)) =
      (A.collar i (x, 0)).val) :
    ∃ (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
      (e : Fin A.count ≃ Fin D.boundary.count),
      D.carrier = cutCarrier_C2a A ∧
      (∀ i (x : Torus), D.reconstructionAtlas.torusInPrime D.reconstruction (e i) x =
        A.collar i (x, 0)) ∧
      (∀ i, ∀ p ∈ signedCollarSource,
        D.reconstructionAtlas.primeSeam D.reconstruction (e i) p = A.collar i p) ∧
      (∀ i, HEq (range (f i)) (range (fun x : Torus =>
        (D.reconstructionAtlas.torusInPrime D.reconstruction (e i) x).val))) := by
  obtain ⟨D, e, hcarrier, htorus, hseam⟩ :=
    cutAlongTori_C2a_S12 (s.stage.toClosedOrientedManifold.component C) A
  refine ⟨D, e, hcarrier, htorus, hseam, fun i => ?_⟩
  exact sliceRange_heq_of_pointwise_CX4 s (f i)
    (fun x => (D.reconstructionAtlas.torusInPrime D.reconstruction (e i) x).val)
    (reparam i) (fun x => (hcollar i x).trans (congrArg Subtype.val (htorus i x)).symm)

theorem cutAlongTori_cuspSeamImage_CX4 {K : ℕ}
    (cores : PersistentHyperbolicCores F K) (s : RegularSlice F.observation)
    (ht : cores.start ≤ s.time) (C : ConnectedComponents s.stage.Carrier)
    (A : CollaredTorusFamily_C2a (s.stage.toClosedOrientedManifold.component C).Carrier)
    (truncation : ∀ i : Fin cores.count, HyperbolicTruncation (cores.model i))
    (port : Fin A.count → Σ i : Fin cores.count, Fin (truncation i).count)
    (hcollar : ∀ i x, sliceCast_CX4 s
      (cores.map (port i).1 s.time ht
        ((truncation (port i).1).cuspMap (port i).2 (x, halfZero))) =
          (A.collar i (x, 0)).val) :
    ∃ (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
      (e : Fin A.count ≃ Fin D.boundary.count),
      D.carrier = cutCarrier_C2a A ∧
      (∀ i (x : Torus), D.reconstructionAtlas.torusInPrime D.reconstruction (e i) x =
        A.collar i (x, 0)) ∧
      (∀ i, ∀ p ∈ signedCollarSource,
        D.reconstructionAtlas.primeSeam D.reconstruction (e i) p = A.collar i p) ∧
      (∀ i, HEq (range (fun x : Torus => cores.map (port i).1 s.time ht
        ((truncation (port i).1).cuspMap (port i).2 (x, halfZero))))
        (range (fun x : Torus =>
          (D.reconstructionAtlas.torusInPrime D.reconstruction (e i) x).val))) := by
  obtain ⟨D, e, hcarrier, htorus, hseam⟩ :=
    cutAlongTori_C2a_S12 (s.stage.toClosedOrientedManifold.component C) A
  refine ⟨D, e, hcarrier, htorus, hseam, fun i => ?_⟩
  exact seamImage_of_pointwise_CX4 cores s ht (port i).1 (truncation (port i).1)
    (port i).2 C D (e i) (Equiv.refl Torus)
    (fun x => (hcollar i x).trans (congrArg Subtype.val (htorus i x)).symm)

end DifferentialGeometry.RicciFlow.LongTime
