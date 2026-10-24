import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores
import DifferentialGeometry.Geometry.Hyperbolic.Truncation
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem range_cast_eq_of_pointwise {X Y : Type u} {A : Type v}
    (hXY : X = Y) (f : A → X) (g : A → Y) (e : A ≃ A)
    (hpoint : ∀ x, cast hXY (f (e x)) = g x) :
    range (fun x => cast hXY (f x)) = range g := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, by simpa using (hpoint (e.symm x)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e x, hpoint x⟩

theorem heq_range_of_cast_range_eq {X Y : Type u} {A : Type v}
    (hXY : X = Y) (f : A → X) (g : A → Y)
    (hrange : range (fun x => cast hXY (f x)) = range g) :
    HEq (range f) (range g) := by
  subst Y
  exact heq_of_eq hrange

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem postStage_eq_sliceStage (s : RegularSlice F.observation) :
    postStage F.observation s.time = s.stage :=
  postStage_regularSlice F.observation s

def sliceCast (s : RegularSlice F.observation) :
    (postStage F.observation s.time).Carrier → s.stage.Carrier :=
  cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier)
    (postStage_eq_sliceStage s))

theorem sliceRange_of_pointwise (s : RegularSlice F.observation)
    (f : Torus → (postStage F.observation s.time).Carrier)
    (seam : Torus → s.stage.Carrier) (e : Torus ≃ Torus)
    (hpoint : ∀ x, sliceCast s (f (e x)) = seam x) :
    range (fun x => sliceCast s (f x)) = range seam :=
  range_cast_eq_of_pointwise _ f seam e hpoint

theorem sliceRange_heq_of_pointwise (s : RegularSlice F.observation)
    (f : Torus → (postStage F.observation s.time).Carrier)
    (seam : Torus → s.stage.Carrier) (e : Torus ≃ Torus)
    (hpoint : ∀ x, sliceCast s (f (e x)) = seam x) :
    HEq (range f) (range seam) :=
  heq_range_of_cast_range_eq _ f seam
    (sliceRange_of_pointwise s f seam e hpoint)

theorem seamRange_of_pointwise {K : ℕ}
    (cores : PersistentHyperbolicCores F K) (s : RegularSlice F.observation)
    (ht : cores.start ≤ s.time) (i : Fin cores.count)
    (T : HyperbolicTruncation (cores.model i)) (q : Fin T.count)
    (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
    (b : Fin D.boundary.count) (e : Torus ≃ Torus)
    (hpoint : ∀ x, sliceCast s
      (cores.map i s.time ht (T.cuspMap q (e x, halfZero))) =
        (D.reconstructionAtlas.torusInPrime D.reconstruction b x).val) :
    range (fun x : Torus => sliceCast s
      (cores.map i s.time ht (T.cuspMap q (x, halfZero)))) =
        range (fun x : Torus =>
          (D.reconstructionAtlas.torusInPrime D.reconstruction b x).val) :=
  sliceRange_of_pointwise s _ _ e hpoint

theorem seamImage_of_pointwise {K : ℕ}
    (cores : PersistentHyperbolicCores F K) (s : RegularSlice F.observation)
    (ht : cores.start ≤ s.time) (i : Fin cores.count)
    (T : HyperbolicTruncation (cores.model i)) (q : Fin T.count)
    (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C))
    (b : Fin D.boundary.count) (e : Torus ≃ Torus)
    (hpoint : ∀ x, sliceCast s
      (cores.map i s.time ht (T.cuspMap q (e x, halfZero))) =
        (D.reconstructionAtlas.torusInPrime D.reconstruction b x).val) :
    HEq (range (fun x : Torus => cores.map i s.time ht (T.cuspMap q (x, halfZero))))
      (range (fun x : Torus =>
        (D.reconstructionAtlas.torusInPrime D.reconstruction b x).val)) :=
  heq_range_of_cast_range_eq _ _ _
    (seamRange_of_pointwise cores s ht i T q C D b e hpoint)

theorem seamImageFamily_of_pointwise {K : ℕ}
    (slices : ℕ → RegularSlice F.observation)
    (cores : PersistentHyperbolicCores F (K + 4))
    (decomposition : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
      TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C))
    (first : ℕ) (time_late : ∀ j, first ≤ j → cores.start ≤ (slices j).time)
    (truncation : ∀ (_j : ℕ) (i : Fin cores.count), HyperbolicTruncation (cores.model i))
    (port : ∀ j, first ≤ j →
      (Σ C : ConnectedComponents (slices j).stage.Carrier,
        Fin (decomposition j C).boundary.count) ≃
          Σ i : Fin cores.count, Fin (truncation j i).count)
    (reparam : ∀ j, first ≤ j → ∀ C,
      Fin (decomposition j C).boundary.count → Torus ≃ Torus)
    (hpoint : ∀ j (hj : first ≤ j) C (b : Fin (decomposition j C).boundary.count),
      let p := port j hj ⟨C, b⟩;
      ∀ x, sliceCast (slices j)
        (cores.map p.1 (slices j).time (time_late j hj)
          ((truncation j p.1).cuspMap p.2 (reparam j hj C b x, halfZero))) =
            ((decomposition j C).reconstructionAtlas.torusInPrime
              (decomposition j C).reconstruction b x).val) :
    ∀ j (hj : first ≤ j) C (b : Fin (decomposition j C).boundary.count),
      let p := port j hj ⟨C, b⟩;
      HEq (range (fun x : Torus => cores.map p.1 (slices j).time (time_late j hj)
        ((truncation j p.1).cuspMap p.2 (x, halfZero))))
        (range (fun x : Torus => ((decomposition j C).reconstructionAtlas.torusInPrime
          (decomposition j C).reconstruction b x).val)) := by
  intro j hj C b
  exact seamImage_of_pointwise cores (slices j) (time_late j hj)
    (port j hj ⟨C, b⟩).1 (truncation j (port j hj ⟨C, b⟩).1)
    (port j hj ⟨C, b⟩).2 C (decomposition j C) b (reparam j hj C b)
    (hpoint j hj C b)

end DifferentialGeometry.RicciFlow.LongTime
