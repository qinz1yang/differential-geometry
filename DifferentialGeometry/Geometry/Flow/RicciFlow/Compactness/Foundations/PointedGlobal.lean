module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Topology.LocalHomeomorph.Global

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps


open Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}



theorem exists_source_univ
    {X : PointedFlowSeq.{u} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) X P subseq)
    (hcompact :
      letI : TopologicalSpace P.M := P.topology
      IsCompact (Set.univ : Set P.M)) :
    exists k0 : Nat, forall k : Nat, k0 <= k -> Phi.source k = Set.univ := by
  let : TopologicalSpace P.M := P.topology
  obtain ⟨k0, hk0⟩ := Phi.source_subset (K := Set.univ) hcompact
  refine ⟨k0, fun k hk => ?_⟩
  exact Set.eq_univ_of_univ_subset (hk0 k hk)

theorem target_univ
    {X : PointedFlowSeq.{u} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hcompact :
      letI : TopologicalSpace P.M := P.topology
      IsCompact (Set.univ : Set P.M))
    (hconn :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      ConnectedSpace (X.term (subseq k)).M)
    (hsource : Phi.source k = Set.univ) :
    Phi.target k = Set.univ := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M :=
    (X.term (subseq k)).t2
  let : ConnectedSpace (X.term (subseq k)).M := hconn
  let : CompactSpace P.M := isCompact_univ_iff.mp hcompact
  let phi := Phi.partialDiffeomorph k
  have hsource' : phi.source = Set.univ := by
    simpa [phi, PointedCGHMaps.source] using hsource
  have hembedding : Topology.IsOpenEmbedding phi :=
    phi.toOpenPartialHomeomorph.isOpenEmbedding (by simpa using hsource')
  have hsurjective : Function.Surjective phi :=
    surjective_of_isOpenMap_of_compact_of_preconnected hembedding.isOpenMap
      hembedding.continuous ⟨phi P.basepoint, Set.mem_range_self _⟩
  have hrange : Set.range phi = Set.univ := Set.range_eq_univ.mpr hsurjective
  have htarget_univ : phi.target = Set.univ := by
    rw [← phi.toPartialEquiv.image_source_eq_target, hsource', Set.image_univ]
    exact hrange
  simpa [phi, PointedCGHMaps.target] using htarget_univ

noncomputable def globalDiffeomorph
    {X : PointedFlowSeq.{u} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hsource : Phi.source k = Set.univ)
    (htarget : Phi.target k = Set.univ) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : TopologicalSpace (X.term (subseq k)).M :=
      (X.term (subseq k)).topology
    letI : ChartedSpace H (X.term (subseq k)).M :=
      (X.term (subseq k)).charted
    Diffeomorph I I P.M (X.term (subseq k)).M (∞ : WithTop ℕ∞) := by
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let phi := Phi.partialDiffeomorph k
  have hsource' : phi.source = Set.univ := by
    simpa [phi, PointedCGHMaps.source] using hsource
  have htarget' : phi.target = Set.univ := by
    simpa [phi, PointedCGHMaps.target] using htarget
  have hlocal : IsLocalDiffeomorph I I (∞ : WithTop ℕ∞) phi := by
    intro x
    apply phi.isLocalDiffeomorphAt
    rw [hsource']
    exact Set.mem_univ x
  have hbijective : Function.Bijective phi :=
    ⟨phi.toPartialEquiv.injective_of_source_eq_univ hsource',
      phi.toPartialEquiv.surjective_of_target_eq_univ htarget'⟩
  exact hlocal.diffeomorphOfBijective hbijective



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
