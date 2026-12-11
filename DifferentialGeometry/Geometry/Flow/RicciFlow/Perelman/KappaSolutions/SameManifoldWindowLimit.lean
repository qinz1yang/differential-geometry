module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SameManifoldSlabWindowLink
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SameManifoldWindowCompactness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry

open Filter _root_.Bundle
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

namespace Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable def sourceRiemannianEDist (X : Compactness.Foundations.PointedFlowSeq (I := I)) (k : Nat) (t : Real) :
    (X.term k).M -> (X.term k).M -> ℝ≥0∞ := by
  letI : TopologicalSpace (X.term k).M := (X.term k).topology
  letI : ChartedSpace H (X.term k).M := (X.term k).charted
  letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  exact fun x y => riemannianEDistOf (I := I) ((X.term k).S.metric t) x y

theorem sourceRiemannianEDist_self (X : Compactness.Foundations.PointedFlowSeq (I := I)) (k : Nat) (t : Real)
    (x : (X.term k).M) : sourceRiemannianEDist (I := I) X k t x x = 0 :=
  letI : TopologicalSpace (X.term k).M := (X.term k).topology
  letI : ChartedSpace H (X.term k).M := (X.term k).charted
  letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  riemannianEDistOf_self (I := I) ((X.term k).S.metric t) x

theorem sourceRiemannianEDist_comm (X : Compactness.Foundations.PointedFlowSeq (I := I)) (k : Nat) (t : Real)
    (x y : (X.term k).M) :
    sourceRiemannianEDist (I := I) X k t x y = sourceRiemannianEDist (I := I) X k t y x :=
  letI : TopologicalSpace (X.term k).M := (X.term k).topology
  letI : ChartedSpace H (X.term k).M := (X.term k).charted
  letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  riemannianEDistOf_comm (I := I) ((X.term k).S.metric t) x y

theorem sourceRiemannianEDist_triangle (X : Compactness.Foundations.PointedFlowSeq (I := I)) (k : Nat) (t : Real)
    (x y z : (X.term k).M) :
    sourceRiemannianEDist (I := I) X k t x z ≤
      sourceRiemannianEDist (I := I) X k t x y +
        sourceRiemannianEDist (I := I) X k t y z :=
  letI : TopologicalSpace (X.term k).M := (X.term k).topology
  letI : ChartedSpace H (X.term k).M := (X.term k).charted
  letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  riemannianEDistOf_triangle (I := I) ((X.term k).S.metric t) x y z

noncomputable def pointedRiemannianEDist (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) :
    P.M -> P.M -> ℝ≥0∞ := by
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  exact fun x y => riemannianEDistOf (I := I) P.metric x y

omit [FiniteDimensional Real E] [CompleteSpace E] in
theorem pointedRiemannianEDist_comm (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) (x y : P.M) :
    pointedRiemannianEDist (I := I) P x y = pointedRiemannianEDist (I := I) P y x :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  riemannianEDistOf_comm (I := I) P.metric x y

omit [FiniteDimensional Real E] [CompleteSpace E] in
theorem pointedRiemannianEDist_triangle (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    (x y z : P.M) :
    pointedRiemannianEDist (I := I) P x z ≤
      pointedRiemannianEDist (I := I) P x y +
        pointedRiemannianEDist (I := I) P y z :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  riemannianEDistOf_triangle (I := I) P.metric x y z

theorem pointedRiemannianEDist_eq_of_tendsto_source
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat} (Φ₁ : Compactness.Foundations.PointedCGHMaps (I := I) X P₁ subseq)
    (Φ₂ : Compactness.Foundations.PointedCGHMaps (I := I) X P₂ subseq) (F : P₁.M -> P₂.M)
    (hΦ₁ : forall x y : P₁.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₁.map k y))
      Filter.atTop (nhds (pointedRiemannianEDist (I := I) P₁ x y)))
    (hΦ₂ : forall x y : P₂.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₂.map k x) (Φ₂.map k y))
      Filter.atTop (nhds (pointedRiemannianEDist (I := I) P₂ x y)))
    (hpair : forall x : P₁.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)))
      Filter.atTop (nhds 0)) :
    forall x y : P₁.M,
      pointedRiemannianEDist (I := I) P₂ (F x) (F y) =
        pointedRiemannianEDist (I := I) P₁ x y := by
  intro x y
  have keyA : forall k : Nat,
      sourceRiemannianEDist (I := I) X (subseq k) 0
          (Φ₂.map k (F x)) (Φ₂.map k (F y)) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₁.map k y) +
          (sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)) +
            sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k y)
              (Φ₂.map k (F y))) := by
    intro k
    have h1 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₂.map k (F x)) (Φ₂.map k (F y)) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₂.map k (F x)) (Φ₁.map k x) +
          sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F y)) :=
      sourceRiemannianEDist_triangle (I := I) X (subseq k) 0
        (Φ₂.map k (F x)) (Φ₁.map k x) (Φ₂.map k (F y))
    have h2 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₁.map k x) (Φ₂.map k (F y)) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₁.map k y) +
          sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k y) (Φ₂.map k (F y)) :=
      sourceRiemannianEDist_triangle (I := I) X (subseq k) 0
        (Φ₁.map k x) (Φ₁.map k y) (Φ₂.map k (F y))
    have h3 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₂.map k (F x)) (Φ₁.map k x) =
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)) :=
      sourceRiemannianEDist_comm (I := I) X (subseq k) 0 (Φ₂.map k (F x)) (Φ₁.map k x)
    exact (h1.trans (add_le_add le_rfl h2)).trans_eq (by rw [h3]; ac_rfl)
  have keyB : forall k : Nat,
      sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₁.map k y) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0
            (Φ₂.map k (F x)) (Φ₂.map k (F y)) +
          (sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)) +
            sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k y)
              (Φ₂.map k (F y))) := by
    intro k
    have h1 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₁.map k x) (Φ₁.map k y) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)) +
          sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₂.map k (F x)) (Φ₁.map k y) :=
      sourceRiemannianEDist_triangle (I := I) X (subseq k) 0
        (Φ₁.map k x) (Φ₂.map k (F x)) (Φ₁.map k y)
    have h2 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₂.map k (F x)) (Φ₁.map k y) ≤
        sourceRiemannianEDist (I := I) X (subseq k) 0
            (Φ₂.map k (F x)) (Φ₂.map k (F y)) +
          sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₂.map k (F y)) (Φ₁.map k y) :=
      sourceRiemannianEDist_triangle (I := I) X (subseq k) 0
        (Φ₂.map k (F x)) (Φ₂.map k (F y)) (Φ₁.map k y)
    have h3 : sourceRiemannianEDist (I := I) X (subseq k) 0
        (Φ₂.map k (F y)) (Φ₁.map k y) =
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k y) (Φ₂.map k (F y)) :=
      sourceRiemannianEDist_comm (I := I) X (subseq k) 0 (Φ₂.map k (F y)) (Φ₁.map k y)
    exact (h1.trans (add_le_add le_rfl h2)).trans_eq (by rw [h3]; ac_rfl)
  have hba : pointedRiemannianEDist (I := I) P₂ (F x) (F y) ≤
      pointedRiemannianEDist (I := I) P₁ x y := by
    have hlim := le_of_tendsto_of_tendsto (hΦ₂ (F x) (F y))
      ((hΦ₁ x y).add ((hpair x).add (hpair y))) (Filter.Eventually.of_forall keyA)
    simpa using hlim
  have hab : pointedRiemannianEDist (I := I) P₁ x y ≤
      pointedRiemannianEDist (I := I) P₂ (F x) (F y) := by
    have hlim := le_of_tendsto_of_tendsto (hΦ₁ x y)
      ((hΦ₂ (F x) (F y)).add ((hpair x).add (hpair y))) (Filter.Eventually.of_forall keyB)
    simpa using hlim
  exact le_antisymm hba hab

namespace PointedRiemannianManifold

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) : Prop :=
  letI : TopologicalSpace P₁.M := P₁.topology
  letI : ChartedSpace H P₁.M := P₁.charted
  letI : IsManifold I ∞ P₁.M := P₁.smooth
  letI : T2Space P₁.M := P₁.t2
  letI : TopologicalSpace P₂.M := P₂.topology
  letI : ChartedSpace H P₂.M := P₂.charted
  letI : IsManifold I ∞ P₂.M := P₂.smooth
  exists F : P₁.M ≃ₘ⟮I, I⟯ P₂.M,
    F P₁.basepoint = P₂.basepoint ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P₂.metric F = P₁.metric

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.pointedlyIsometric_refl (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) :
    Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (I := I) P P :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  letI : T2Space P.M := P.t2
  ⟨_root_.Diffeomorph.refl I P.M ∞, rfl,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl (I := I) P.metric⟩

end PointedRiemannianManifold

def RiemannianIsometrySmoothInput (P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) : Prop :=
  letI : TopologicalSpace P₁.M := P₁.topology
  letI : ChartedSpace H P₁.M := P₁.charted
  letI : IsManifold I ∞ P₁.M := P₁.smooth
  letI : T2Space P₁.M := P₁.t2
  letI : TopologicalSpace P₂.M := P₂.topology
  letI : ChartedSpace H P₂.M := P₂.charted
  letI : IsManifold I ∞ P₂.M := P₂.smooth
  forall (F : P₁.M -> P₂.M), Function.Bijective F -> F P₁.basepoint = P₂.basepoint ->
    (forall x y : P₁.M,
      pointedRiemannianEDist (I := I) P₂ (F x) (F y) =
        pointedRiemannianEDist (I := I) P₁ x y) ->
    Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (I := I) P₁ P₂

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.pointedlyIsometric_of_tendsto_source
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    (hinput : RiemannianIsometrySmoothInput (I := I) P₁ P₂)
    {subseq : Nat -> Nat} (Φ₁ : Compactness.Foundations.PointedCGHMaps (I := I) X P₁ subseq)
    (Φ₂ : Compactness.Foundations.PointedCGHMaps (I := I) X P₂ subseq) (F : P₁.M -> P₂.M)
    (hobj : Function.Bijective F) (hbase : F P₁.basepoint = P₂.basepoint)
    (hΦ₁ : forall x y : P₁.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₁.map k y))
      Filter.atTop (nhds (pointedRiemannianEDist (I := I) P₁ x y)))
    (hΦ₂ : forall x y : P₂.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₂.map k x) (Φ₂.map k y))
      Filter.atTop (nhds (pointedRiemannianEDist (I := I) P₂ x y)))
    (hpair : forall x : P₁.M, Filter.Tendsto
      (fun k : Nat =>
        sourceRiemannianEDist (I := I) X (subseq k) 0 (Φ₁.map k x) (Φ₂.map k (F x)))
      Filter.atTop (nhds 0)) :
    Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (I := I) P₁ P₂ :=
  letI : TopologicalSpace P₁.M := P₁.topology
  letI : ChartedSpace H P₁.M := P₁.charted
  letI : IsManifold I ∞ P₁.M := P₁.smooth
  letI : T2Space P₁.M := P₁.t2
  letI : TopologicalSpace P₂.M := P₂.topology
  letI : ChartedSpace H P₂.M := P₂.charted
  letI : IsManifold I ∞ P₂.M := P₂.smooth
  hinput F hobj hbase
    (pointedRiemannianEDist_eq_of_tendsto_source (I := I) Φ₁ Φ₂ F hΦ₁ hΦ₂ hpair)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.PointedlyIdentified
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat} (Φ₁ : Compactness.Foundations.PointedCGHMaps (I := I) X P₁ subseq)
    (Φ₂ : Compactness.Foundations.PointedCGHMaps (I := I) X P₂ subseq) : Prop :=
  letI : TopologicalSpace P₁.M := P₁.topology
  letI : ChartedSpace H P₁.M := P₁.charted
  letI : IsManifold I ∞ P₁.M := P₁.smooth
  letI : T2Space P₁.M := P₁.t2
  letI : TopologicalSpace P₂.M := P₂.topology
  letI : ChartedSpace H P₂.M := P₂.charted
  letI : IsManifold I ∞ P₂.M := P₂.smooth
  exists F : P₁.M ≃ₘ⟮I, I⟯ P₂.M,
    F P₁.basepoint = P₂.basepoint ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P₂.metric F = P₁.metric ∧
      (forall x : P₁.M,
        Filter.Tendsto (fun k : Nat =>
          sourceRiemannianEDist (I := I) X (subseq k) 0
            (Φ₁.map k x) (Φ₂.map k (F x)))
          Filter.atTop (nhds 0))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.pointedlyIdentified_refl
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat} (Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq) :
    Compactness.Foundations.PointedCGHMaps.PointedlyIdentified (I := I) Φ Φ :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  letI : T2Space P.M := P.t2
  ⟨_root_.Diffeomorph.refl I P.M ∞, rfl,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl (I := I) P.metric,
    fun x => by
      have hzero : (fun k : Nat =>
          sourceRiemannianEDist (I := I) X (subseq k) 0
            (Φ.map k x) (Φ.map k ((_root_.Diffeomorph.refl I P.M ∞) x))) = fun _ => 0 := by
        funext k
        exact sourceRiemannianEDist_self (I := I) X (subseq k) 0 (Φ.map k x)
      rw [hzero]
      exact tendsto_const_nhds⟩

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.PointedlyIdentified
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {L₁ L₂ : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat -> Nat} (h₁ : Compactness.Foundations.SmoothCGHConverges (I := I) X L₁ subseq)
    (h₂ : Compactness.Foundations.SmoothCGHConverges (I := I) X L₂ subseq) : Prop :=
  Compactness.Foundations.PointedCGHMaps.PointedlyIdentified (I := I) h₁.spatial.maps h₂.spatial.maps

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.pointedlyIdentified_refl
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} {L : Compactness.Foundations.PointedFlowData (I := I) X.D} {subseq : Nat -> Nat}
    (h : Compactness.Foundations.SmoothCGHConverges (I := I) X L subseq) : h.PointedlyIdentified h :=
  Compactness.Foundations.PointedCGHMaps.pointedlyIdentified_refl (I := I) h.spatial.maps

end Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end DifferentialGeometry

end

noncomputable section
set_option autoImplicit false

universe u uE uH

namespace DifferentialGeometry
namespace Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter
open scoped _root_.Manifold ContDiff _root_.Topology

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.pointedlyIdentified_of_map_eq
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : Nat → Nat}
    (Phi₁ Phi₂ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq)
    (h : ∀ (k : Nat) (x : P.M), Phi₁.map k x = Phi₂.map k x) :
    Phi₁.PointedlyIdentified Phi₂ :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  letI : T2Space P.M := P.t2
  ⟨Diffeomorph.refl I P.M (∞ : WithTop ℕ∞), rfl,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl (I := I) P.metric, fun x => by
      have hzero : (fun k : Nat => sourceRiemannianEDist (I := I) X (subseq k) 0
          (Phi₁.map k x)
          (Phi₂.map k ((Diffeomorph.refl I P.M (∞ : WithTop ℕ∞)) x))) =
          fun _ : Nat => 0 := by
        funext k
        simp only [Diffeomorph.coe_refl, id_eq]
        rw [h k x, sourceRiemannianEDist_self]
      rw [hzero]
      exact tendsto_const_nhds⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.pointedlyIsometric_of_pointedlyIdentified
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P₁ P₂ : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : Nat → Nat}
    (Phi₁ : Compactness.Foundations.PointedCGHMaps (I := I) X P₁ subseq)
    (Phi₂ : Compactness.Foundations.PointedCGHMaps (I := I) X P₂ subseq)
    (h : Phi₁.PointedlyIdentified Phi₂) :
    Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (I := I) P₁ P₂ := by
  obtain ⟨F, hbase, hmetric, _⟩ := h
  exact ⟨F, hbase, hmetric⟩

end Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

theorem arcInterval_carrier_subset_ancient (T : Real) (hT : 0 < T) :
    (arcInterval T).carrier ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
  rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
  exact arcInterval_carrier_subset_Iic T hT

theorem arcInterval_regular_subset_ancient (T : Real) (hT : 0 < T) :
    (arcInterval T).regular ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
  rw [arcInterval_regular hT, DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular]
  exact fun t ht => ht.2

noncomputable def sameManifoldWindowRestrict
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (m : Nat) : PointedFlowData.{u, uE, uH} (I := I) (arcInterval (windowHorizon m)) :=
  L.timeRestrict (arcInterval (windowHorizon m))
    (arcInterval_carrier_subset_ancient (windowHorizon m) (windowHorizon_pos m))
    (arcInterval_regular_subset_ancient (windowHorizon m) (windowHorizon_pos m))

@[simp] theorem sameManifoldWindowRestrict_atTime
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (m : Nat) (t : Real) :
    (sameManifoldWindowRestrict (I := I) L m).atTime t = L.atTime t := rfl

def SameManifoldWindowLimitGlue (Y : SameManifoldFlowSeq.{u, uE, uH} I M)
    (hT : Tendsto Y.horizon atTop atTop) (phi : Nat → Nat)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) : Prop :=
  ∀ m : Nat, Nonempty (SmoothCGHConverges (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
    (sameManifoldWindowRestrict (I := I) L m) (fun k => phi (m + k)))

def SameManifoldWindowSliceGlue (Y : SameManifoldFlowSeq.{u, uE, uH} I M)
    (hT : Tendsto Y.horizon atTop atTop) (phi : Nat → Nat)
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : Prop :=
  ∀ m : Nat, Nonempty (PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m) P
    (fun k => phi (m + k)))

theorem sameManifoldWindowSliceGlue_of_limitGlue
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (phi : Nat → Nat)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (h : SameManifoldWindowLimitGlue Y hT phi L) :
    SameManifoldWindowSliceGlue Y hT phi (L.atTime 0) :=
  fun m => (h m).map fun c => c.spatial.maps

theorem sameManifoldWindowSliceGlue_of_diffeomorphFamily
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (p : M) (g : SmoothRiemannianMetric I M) (phi : Nat → Nat)
    (Phi : Nat → Nat → Diffeomorph I I M M (∞ : WithTop ℕ∞))
    (hbase : ∀ m k : Nat,
      Phi m k p = (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (phi (m + k))) :
    SameManifoldWindowSliceGlue Y hT phi (Y.windowPointedManifold p g) :=
  fun m =>
    ⟨PointedCGHMaps.ofDiffeomorphFamily (I := I)
      (X := Y.toFiniteArcFlowSeq.windowSeq hT m) (P := Y.windowPointedManifold p g)
      (subseq := fun k => phi (m + k)) (fun k => Phi m k) (fun k => hbase m k)⟩

theorem exists_windowSliceLimit_pair_of_diffeomorphFamily
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (p : M) (g : SmoothRiemannianMetric I M) (phi : Nat → Nat)
    (Phi : Nat → Nat → Diffeomorph I I M M (∞ : WithTop ℕ∞))
    (hbase : ∀ m k : Nat,
      Phi m k p = (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (phi (m + k)))
    (m₁ m₂ : Nat) :
    ∃ P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I),
      Nonempty (PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m₁) P
        (fun k => phi (m₁ + k))) ∧
      Nonempty (PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m₂) P
        (fun k => phi (m₂ + k))) :=
  ⟨Y.windowPointedManifold p g,
    sameManifoldWindowSliceGlue_of_diffeomorphFamily Y hT p g phi Phi hbase m₁,
    sameManifoldWindowSliceGlue_of_diffeomorphFamily Y hT p g phi Phi hbase m₂⟩

theorem sameManifoldWindowSliceConvergenceMaps_of_limitGlue
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M)
    (hT : Tendsto Y.horizon atTop atTop) (phi : Nat → Nat) (t : Real)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (h : SameManifoldWindowLimitGlue Y hT phi L) :
    ∀ m : Nat, Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I)
      ((Y.toFiniteArcFlowSeq.windowSeq hT m).atTime t) (L.atTime t) (fun k => phi (m + k))) :=
  fun m => (h m).map fun c => c.spatial.maps.atTimeSlice t

noncomputable def staticLineSameManifoldFlowSeq :
    SameManifoldFlowSeq.{0, 0, 0} 𝓘(Real, Real) Real where
  horizon n := (n : Real) + 1
  horizon_pos n := by positivity
  basepoint _ := 0
  t2TangentBundle := inferInstance
  solution n := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := Real))
  isSolution n := isSolutionOn_const_euclidean_real (arcInterval ((n : Real) + 1))

theorem staticLineSameManifoldFlowSeq_horizon_tendsto :
    Tendsto staticLineSameManifoldFlowSeq.horizon atTop atTop := by
  have h : Tendsto (fun n : Nat => ((n + 1 : Nat) : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [staticLineSameManifoldFlowSeq, Nat.cast_add, Nat.cast_one, add_comm] using h

theorem sameManifoldWindowSliceGlue_staticLine (phi : Nat → Nat) :
    SameManifoldWindowSliceGlue staticLineSameManifoldFlowSeq
      staticLineSameManifoldFlowSeq_horizon_tendsto phi
      (staticLineSameManifoldFlowSeq.windowPointedManifold 0 (euclideanMetric (E := Real))) :=
  sameManifoldWindowSliceGlue_of_diffeomorphFamily staticLineSameManifoldFlowSeq
    staticLineSameManifoldFlowSeq_horizon_tendsto 0 (euclideanMetric (E := Real)) phi
    (fun _ _ => Diffeomorph.refl 𝓘(Real, Real) Real (∞ : WithTop ℕ∞))
    (fun _ _ => rfl)

def SameManifoldWindowLimitUniqueness (Y : SameManifoldFlowSeq.{u, uE, uH} I M)
    (hT : Tendsto Y.horizon atTop atTop) (phi : Nat → Nat) : Prop :=
  ∀ (L₁ L₂ : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
    SameManifoldWindowLimitGlue Y hT phi L₁ → SameManifoldWindowLimitGlue Y hT phi L₂ →
      ∀ m : Nat, Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.PointedlyIsometric (I := I)
        ((sameManifoldWindowRestrict (I := I) L₁ m).atTime 0)
        ((sameManifoldWindowRestrict (I := I) L₂ m).atTime 0))

theorem sameManifoldWindowLimitUniqueness_of_pointedlyIdentified
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (phi : Nat → Nat)
    (h : ∀ (L₁ L₂ : PointedFlowData.{u, uE, uH} (I := I)
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      (c₁ : ∀ m : Nat, SmoothCGHConverges (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
        (sameManifoldWindowRestrict (I := I) L₁ m) (fun k => phi (m + k)))
      (c₂ : ∀ m : Nat, SmoothCGHConverges (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
        (sameManifoldWindowRestrict (I := I) L₂ m) (fun k => phi (m + k))),
      ∀ m : Nat, (c₁ m).spatial.maps.PointedlyIdentified (c₂ m).spatial.maps) :
    SameManifoldWindowLimitUniqueness Y hT phi :=
  fun L₁ L₂ h₁ h₂ m =>
    ⟨PointedCGHMaps.pointedlyIsometric_of_pointedlyIdentified (I := I) _
      _ (h L₁ L₂ (fun m => Classical.choice (h₁ m)) (fun m => Classical.choice (h₂ m)) m)⟩

omit [SigmaCompactSpace M] in
def SameManifoldWindowLimitEquationInput (gInf : Real → SmoothRiemannianMetric I M) : Prop :=
  Nonempty (SameManifoldLimitEquationData (I := I) gInf
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

omit [SigmaCompactSpace M] in
theorem exists_solutionOn_of_sameManifoldWindowLimitEquationInput
    (gInf : Real → SmoothRiemannianMetric I M)
    (h : SameManifoldWindowLimitEquationInput (I := I) gInf) :
    ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M),
      IsSolutionOn (I := I) S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) ∧
        ∀ t : Real, t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier →
          S.metric t = gInf t := by
  obtain ⟨H⟩ := h
  exact ⟨H.solution, H.isSolution, H.agrees⟩

def SameManifoldWindowCanonicalSourceInput
    {X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : Nat → Nat}
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X P subseq)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) F) : Prop :=
  ∀ k : Nat, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) F k

theorem metricSourceConvergesOn_canonicalSourceData_of_input
    {X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : Nat → Nat}
    {F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X P subseq}
    {C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) F}
    (h : SameManifoldWindowCanonicalSourceInput F C) :
    letI : TopologicalSpace P.M := P.topology
    ∀ K : Set P.M, IsCompact K → ∀ p : Nat,
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.metricSourceConvergesOn (I := I) F
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) F) K p := by
  intro K hK p ε hε
  obtain ⟨k0, hk0⟩ := C.converges K hK p ε hε
  exact ⟨k0, fun k hk => by rw [← h k]; exact hk0 k hk⟩

theorem exists_canonicalSourceInput_of_derivNormSupOn
    {X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : Nat → Nat}
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X P subseq)
    (hconv :
      letI : TopologicalSpace P.M := P.topology
      ∀ K : Set P.M, IsCompact K → ∀ p : Nat, ∀ ε : Real, 0 < ε →
        ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) F k).derivNormSupOn
            (I := I) K p < ε) :
    ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) F, SameManifoldWindowCanonicalSourceInput F C :=
  let ⟨C, hC, _⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_metricConvergenceData_canonicalSourceData (I := I) F hconv
  ⟨C, hC⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Neck (MetricComparisonOn)
open scoped _root_.Manifold ContDiff _root_.Topology

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
variable [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def SameManifoldWindowComparisonTowerInput
    (Y : SameManifoldFlowSeq.{u, 0, 0} ThreeModel M)
    (hT : Tendsto Y.horizon atTop atTop) (m : Nat) (phi : Nat → Nat)
    (L : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := ThreeModel)
      ((Y.toFiniteArcFlowSeq.windowSeq hT m).atTime (I := ThreeModel) 0)
      (L.atTime (I := ThreeModel) 0) (fun k => phi (m + k))) : Prop :=
  ∀ K : Set L.M, IsCompact K → ∀ A : Real, 0 < A →
    ∀ order : Nat, ∀ eta : Real, 0 < eta → ∀ᶠ k in Filter.atTop,
      K ⊆ (F.partialDiffeomorph k).source ∧
        Nonempty (MetricComparisonOn (fun s : Real => L.S.metric s)
          (Y.windowMetricFamily (Y.toFiniteArcFlowSeq.windowShift hT m) (phi (m + k)))
          (fun x : L.M => F.map k x) K (Set.Icc (-A) 0) order eta)

theorem eventually_inner_bounds_of_windowComparisonTowerInput
    (Y : SameManifoldFlowSeq.{u, 0, 0} ThreeModel M)
    (hT : Tendsto Y.horizon atTop atTop) (m : Nat) (phi : Nat → Nat)
    (L : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := ThreeModel)
      ((Y.toFiniteArcFlowSeq.windowSeq hT m).atTime (I := ThreeModel) 0)
      (L.atTime (I := ThreeModel) 0) (fun k => phi (m + k)))
    (h : SameManifoldWindowComparisonTowerInput Y hT m phi L F) :
    ∀ K : Set L.M, IsCompact K → ∀ A : Real, 0 < A → ∀ eta : Real, 0 < eta →
      ∀ᶠ k in Filter.atTop, ∀ s : Real, s ∈ Set.Icc (-A) 0 → ∀ y : L.M, y ∈ K →
        ∀ v : TangentSpace ThreeModel y,
          (1 - eta) * (L.S.metric s).inner y v v ≤
              (Y.windowMetricFamily (Y.toFiniteArcFlowSeq.windowShift hT m)
                  (phi (m + k)) s).inner (F.map k y)
                (mfderiv ThreeModel ThreeModel (fun x : L.M => F.map k x) y v)
                (mfderiv ThreeModel ThreeModel (fun x : L.M => F.map k x) y v) ∧
            (Y.windowMetricFamily (Y.toFiniteArcFlowSeq.windowShift hT m)
                (phi (m + k)) s).inner (F.map k y)
              (mfderiv ThreeModel ThreeModel (fun x : L.M => F.map k x) y v)
              (mfderiv ThreeModel ThreeModel (fun x : L.M => F.map k x) y v) ≤
              (1 + eta) * (L.S.metric s).inner y v v := by
  intro K hK A hA eta heta
  filter_upwards [h K hK A hA 0 eta heta] with k hk s hs y hy v
  let C := hk.2.some
  have hp := C.pullback_eq s y hy (fun _ => v)
  have he := C.equivalence s hs y hy v
  rw [hp] at he
  exact he

theorem exists_jet_bound_of_windowComparisonTowerInput
    (Y : SameManifoldFlowSeq.{u, 0, 0} ThreeModel M)
    (hT : Tendsto Y.horizon atTop atTop) (m : Nat) (phi : Nat → Nat)
    (L : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := ThreeModel)
      ((Y.toFiniteArcFlowSeq.windowSeq hT m).atTime (I := ThreeModel) 0)
      (L.atTime (I := ThreeModel) 0) (fun k => phi (m + k)))
    (h : SameManifoldWindowComparisonTowerInput Y hT m phi L F) :
    ∀ K : Set L.M, IsCompact K → ∀ A : Real, 0 < A →
      ∀ order : Nat, ∀ eta : Real, 0 < eta → ∀ᶠ k in Filter.atTop,
        K ⊆ (F.partialDiffeomorph k).source ∧
          ∃ C : MetricComparisonOn (fun s : Real => L.S.metric s)
              (Y.windowMetricFamily (Y.toFiniteArcFlowSeq.windowShift hT m) (phi (m + k)))
              (fun x : L.M => F.map k x) K (Set.Icc (-A) 0) order eta,
            ∀ (a b : Nat), a + 2 * b ≤ order → ∀ s : Real, s ∈ Set.Icc (-A) 0 →
              ∀ y : L.M, y ∈ K →
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := ThreeModel) a (C.jet b s)
                  (L.S.metric s) (L.S.metric s) y ≤ eta := by
  intro K hK A hA order eta heta
  filter_upwards [h K hK A hA order eta heta] with k hk
  exact ⟨hk.1, hk.2.some, fun a b hab s hs y hy => hk.2.some.close a b hab s hs y hy⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
