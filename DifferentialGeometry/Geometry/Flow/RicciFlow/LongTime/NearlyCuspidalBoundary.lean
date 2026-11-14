module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedRestart
public import DifferentialGeometry.Analysis.Calculus.ExponentialSmallness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryTransport

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem eventually_nearlyCuspidalBoundary_of_bufferedPersistentCores {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            (2 * ((B.restart T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        Set.range (trunc (B.restart T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            ((B.restart T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        riemannianClosedBallOf ((B.restart T hT).model i).metric
            ((B.restart T hT).model i).basepoint
            (((B.restart T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc (B.restart T hT) base level two_le j i).inclusion)) →
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart T hT).count,
          Disjoint
            ((fun x => (((realDec (B.restart T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec (B.restart T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast (slices j)
                ((B.restart T hT).toCores.map c (slices j).time (ceil_le_time (B.restart T hT) slices htimes j hj)
                  ((trunc (B.restart T hT) base level two_le j c).inclusion x))) ''
              ((trunc (B.restart T hT) base level two_le j c).core.interior : Set _))) →
        ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
          (Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) (K + 4) w) := by
  intro T hT level two_le hball hcore hlev _hint w hw
  obtain ⟨Dm, hDm, hdiamDm⟩ := truncCusp_diam (B.restart T hT).toCores base
  obtain ⟨ε, hε, hsmall⟩ := small_size hDm hw
  obtain ⟨T₀, hT₀⟩ := B.accuracy_decay ε hε
  refine ⟨⌈T₀⌉₊, fun j hj hN C i hdisj hne => ?_⟩
  have ht := ceil_le_time (B.restart T hT) slices htimes j hj
  have hdecEq := congrFun
    (realDec_eq (B.restart T hT) base level two_le slices htimes hball j hj) C
  have hacc : B.accuracy (slices j).time < ε :=
    hT₀ _ ((Nat.le_ceil T₀).trans (by exact_mod_cast hN) |>.trans (htimes j).le)
  have hpos : 0 < B.accuracy (slices j).time := B.accuracy_pos _ (hT.trans ht)
  have hsm := hsmall _ (level j) hpos hacc (hlev j)
  obtain ⟨N⟩ := ncb_slice (B.restart T hT) ht
    (TruncatedCutData.ofBuffered (B.restart T hT) ht base (level j) (two_le j) (hball j hj))
    (hball j hj)
    (hdom_ofBuffered (B.restart T hT) base level two_le slices htimes hball hcore j hj)
    hDm (hdiamDm _ _ rfl)
    (postStage_eq_sliceStage (slices j)) (slices j).metric
    (postMetric_regularSlice F.observation (slices j)) C _ hdecEq i hdisj hne
  exact ⟨N.weaken hsm⟩

end DifferentialGeometry.RicciFlow.LongTime
