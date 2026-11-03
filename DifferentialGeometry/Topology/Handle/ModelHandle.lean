module

public import DifferentialGeometry.Topology.Attachment.EuclideanSplit
public import DifferentialGeometry.Topology.Handle.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Topology.Handle.ModelHandle

open DifferentialGeometry.Topology.EuclideanSplit

noncomputable section

variable {n k : ℕ}

instance closedCellCompactSpace (k : ℕ) : CompactSpace (ClosedCell k) := by
  let f : ClosedCell k → Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    fun x => ⟨(x : EuclideanSpace ℝ (Fin k)), by
      simpa [Metric.mem_closedBall, dist_eq_norm] using x.2⟩
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → ClosedCell k :=
    fun y => ⟨(y : EuclideanSpace ℝ (Fin k)), by
      have hy : ‖(y : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by
        have hmem : dist (y : EuclideanSpace ℝ (Fin k)) 0 ≤ 1 := y.2
        simpa [dist_eq_norm] using hmem
      exact hy⟩
  let e : ClosedCell k ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := by intro x; apply Subtype.ext; rfl
          right_inv := by intro y; apply Subtype.ext; rfl }
      continuous_toFun := by
        have hcomp : (fun x : ClosedCell k =>
            ((f x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :
              EuclideanSpace ℝ (Fin k))) =
            fun x : ClosedCell k => (x : EuclideanSpace ℝ (Fin k)) := by
          funext x
          rfl
        exact (Topology.IsInducing.subtypeVal.continuous_iff).2 (by
          change Continuous (fun x : ClosedCell k =>
            ((f x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :
              EuclideanSpace ℝ (Fin k)))
          rw [hcomp]
          exact continuous_subtype_val)
      continuous_invFun := by
        have hcomp : (fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 =>
            ((g y : ClosedCell k) : EuclideanSpace ℝ (Fin k))) =
            fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 =>
              (y : EuclideanSpace ℝ (Fin k)) := by
          funext y
          rfl
        exact (Topology.IsInducing.subtypeVal.continuous_iff).2 (by
          change Continuous (fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 =>
            ((g y : ClosedCell k) : EuclideanSpace ℝ (Fin k)))
          rw [hcomp]
          exact continuous_subtype_val) }
  exact e.symm.compactSpace

def modelHandleMap (hk : k ≤ n) (ε r : ℝ) (p : StandardHandle k (n - k)) :
    EuclideanSpace ℝ (Fin n) :=
  recombine hk
    (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
      (p.1 : EuclideanSpace ℝ (Fin k)))
    (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))

theorem modelHandleMap_negPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : StandardHandle k (n - k)) :
    negPart hk (modelHandleMap hk ε r p) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k)) := by
  rw [modelHandleMap, negPart_recombine]

theorem modelHandleMap_posPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : StandardHandle k (n - k)) :
    posPart hk (modelHandleMap hk ε r p) =
      r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) := by
  rw [modelHandleMap, posPart_recombine]

theorem continuous_modelHandleMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) :
    Continuous (modelHandleMap hk ε r) := by
  have hfst : Continuous (fun p : StandardHandle k (n - k) =>
      (p.1 : EuclideanSpace ℝ (Fin k))) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun p : StandardHandle k (n - k) =>
      (p.2 : EuclideanSpace ℝ (Fin (n - k)))) :=
    continuous_subtype_val.comp continuous_snd
  have hnorm : Continuous (fun p : StandardHandle k (n - k) =>
      ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) :=
    (continuous_norm.comp hsnd).pow 2
  have hscale : Continuous (fun p : StandardHandle k (n - k) =>
      Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) :=
    (continuous_const.add (continuous_const.mul hnorm)).sqrt
  have hfirst : Continuous (fun p : StandardHandle k (n - k) =>
      Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k))) := hscale.smul hfst
  have hsecond : Continuous (fun p : StandardHandle k (n - k) =>
      r • (p.2 : EuclideanSpace ℝ (Fin (n - k)))) := hsnd.const_smul r
  have hcomp : Continuous
      ((fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          recombine hk q.1 q.2) ∘ fun p : StandardHandle k (n - k) =>
        (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
            (p.1 : EuclideanSpace ℝ (Fin k)),
          r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) :=
    (continuous_recombine hk).comp (hfirst.prodMk hsecond)
  exact hcomp

theorem modelHandleMap_injective {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε)
    (hr : r ≠ 0) :
    Function.Injective (modelHandleMap hk ε r) := by
  intro p q h
  have hneg := congrArg (negPart hk) h
  have hpos := congrArg (posPart hk) h
  simp only [modelHandleMap_negPart, modelHandleMap_posPart] at hneg hpos
  have hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (q.2 : EuclideanSpace ℝ (Fin (n - k))) :=
    (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r := r) hr) hpos
  have hscale : Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
    rw [hw]
  have hneg' : Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k)) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (q.1 : EuclideanSpace ℝ (Fin k)) := by
    simpa [hscale] using hneg
  have hu : (p.1 : EuclideanSpace ℝ (Fin k)) = (q.1 : EuclideanSpace ℝ (Fin k)) :=
    (smul_right_injective (EuclideanSpace ℝ (Fin k))
      (r := Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
      (by positivity)) hneg'
  exact Prod.ext (Subtype.ext hu) (Subtype.ext hw)

theorem modelHandleMap_isEmbedding {n k : ℕ} (hk : k ≤ n) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) :
    Topology.IsEmbedding (modelHandleMap hk ε r) :=
  (continuous_modelHandleMap hk ε r).isClosedEmbedding
    (modelHandleMap_injective hk ε r hε (ne_of_gt hr)) |>.toIsEmbedding

def modelHandleRoundMap (hk : k ≤ n) (Q : ℝ → ℝ → ℝ) (ε r : ℝ)
    (p : StandardHandle k (n - k)) : EuclideanSpace ℝ (Fin n) :=
  recombine hk
    (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
      (p.1 : EuclideanSpace ℝ (Fin k)))
    ((Real.sqrt (Q (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) /
        ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
      (p.2 : EuclideanSpace ℝ (Fin (n - k))))

theorem modelHandleRoundMap_isEmbedding {n k : ℕ} (hk : k ≤ n) (Q : ℝ → ℝ → ℝ) (ε r : ℝ)
    (hcont : Continuous (modelHandleRoundMap hk Q ε r))
    (hinj : Function.Injective (modelHandleRoundMap hk Q ε r)) :
    Topology.IsEmbedding (modelHandleRoundMap hk Q ε r) :=
  hcont.isClosedEmbedding hinj |>.toIsEmbedding

end

end DifferentialGeometry.Topology.Handle.ModelHandle
