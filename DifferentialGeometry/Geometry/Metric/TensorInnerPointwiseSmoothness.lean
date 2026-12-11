module

public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Riemannian

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric


open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.PointwiseInner
open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartTensorInnerPointwise_0s_jointContMDiffOn_ofOrder
    {N : WithTop ℕ∞} (hN : N ≤ (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M) (α : M) {T : ℝ} :
    ∀ (n : ℕ)
    (TT SS : M × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (_hT : ∀ φ : Fin n → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
        (fun p : M × ℝ => (TT p) (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T))
    (_hS : ∀ φ : Fin n → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
        (fun p : M × ℝ => (SS p) (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
        (fun p : M × ℝ =>
          chartTensorInnerPointwise0s (I := I) (M := M) n g α p.1 (TT p) (SS p))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
  intro n
  induction n with
  | zero =>
      intro TT SS hT hS
      have heq : (fun p : M × ℝ =>
          chartTensorInnerPointwise0s (I := I) (M := M) 0 g α p.1 (TT p) (SS p)) =
          fun p : M × ℝ =>
            ((TT p) (fun i => Fin.elim0 i)) * ((SS p) (fun i => Fin.elim0 i)) := by
        funext p
        rw [chartTensorInnerPointwise_0s_zero]
      rw [heq]
      have hT0 := hT (fun i : Fin 0 => Fin.elim0 i)
      have hS0 := hS (fun i : Fin 0 => Fin.elim0 i)
      have hempty :
          (fun k : Fin 0 => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))
            = (fun i : Fin 0 => (Fin.elim0 i : E)) := by
        funext i; exact Fin.elim0 i
      have hT_smooth :
          ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
            (fun p : M × ℝ => (TT p) (fun i => Fin.elim0 i))
            ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
        have : (fun p : M × ℝ => (TT p) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun p : M × ℝ => (TT p)
              (fun k : Fin 0 => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext p; congr 1; rw [hempty]
        rw [this]; exact hT0
      have hS_smooth :
          ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
            (fun p : M × ℝ => (SS p) (fun i => Fin.elim0 i))
            ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
        have : (fun p : M × ℝ => (SS p) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun p : M × ℝ => (SS p)
              (fun k : Fin 0 => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext p; congr 1; rw [hempty]
        rw [this]; exact hS0
      exact hT_smooth.mul hS_smooth
  | succ n ih =>
      intro TT SS hT hS
      have heq : (fun p : M × ℝ =>
          chartTensorInnerPointwise0s (I := I) (M := M) (n + 1) g α p.1 (TT p) (SS p)) =
          fun p : M × ℝ =>
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p.1)⁻¹ i j *
                  chartTensorInnerPointwise0s (I := I) (M := M) n g α p.1
                    ((TT p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                    ((SS p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
        funext p
        rw [chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine contMDiffOn_finsetSum (fun i _ => ?_)
      refine contMDiffOn_finsetSum (fun j _ => ?_)
      refine ContMDiffOn.mul ?_ ?_
      · have hinv := chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j
        have hbase_eq : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
          trivializationAt_baseSet_eq_chartAt_source (I := I) α
        rw [hbase_eq] at hinv
        exact (hinv.of_le hN).comp contMDiffOn_fst (fun p hp => hp.1)
      · refine ih
            (fun p : M × ℝ => (TT p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (fun p : M × ℝ => (SS p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
            ?_ ?_
        · intro ψ
          set ψ' : Fin (n + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) i ψ with hψ'
          have heq' :
              (fun p : M × ℝ => ((TT p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
                = fun p : M × ℝ =>
                    (TT p) (fun k : Fin (n + 1) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext p
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · simp [hψ']
            · intro k'; simp [hψ']
          rw [heq']
          exact hT ψ'
        · intro ψ
          set ψ' : Fin (n + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) j ψ with hψ'
          have heq' :
              (fun p : M × ℝ => ((SS p).curryLeft ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
                  (fun k : Fin n => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
                = fun p : M × ℝ =>
                    (SS p) (fun k : Fin (n + 1) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext p
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · simp [hψ']
            · intro k'; simp [hψ']
          rw [heq']
          exact hS ψ'

theorem tensorInnerPointwise_jointContMDiffOn
    {N : WithTop ℕ∞} (hN : N ≤ (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {T : ℝ}
    (A B : ∀ p : M × ℝ, TensorRSSpace r s I p.1)
    (hA : ∀ φ : Fin (r + s) → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
        (fun p : M × ℝ =>
          loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (A p))
            (fun k : Fin (r + s) =>
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T))
    (hB : ∀ φ : Fin (r + s) → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
        (fun p : M × ℝ =>
          loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (B p))
            (fun k : Fin (r + s) =>
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
      (fun p : M × ℝ =>
        tensorInnerPointwise (I := I) (M := M) g r s p.1
          (TensorRSSpace.toModel (A p)) (TensorRSSpace.toModel (B p)))
      ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
  have hbridge : ∀ p ∈ (chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T,
      tensorInnerPointwise (I := I) (M := M) g r s p.1
          (TensorRSSpace.toModel (A p)) (TensorRSSpace.toModel (B p)) =
        chartTensorInnerPointwise0s (I := I) (M := M) (r + s) g α p.1
          (loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (A p)))
          (loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (B p))) := by
    rintro ⟨y, u⟩ ⟨hy, _⟩
    have hb : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source (I := I) α]
      exact hy
    rw [tensorInnerPointwise_bridge_identity (I := I) (M := M) g α r s hb,
      chartTensorInnerPointwise_apply]
  refine ContMDiffOn.congr ?_ hbridge
  exact chartTensorInnerPointwise_0s_jointContMDiffOn_ofOrder (I := I) (M := M) hN g α (r + s)
    (fun p => loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (A p)))
    (fun p => loweredCompose (I := I) (M := M) g r s α p.1 (TensorRSSpace.toModel (B p)))
    hA hB


end DifferentialGeometry.Geometry.Metric
