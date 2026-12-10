module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology
open TopologicalSpace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.opensSigmaCompactWindowTransfer {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)

theorem abs_derivWithin_scalar_le_of_local_flow_limit_of_shrinking_sliver_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    {T : ℝ} (hT : 0 < T) {c τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hcτ : ∀ k, c k < τ k)
    (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)))
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite) {q Ctime : ℝ}
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-τ k) 0, s ∉ E n →
      ∀ z : W k n, q < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2) :
    ∀ t ∈ Ioo (-T) 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        16 * max Ctime 0 * metricScalarAt (G t) x ^ 2 := by
  intro t ht x hxq
  obtain ⟨k₁, hk₁⟩ := hVcover x
  obtain ⟨l, hl⟩ := hcT t ⟨ht.1, ht.2.le⟩
  set k := max k₁ l with hk_def
  have hxk : x ∈ V k := hVmono (le_max_left _ _) hk₁
  have htk : -c k < t := lt_of_le_of_lt (neg_le_neg (hcmono (le_max_right k₁ l))) hl
  have hckτ := hcτ k
  have hmin : -t < min T (c k) := lt_min (by linarith [ht.1]) (by linarith)
  set T' := (-t + min T (c k)) / 2 with hT'_def
  have hT'pos : 0 < T' := by
    have hsum : 0 < -t + min T (c k) := by linarith [hmin, ht.2]
    rw [hT'_def]
    exact half_pos hsum
  have hT'leT : T' ≤ T := by
    have hle : min T (c k) ≤ T := min_le_left _ _
    rw [hT'_def]
    linarith
  have hT'leck : T' ≤ c k := by
    have hle : min T (c k) ≤ c k := min_le_right _ _
    rw [hT'_def]
    linarith
  have htT' : t ∈ Ioo (-T') 0 := by
    constructor
    · rw [hT'_def]
      linarith
    · exact ht.2
  have hsubT : Ioo (-T') 0 ⊆ Ioo (-T) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1, hT'leT], hs.2⟩
  have hsubck : Ioo (-T') 0 ⊆ Ioo (-c k) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1, hT'leck], hs.2⟩
  let _ : SigmaCompactSpace (V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (V k).isOpen)
  let xk : V k := ⟨x, hxk⟩
  let seq : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (V k) := fun i s =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  let F : ℕ → ℝ → ℝ := fun i s => metricScalarAt (seq i s) xk
  have hlim : ∀ s ∈ Icc (-c k) 0,
      Tendsto (fun i => F i s) atTop (𝓝 (metricScalarAt (G s) x)) := by
    intro s hs
    have hcp : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {xk} 2 (fun i => seq i s) ((G s).restrictOpen (V k))
        (P.metric.restrictOpen (V k)) := by
      intro η hη
      obtain ⟨j₀, hj₀⟩ := hconv k {xk} isCompact_singleton 2 η hη
      refine ⟨j₀, fun i hi => ?_⟩
      obtain ⟨hi', hb⟩ := hj₀ i hi
      change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn {xk} 2 (if hi : N k ≤ ψ i then _ else _) _ _ < η
      rw [dite_eq_left hi']
      exact hb s hs
    have hu := (hcp.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
      (mem_singleton xk)
    rwa [RicciRestriction.metricScalarAt_restrictOpen] at hu
  have hFeq : ∀ i (hi : N k ≤ ψ i) (s : ℝ),
      F i s = metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) := by
    intro i hi s
    change metricScalarAt (if hi : N k ≤ ψ i then _ else _) xk = _
    rw [dite_eq_left hi, metricScalarAt_localPull]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hsolψ : ∀ᶠ i in atTop, IsSolutionOn ({ metric := h k (f (ψ i)) } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (ψ i)))) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)) :=
    hfψ.eventually (hsol k)
  have hhi : ∀ᶠ i in atTop, N k ≤ ψ i :=
    hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))
  have hconv' : ∀ s ∈ Ioo (-T') 0,
      Tendsto (fun i => F i s) atTop (𝓝 (metricScalarAt (G s) x)) := by
    intro s hs
    exact hlim s ⟨(hsubck hs).1.le, hs.2.le⟩
  have hdiff' : ∀ᶠ i in atTop, ∀ s ∈ Ioo (-T') 0,
      DifferentiableAt ℝ (F i) s := by
    filter_upwards [hsolψ, hhi] with i hsi hhii
    intro s hs
    have hsτ : s ∈ Ioo (-τ k) 0 := ⟨by linarith [hT'leck, hs.1, hckτ], hs.2⟩
    have hfi : F i =
        fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk) :=
      funext (hFeq i hhii)
    rw [hfi]
    have h := hsi.scalarTime (K := Ioo (-τ k) 0) (t := s) hsτ
      (fun u hu => ⟨hu.1.le, hu.2.le⟩) (φ k (ψ i) hhii xk)
    exact h.differentiableAt (Ioo_mem_nhds hsτ.1 hsτ.2)
  have hderψ : ∀ᶠ i in atTop,
      ∀ s ∈ Ioo (-τ k) 0, s ∉ E (f (ψ i)) →
        ∀ z : W k (f (ψ i)), q < metricScalarAt (h k (f (ψ i)) s) z →
          |derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k (f (ψ i)) s) z ^ 2 :=
    hfψ.eventually (hderiv k)
  have hderiv' : ∀ᶠ i in atTop,
      ∀ s ∈ Ioo (-T') 0, s ∉ E (f (ψ i)) → q < F i s →
        |deriv (F i) s| ≤ Ctime * (F i s) ^ 2 := by
    filter_upwards [hsolψ, hderψ, hhi] with i hsi hdi hhii
    intro s hs hsE hq
    have hsτ : s ∈ Ioo (-τ k) 0 := ⟨by linarith [hT'leck, hs.1, hckτ], hs.2⟩
    have hfi : F i =
        fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk) :=
      funext (hFeq i hhii)
    have hdm : DifferentiableAt ℝ
        (fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk)) s := by
      have h := hsi.scalarTime (K := Ioo (-τ k) 0) (t := s) hsτ
        (fun u hu => ⟨hu.1.le, hu.2.le⟩) (φ k (ψ i) hhii xk)
      exact h.differentiableAt (Ioo_mem_nhds hsτ.1 hsτ.2)
    have hd : DifferentiableAt ℝ (fun v => F i v) s := by
      rw [hfi]
      exact hdm
    have hderEq : deriv (fun v => F i v) s =
        derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v)
          (φ k (ψ i) hhii xk)) (Iic s) s := by
      rw [hfi]
      exact (hdm.derivWithin (uniqueDiffWithinAt_Iic s)).symm
    have hq' : q < metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hhii xk) := by
      rw [← hFeq i hhii s]
      exact hq
    rw [hderEq]
    simpa only [hFeq i hhii s] using
      hdi s hsτ hsE (φ k (ψ i) hhii xk) hq'
  have hf0 : DifferentiableOn ℝ (fun s => metricScalarAt (G s) x) (Ioo (-T') 0) := by
    intro s hs
    have hsT : s ∈ Ioo (-T) 0 := hsubT hs
    have h := hG.scalarTime (K := Ioo (-T) 0) (t := s) hsT
      (fun u hu => ⟨hu.1, hu.2.le⟩) x
    exact (h.differentiableAt (Ioo_mem_nhds hsT.1 hsT.2)).differentiableWithinAt
  exact DifferentialGeometry.Analysis.abs_derivWithin_le_of_eventually_abs_deriv_le_sq
    (f := F) (f₀ := fun s => metricScalarAt (G s) x)
    (E := fun i => E (f (ψ i))) (ζ := fun i => ζ (f (ψ i)))
    (C := Ctime) (q := q) (T := T')
    hconv' (fun i => hE (f (ψ i))) (hζ.comp hfψ) hdiff' hderiv' hf0
    t htT' hxq

end DifferentialGeometry.RicciFlow.Surgery.Topology
