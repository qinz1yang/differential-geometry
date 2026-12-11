module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Analysis.Order.DiagonalSubsequence

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

namespace Convergence.PointedRiemannianConvergenceMaps

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
@[simp] theorem compSubseq_source
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat) :
    (Φ.compSubseq φ hφ).source k = Φ.source (φ k) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] in
@[simp] theorem ofSeqSubseq_source
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    (Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner)
    (k : Nat) :
    (Φ.ofSeqSubseq f).source k = Φ.source k := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] in
@[simp] theorem ofSubseq_source
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id)
    (k : Nat) :
    (Φ.ofSubseq f).source k = Φ.source k := rfl

end Convergence.PointedRiemannianConvergenceMaps

namespace Convergence.MetricSourceData

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem compSubseq_supOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : MetricSourceData (I := I) Φ (φ k)) (K : Set L.M) (p : Nat) :
    (MetricSourceData.compSubseq (I := I) φ hφ k D).derivNormSupOn (I := I) K p =
      D.derivNormSupOn (I := I) K p := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ofSeqSubseq_supOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner}
    (k : Nat) (D : MetricSourceData (I := I) Φ k)
    (K : Set L.M) (p : Nat) :
    (MetricSourceData.ofSeqSubseq (I := I) f k D).derivNormSupOn (I := I) K p =
      D.derivNormSupOn (I := I) K p := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ofSubseq_supOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id}
    (k : Nat) (D : MetricSourceData (I := I) Φ k)
    (K : Set L.M) (p : Nat) :
    (MetricSourceData.ofSubseq (I := I) f k D).derivNormSupOn (I := I) K p =
      D.derivNormSupOn (I := I) K p := rfl

end Convergence.MetricSourceData

namespace Convergence.MetricConvergenceData

def ofSeqSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner}
    (Cd : MetricConvergenceData (I := I) Φ) :
    MetricConvergenceData (I := I) (Φ.ofSeqSubseq f) where
  domain k := MetricSourceData.ofSeqSubseq (I := I) f k (Cd.domain k)
  converges := by
    intro K hK p ε hε
    simpa only [PointedRiemannianConvergenceMaps.ofSeqSubseq_source,
      MetricSourceData.ofSeqSubseq_supOn] using Cd.converges K hK p ε hε

def ofSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id}
    (Cd : MetricConvergenceData (I := I) Φ) :
    MetricConvergenceData (I := I) (Φ.ofSubseq f) :=
  Cd.ofSeqSubseq f

end Convergence.MetricConvergenceData

namespace Convergence.PointedRiemannianConverges

def ofSeqSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner}
    (C : PointedRiemannianConverges (I := I) (X.subseq f) L inner Φ) :
    PointedRiemannianConverges (I := I) X L (f ∘ inner) (Φ.ofSeqSubseq f) where
  metrics := C.metrics.ofSeqSubseq f

def ofSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id}
    (C : PointedRiemannianConverges (I := I) (X.subseq f) L id Φ) :
    PointedRiemannianConverges (I := I) X L f (Φ.ofSubseq f) :=
  C.ofSeqSubseq f

end Convergence.PointedRiemannianConverges

namespace Convergence.MetricCompactLimit

def ofSeqSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat) (hf : StrictMono f)
    (mc : MetricCompactLimit (I := I) (X.subseq f)) :
    MetricCompactLimit (I := I) X where
  subseq := f ∘ mc.subseq
  strictMono := hf.comp mc.strictMono
  limit := mc.limit
  limit_complete := mc.limit_complete
  maps := mc.maps.ofSeqSubseq f
  convergence := mc.convergence.ofSeqSubseq f

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ofSeqSubseq_subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat) (hf : StrictMono f)
    (mc : MetricCompactLimit (I := I) (X.subseq f)) :
    (mc.ofSeqSubseq f hf).subseq = f ∘ mc.subseq := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ofSeqSubseq_limit
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat) (hf : StrictMono f)
    (mc : MetricCompactLimit (I := I) (X.subseq f)) :
    (mc.ofSeqSubseq f hf).limit = mc.limit := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem compSubseq_subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (mc : MetricCompactLimit (I := I) X)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    (mc.compSubseq φ hφ).subseq = mc.subseq ∘ φ := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem compSubseq_limit
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (mc : MetricCompactLimit (I := I) X)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    (mc.compSubseq φ hφ).limit = mc.limit := rfl

end Convergence.MetricCompactLimit

section AncientWindow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [WeaklyLocallyCompactSpace M]

omit [NeZero (Module.finrank Real E)] in
theorem exists_ancient_window_subsequence
    (hne : Nonempty M)
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (hgLip : ∀ n : ℕ, ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (-(n : ℝ)) 0 → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
        ∀ a : ℕ, a ≤ p → ∀ x : M, x ∈ K →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x ≤ L * |s - t|)
    (hbdd : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ≤ 0 → ∀ q : ℕ,
      ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ k : ℕ, ∀ z : M, z ∈ K →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq (ρ k) t) gRef z ≤ C)
    (hlow : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ≤ 0 → ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v ≤ (gSeq (ρ k) t).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ,
      ∃ gInf : ℝ → SmoothRiemannianMetric I M,
        ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (gSeq (φ k) t) (gInf t) gRef < ε := by
  classical
  refine DifferentialGeometry.Analysis.Order.exists_strictMono_forall
    (fun n φ => ∃ gInf : ℝ → SmoothRiemannianMetric I M,
      ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (gSeq (φ k) t) (gInf t) gRef < ε)
    ?_ ?_ ?_
  · intro n φ hφ
    obtain ⟨e, he, hdense⟩ := DifferentialGeometry.Topology.exists_dense_seq_Icc (beta := -(n : ℝ)) (psiT := 0) (by linarith)
    have hgLip' : ∀ K' : Set M, IsCompact K' → ∀ p : ℕ, ∃ L : ℝ, 0 ≤ L ∧
        ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (-(n : ℝ)) 0 → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
          ∀ a : ℕ, a ≤ p → ∀ x : M, x ∈ K' →
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq (φ k) s) (gSeq (φ k) t) gRef x ≤ L * |s - t| := by
      intro K' hK' p
      obtain ⟨L, hL, hLb⟩ := hgLip n K' hK' p
      exact ⟨L, hL, fun k s hs t ht a ha x hx => hLb (φ k) s hs t ht a ha x hx⟩
    have hbdd' : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
        ∀ q : ℕ, ∀ K' : Set M, IsCompact K' → ∃ C : ℝ, ∀ k : ℕ, ∀ z : M, z ∈ K' →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq ((φ ∘ ρ) k) t) gRef z ≤ C :=
      fun ρ hρ t ht q K' hK' => hbdd (φ ∘ ρ) (hφ.comp hρ) t ht.2 q K' hK'
    have hlow' : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
        ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
          c * gRef.inner x v v ≤ (gSeq ((φ ∘ ρ) k) t).inner x v v :=
      fun ρ hρ t ht => hlow (φ ∘ ρ) (hφ.comp hρ) t ht.2
    obtain ⟨ψ, hψ, gInf, hconv⟩ :=
      DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_in_derivative_sup_norm_on_compacts_uniformly_on_time_interval
        (I := I) hne (-(n : ℝ)) 0 gRef (fun k => gSeq (φ k)) e he hdense hgLip' hbdd' hlow'
    exact ⟨ψ, hψ, gInf, hconv⟩
  · intro n φ ψ hψ hP
    obtain ⟨gInf, hgInf⟩ := hP
    refine ⟨gInf, fun K hK p ε hε => ?_⟩
    obtain ⟨k0, hk0⟩ := hgInf K hK p ε hε
    exact ⟨k0, fun k hk t ht => hk0 (ψ k) (le_trans hk (hψ.id_le k)) t ht⟩
  · intro n φ m hP
    obtain ⟨gInf, hgInf⟩ := hP
    refine ⟨gInf, fun K hK p ε hε => ?_⟩
    obtain ⟨k0, hk0⟩ := hgInf K hK p ε hε
    refine ⟨k0 + m, fun k hk t ht => ?_⟩
    have hmk : m ≤ k := by omega
    have hval := hk0 (k - m) (by omega) t ht
    simpa only [Nat.sub_add_cancel hmk] using hval

end AncientWindow


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
