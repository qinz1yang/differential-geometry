module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.Window


open scoped _root_.Manifold ContDiff _root_.Topology
open Filter
open DifferentialGeometry.Geometry.Curvature

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [WeaklyLocallyCompactSpace M]

theorem exists_ancient_locally_uniform_subsequence
    (hne : Nonempty M)
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (hgLip : ∀ n : ℕ, ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (-(n : ℝ)) 0 → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
        ∀ a : ℕ, a ≤ p → ∀ x : M, x ∈ K →
        metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x ≤ L * |s - t|)
    (hbdd : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ≤ 0 → ∀ q : ℕ,
      ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ k : ℕ, ∀ z : M, z ∈ K →
        Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq (ρ k) t) gRef z ≤ C)
    (hlow : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ t : ℝ, t ≤ 0 → ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v ≤ (gSeq (ρ k) t).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : ℝ → SmoothRiemannianMetric I M,
      ∀ n : ℕ, ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) 0 →
          metricDerivNormSupOn (I := I) K p (gSeq (φ k) t) (gInf t) gRef < ε := by
  classical
  obtain ⟨φ, hφ, hW⟩ := Compactness.CheegerGromov.Pointed.exists_ancient_window_subsequence (I := I) hne gSeq gRef hgLip hbdd hlow
  choose G hG using hW
  have hAt : ∀ t : ℝ, t ≤ 0 → ∃ g : SmoothRiemannianMetric I M,
      ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x : M, x ∈ K →
          metricDerivNorm (I := I) a (gSeq (φ k) t) g gRef x < ε := by
    intro t ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -t ≤ (n : ℝ) := exists_nat_ge (-t)
    refine ⟨G n t, fun K hK p ε hε => ?_⟩
    obtain ⟨k0, hk0⟩ := hG n K hK p ε hε
    refine ⟨k0, fun k hk a ha x hx => ?_⟩
    have hmem : t ∈ Set.Icc (-(n : ℝ)) 0 := ⟨by linarith, ht⟩
    exact lt_of_le_of_lt
      (Convergence.CovariantDerivative.derivNorm_le_sup (I := I) (a := a) (p := p) hK ha (gSeq (φ k) t) (G n t) gRef hx)
      (hk0 k hk t hmem)
  let gInf : ℝ → SmoothRiemannianMetric I M := fun t =>
    if ht : t ≤ 0 then Classical.choose (hAt t ht) else gRef
  have hgInf : ∀ (t : ℝ) (ht : t ≤ 0), ∀ K : Set M, IsCompact K → ∀ p : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ a : ℕ, a ≤ p → ∀ x : M, x ∈ K →
        metricDerivNorm (I := I) a (gSeq (φ k) t) (gInf t) gRef x < ε := by
    intro t ht K hK p ε hε
    have h := Classical.choose_spec (hAt t ht) K hK p ε hε
    simpa only [gInf, dite_eq_left ht] using h
  have huniq : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (-(n : ℝ)) 0 → G n t = gInf t := by
    intro n t ht
    refine metric_ext_inner (I := I) (G n t) (gInf t) (fun x => ?_)
    refine ContinuousLinearMap.ext (fun v => ?_)
    refine ContinuousLinearMap.ext (fun w => ?_)
    have h1 : Filter.Tendsto (fun k => (gSeq (φ k) t).inner x v w) Filter.atTop
        (nhds ((G n t).inner x v w)) := by
      exact metricCInf_inner (I := I) (fun k => gSeq (φ k) t) (G n t) gRef
        (fun K hK p ε hε => by
          obtain ⟨k0, hk0⟩ := hG n K hK p ε hε
          exact ⟨k0, fun k hk => hk0 k hk t ht⟩) x v w
    have h2 : Filter.Tendsto (fun k => (gSeq (φ k) t).inner x v w) Filter.atTop
        (nhds ((gInf t).inner x v w)) := by
      refine metricCInf_inner (I := I) (fun k => gSeq (φ k) t) (gInf t) gRef ?_ x v w
      intro K hK p ε hε
      obtain ⟨k0, hk0⟩ := hgInf t ht.2 K hK p (ε / 2) (by positivity)
      refine ⟨k0, fun k hk => ?_⟩
      have hb : metricDerivNormSupOn (I := I) K p (gSeq (φ k) t) (gInf t) gRef ≤ ε / 2 :=
        Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K p (gSeq (φ k) t) (gInf t) gRef (ε / 2)
          (by positivity) (fun a ha x' hx' => le_of_lt (hk0 k hk a ha x' hx'))
      linarith
    exact tendsto_nhds_unique h1 h2
  refine ⟨φ, hφ, gInf, fun n K hK p ε hε => ?_⟩
  obtain ⟨k0, hk0⟩ := hG n K hK p ε hε
  exact ⟨k0, fun k hk t ht => by simpa only [huniq n t ht] using hk0 k hk t ht⟩


end DifferentialGeometry.Geometry.Metric.Convergence.Window

namespace DifferentialGeometry.Geometry.Metric.Convergence.Window


open Filter
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]

structure AncientMetricSubsequence
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  subseq : Nat → Nat
  strictMono : StrictMono subseq
  limit : Real → SmoothRiemannianMetric I M
  converges : ∀ (n : Nat) (K : Set M), IsCompact K → ∀ (p : Nat) (ε : Real), 0 < ε →
    ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k → ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
      metricDerivNormSupOn (I := I) K p (gSeq (subseq k) t) (limit t) gRef < ε

namespace AncientMetricSubsequence

noncomputable def comp {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (h : AncientMetricSubsequence (I := I) gSeq gRef) (ψ : Nat → Nat) (hψ : StrictMono ψ) :
    AncientMetricSubsequence (I := I) gSeq gRef where
  subseq := h.subseq ∘ ψ
  strictMono := h.strictMono.comp hψ
  limit := h.limit
  converges := by
    intro n K hK p ε hε
    obtain ⟨k0, hk0⟩ := h.converges n K hK p ε hε
    exact ⟨k0, fun k hk t ht => hk0 (ψ k) (le_trans hk (hψ.id_le k)) t ht⟩

end AncientMetricSubsequence

end DifferentialGeometry.Geometry.Metric.Convergence.Window
