module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Locality

public section

section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {Φ : Foundations.PointedCGHMaps (I := I) X P subseq}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem eventually_bump_metric_inner_eq
    (R : SmoothRiemannianMetric I P.M)
    (bf₁ bf₂ : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ)
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (gSeqExt Φ R bf₁ hsrc i t).inner x v w =
          (gSeqExt Φ R bf₂ hsrc i t).inner x v w := by
  obtain ⟨N₁, hN₁⟩ := bf₁.grow_cover K hK
  obtain ⟨N₂, hN₂⟩ := bf₂.grow_cover K hK
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with i hi
  obtain ⟨U₁, hU₁, hKU₁, hχ₁⟩ := bf₁.chi_one i
  obtain ⟨U₂, hU₂, hKU₂, hχ₂⟩ := bf₂.chi_one i
  let U : TopologicalSpace.Opens P.M :=
    ⟨U₁ ∩ U₂ ∩ Φ.source i, (hU₁.inter hU₂).inter (Φ.source_open i)⟩
  refine ⟨U, U.isOpen, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hKU₁ (hN₁ i ((le_max_left N₁ N₂).trans hi) hx),
      hKU₂ (hN₂ i ((le_max_right N₁ N₂).trans hi) hx)⟩,
      bf₁.grow_subset i (hN₁ i ((le_max_left N₁ N₂).trans hi) hx)⟩
  · intro t x hx v w
    rw [gSeqExt_inner_of_mem Φ R bf₁ hsrc i t x hx.2 v w,
      gSeqExt_inner_of_mem Φ R bf₂ hsrc i t x hx.2 v w,
      hχ₁ x hx.1.1, hχ₂ x hx.1.2]

private theorem metricDerivNorm_eq_of_inner_on_open
    {G₁ G₂ : SmoothRiemannianMetric I P.M} {g R : SmoothRiemannianMetric I P.M}
    {K : Set P.M} {U : Set P.M} (hU : IsOpen U) (hKU : K ⊆ U)
    (hinner : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G₁.inner x v w = G₂.inner x v w)
    (q : ℕ) {x : P.M} (hx : x ∈ K) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q G₂ g R x = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q G₁ g R x := by
  exact DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq (I := I) q G₂ G₁ g R x (by
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy v w
    exact (hinner y hy v w).symm)

private theorem bump_convergence_of_eventually_inner
    (R : SmoothRiemannianMetric I P.M)
    {G₁ G₂ : ℕ → ℝ → SmoothRiemannianMetric I P.M}
    {g : ℝ → SmoothRiemannianMetric I P.M} {a b : ℝ}
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (G₁ i t) (g t) R < ε)
    (hconvPt : ∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q (G₁ i t) (g t) R x < ε)
    (hinner : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧
        ∀ t : ℝ, t ∈ Icc a b → ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G₁ i t).inner x v w = (G₂ i t).inner x v w) :
    (∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (G₂ i t) (g t) R < ε) ∧
    (∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b, ∀ q ≤ p, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q (G₂ i t) (g t) R x < ε) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  constructor
  · intro K hK p ε hε
    obtain ⟨N, hN⟩ := hconv K hK p (ε / 2) (by positivity)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hinner K hK)
    refine ⟨max N J, fun i hi t ht => ?_⟩
    obtain ⟨U, hU, hKU, hUeq⟩ := hJ i ((le_max_right N J).trans hi)
    have hle : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (G₂ i t) (g t) R ≤ ε / 2 := by
      apply DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K p _ _ R (ε / 2) (by positivity)
      intro q hq x hx
      rw [metricDerivNorm_eq_of_inner_on_open hU hKU (hUeq t ht) q hx]
      exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hK hq (G₁ i t) (g t) R (x := x) hx).trans
        (hN i ((le_max_left N J).trans hi) t ht).le
    exact hle.trans_lt (by linarith)
  · intro K hK p ε hε
    obtain ⟨N, hN⟩ := hconvPt K hK p ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hinner K hK)
    refine ⟨max N J, fun i hi t ht q hq x hx => ?_⟩
    obtain ⟨U, hU, hKU, hUeq⟩ := hJ i ((le_max_right N J).trans hi)
    exact (metricDerivNorm_eq_of_inner_on_open hU hKU (hUeq t ht) q hx).trans_lt
      (hN i ((le_max_left N J).trans hi) t ht q hq x hx)

theorem BumpMetricConvergence.change_bump_family
    {R : SmoothRiemannianMetric I P.M}
    {bf₁ : BumpFamily Φ} (bf₂ : BumpFamily Φ)
    {hsrc : SourceIsSigmaCompact Φ}
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {g : ℝ → SmoothRiemannianMetric I P.M} {a b : ℝ}
    (h : BumpMetricConvergence Φ R bf₁ hsrc ρ g a b) :
    BumpMetricConvergence Φ R bf₂ hsrc ρ g a b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinner : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧
        ∀ t : ℝ, t ∈ Icc a b → ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (gSeqExt Φ R bf₁ hsrc (ρ i) t).inner x v w =
            (gSeqExt Φ R bf₂ hsrc (ρ i) t).inner x v w := by
    intro K hK
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (eventually_bump_metric_inner_eq R bf₁ bf₂ hsrc hK)
    filter_upwards [eventually_ge_atTop J] with i hi
    obtain ⟨U, hU, hKU, hUeq⟩ := hJ (ρ i) (hi.trans (hρ.id_le i))
    exact ⟨U, hU, hKU, fun t _ => hUeq t⟩
  obtain ⟨hconv, hconvPt⟩ := bump_convergence_of_eventually_inner R
    (G₁ := fun i t => gSeqExt Φ R bf₁ hsrc (ρ i) t)
    (G₂ := fun i t => gSeqExt Φ R bf₂ hsrc (ρ i) t)
    (g := g) h.convergence h.convergencePt hinner
  exact ⟨hconv, hconvPt⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X Y : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {f g : ℕ → ℕ}
  {Φ : Foundations.PointedCGHMaps (I := I) X P f}
  {Ψ : Foundations.PointedCGHMaps (I := I) Y P g}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem BumpMetricConvergence.congr_source_metric
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Φ} {cg : BumpFamily Ψ}
    {hsrc : SourceIsSigmaCompact Φ}
    {ksrc : SourceIsSigmaCompact Ψ}
    {ρ τ : ℕ → ℕ} (hρ : StrictMono ρ) (hτ : StrictMono τ)
    {gInf : ℝ → SmoothRiemannianMetric I P.M} {a b : ℝ}
    (h : BumpMetricConvergence Φ R bf hsrc ρ gInf a b)
    (hinner : ∀ i t, t ∈ Icc a b → ∀ x : P.M,
      ∀ hx : x ∈ Φ.source (ρ i), ∀ hy : x ∈ Ψ.source (τ i),
      ∀ v w : TangentSpace I x,
        (sourceMetric Φ (ρ i) t).inner ⟨x, hx⟩ v w =
          (sourceMetric Ψ (τ i) t).inner ⟨x, hy⟩ v w) :
    BumpMetricConvergence Ψ R cg ksrc τ gInf a b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinnerCross : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧
        ∀ t : ℝ, t ∈ Icc a b → ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (gSeqExt Φ R bf hsrc (ρ i) t).inner x v w =
            (gSeqExt Ψ R cg ksrc (τ i) t).inner x v w := by
    intro K hK
    obtain ⟨N, hN⟩ := bf.grow_cover K hK
    obtain ⟨J, hJ⟩ := cg.grow_cover K hK
    filter_upwards [eventually_ge_atTop (max N J)] with i hi
    obtain ⟨U, hU, hKU, hχ⟩ := bf.chi_one (ρ i)
    obtain ⟨V, hV, hKV, hη⟩ := cg.chi_one (τ i)
    let W : TopologicalSpace.Opens P.M :=
      ⟨(U ∩ Φ.source (ρ i)) ∩ (V ∩ Ψ.source (τ i)),
        (hU.inter (Φ.source_open (ρ i))).inter (hV.inter (Ψ.source_open (τ i)))⟩
    refine ⟨W, W.isOpen, ?_, ?_⟩
    · intro x hx
      have hxρ := hN (ρ i) (((le_max_left N J).trans hi).trans (hρ.id_le i)) hx
      have hxτ := hJ (τ i) (((le_max_right N J).trans hi).trans (hτ.id_le i)) hx
      exact ⟨⟨hKU hxρ, bf.grow_subset (ρ i) hxρ⟩,
        ⟨hKV hxτ, cg.grow_subset (τ i) hxτ⟩⟩
    · intro t ht x hx v w
      rw [gSeqExt_inner_of_mem Φ R bf hsrc (ρ i) t x hx.1.2 v w,
        gSeqExt_inner_of_mem Ψ R cg ksrc (τ i) t x hx.2.2 v w,
        hχ x hx.1.1, hη x hx.2.1]
      simpa using hinner i t ht x hx.1.2 hx.2.2 v w
  obtain ⟨hconv, hconvPt⟩ := bump_convergence_of_eventually_inner R
    (G₁ := fun i t => gSeqExt Φ R bf hsrc (ρ i) t)
    (G₂ := fun i t => gSeqExt Ψ R cg ksrc (τ i) t)
    (g := gInf) h.convergence h.convergencePt hinnerCross
  exact ⟨hconv, hconvPt⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

end

end
