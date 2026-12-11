module

public import DifferentialGeometry.Topology.Morse.RegularLevel.OutwardFieldIsotopy
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound
public import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CoreIsotopyGeometry
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Geometry.Geodesic.Convergence.PushedCollarMargin
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.VectorField.OpenSubtypePullback
public import DifferentialGeometry.Topology.VectorField.Transport
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.UniformCollarTransfer
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FiniteCollarMargins
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Comparison.CoreEnclosure
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.InducedMetric
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.SmoothComparisonMaps
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology NNReal

section CollarCoreIsotopyFolded

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Convergence
open DifferentialGeometry.Geometry.Operator

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem eventually_core_isotopy_of_collar_margin
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {D : Set N} (hDc : IsClosed D)
    (hin : Metric.closedBall (n : N) (1 / 2) ⊆ interior D)
    (hout : D ⊆ Metric.ball (n : N) 2)
    {W O : Set N} (hW : IsOpen W) (hfrW : frontier D ⊆ W) (hWcpt : IsCompact (closure W))
    (hWnear : closure W ⊆ (Metric.ball (n : N) 3 \ {(n : N)}) ∩ O) (hO : IsOpen O)
    (V : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) O)
    (hdef : ∀ q ∈ frontier D, ∃ L : Set N, IsOpen L ∧ q ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ D ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (V q))
    {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hVB : ∀ q ∈ closure W, g.inner q (V q) (V q) ≤ B ^ 2)
    (hdir : ∀ q ∈ closure W, ∀ v ∈ Comparison.Soul.inwardMinimizingDirections g hNorm (n : N) q,
      g.inner q (V q) v ≤ -(2 * α))
    {ε : ℝ≥0} (hε1 : (ε : ℝ) < 1) (hεB : (ε : ℝ) * (2 * B) < α)
    (η : ∀ i, M i → ℝ) (e : ℕ → ℝ)
    (hη : ∀ᶠ i in atTop, e i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < e i) ∧
      LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
      ∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
            (gradientFun (I := I) (gSeq i) (η i) x)) :
    ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ Hs : ℝ → Diffeomorph I I (M i) (M i) ∞,
      Hs 0 = Diffeomorph.refl I (M i) ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => Hs q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => (Hs q.1).symm q.2) ∧
      (∃ S : Set (M i), IsCompact S ∧ S ⊆ η i ⁻¹' Ioo (1 / 8) 3 ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      Hs 1 '' ((j i : U → M i) '' (Subtype.val ⁻¹' D)) = {x | η i x ≤ ρ} := by
  let hInf := g.restrictOpen U
  have hd (x y : N) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hNorm, ← IsRiemannianManifold.out (I := I)]
  have hWU : closure W ⊆ (U : Set N) := fun x hx =>
    hbuffer (Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 10)
      ((hWnear hx).1.1)))
  let C : Set U := Subtype.val ⁻¹' closure W
  have hC : IsCompact C := by
    change IsCompact (Subtype.val ⁻¹' closure W : Set U)
    rw [Subtype.isCompact_iff,
      image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hWU hx⟩, rfl⟩)]
    exact hWcpt
  have hCnear : ∀ q ∈ C, (q : N) ∈ Metric.ball (n : N) 3 := fun q hq => (hWnear hq).1.1
  have hCaway : ∀ q ∈ C, (q : N) ≠ (n : N) := fun q hq => (hWnear hq).1.2
  let V' : (x : U) → TangentSpace I x := fun x => V x
  have hV' : ContMDiffOn I I.tangent ∞ (fun x : U => (⟨x, V' x⟩ : TangentBundle I U))
      (Subtype.val ⁻¹' O) := DifferentialGeometry.Topology.VectorField.contMDiffOn_restrict_tangentSection I U hO hV
  have hV'C : ContinuousOn (fun x : U => (⟨x, V' x⟩ : TangentBundle I U)) C :=
    hV'.continuousOn.mono (fun x hx => (hWnear hx).2)
  have hmargin := eventually_pushed_field_collar_margin g hNorm U n hbuffer hSeq gSeq hSeqNorm
    j hj hmetric hconv hC hCnear hCaway V' hV'C hα hB (fun q hq => hVB q hq)
    (fun q hq v hv => hdir q hq v hv)
  have hK := bufferedOpen_native_closedBall_compact g hNorm U n hbuffer
  have hq10 := (metricCPConvergenceOn_zero_of_one hK (hconv _ hK)).eventually_quadratic_bounds
    hK (by norm_num : (0 : ℝ) < 1 / 20)
  have hinU : riemannianClosedBallOf hInf n (1 / 2) ⊆
      interior (Subtype.val ⁻¹' D : Set U) := by
    intro z hz
    apply preimage_interior_subset_interior_preimage continuous_subtype_val
    apply hin
    have hle : riemannianEDistOf g (n : N) (z : N) ≤ ENNReal.ofReal (1 / 2) :=
      (riemannianEDistOf_le_restrictOpen g U n z).trans hz
    rw [hd, edist_dist] at hle
    rw [Metric.mem_closedBall, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hle
  have houtU : (Subtype.val ⁻¹' D : Set U) ⊆ riemannianBallOf hInf n 2 := by
    intro z hz
    have hz2 : (z : N) ∈ Metric.ball (n : N) 2 := hout hz
    have hz3 : (z : N) ∈ Metric.ball (n : N) 3 :=
      _root_.Metric.ball_subset_ball (by norm_num) hz2
    change riemannianEDistOf hInf n z < ENNReal.ofReal 2
    rw [bufferedOpen_restricted_edist_eq g hNorm U n z hbuffer hz3, edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2
    simpa only [Metric.mem_ball, dist_comm] using hz2
  have hfrU : frontier (Subtype.val ⁻¹' D : Set U) ⊆ Subtype.val ⁻¹' W := fun x hx =>
    hfrW (continuous_subtype_val.frontier_preimage_subset D hx)
  have hnU : n ∉ (Subtype.val ⁻¹' W : Set U) := fun h =>
    (hWnear (subset_closure h)).1.2 rfl
  have hdefU := DifferentialGeometry.restrict_local_defining_functions U V hdef
  filter_upwards [hmargin, hq10, hη] with i hm hq ⟨he, hclose, hlip, Wi, hWi, hCWi, hηWi, hgrad⟩
    ρ hρ
  have hsrc : riemannianClosedBallOf hInf n 10 ⊆ (j i).source := by
    rw [hj i]
    exact subset_univ _
  refine exists_model_core_collar_isotopy (N := U) hInf (gSeq i) (hSeqNorm i) (j i) n
    (lam := 1 / 20) (by norm_num) (by norm_num) hK hsrc ?_ ?_ hε1 he hclose hlip hWi hCWi
    hηWi hgrad (hDc.preimage continuous_subtype_val) hinU houtU
    (hW.preimage continuous_subtype_val) hfrU hnU V'
    (hV'.mono (fun x hx => (hWnear (subset_closure hx)).2)) hdefU (B := 2 * B) ?_ ?_ hεB hρ
  · intro z hz v
    have h1 := (hq z hz v).1
    rw [hmetric i z v v] at h1
    have h0 : 0 ≤ hInf.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hInf.pos z v hv).le
    nlinarith
  · intro z hz v
    have h1 := (hq z hz v).2
    rw [hmetric i z v v] at h1
    have h0 : 0 ≤ hInf.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hInf.pos z v hv).le
    nlinarith
  · rintro x ⟨q, ⟨hqW, -⟩, rfl⟩
    rw [modelPushedField_apply (j i) V' ((hj i).symm ▸ mem_univ q)]
    exact (hm q (subset_closure hqW)).1
  · rintro x ⟨q, ⟨hqW, -⟩, rfl⟩ u hu
    rw [modelPushedField_apply (j i) V' ((hj i).symm ▸ mem_univ q)]
    exact (hm q (subset_closure hqW)).2 u hu

theorem exists_collar_constants_core_isotopy
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {D : Set N} (hDc : IsCompact D)
    (hin : Metric.closedBall (n : N) (1 / 2) ⊆ interior D)
    (hout : D ⊆ Metric.ball (n : N) 2)
    {O : Set N} (hO : IsOpen O) (hDO : frontier D ⊆ O)
    (V : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) O)
    (hdef : ∀ q ∈ frontier D, ∃ L : Set N, IsOpen L ∧ q ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ D ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (V q))
    (hneg : ∀ q ∈ frontier D, ∀ v ∈ Comparison.Soul.inwardMinimizingDirections g hNorm (n : N) q,
      g.inner q (V q) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ W : Set N, IsOpen W ∧ frontier D ⊆ W ∧
      (∀ᶠ i in atTop, ∀ q ∈ (Subtype.val ⁻¹' W : Set U),
        √((gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q))
            (mfderiv I I (j i : U → M i) q (V q))) ≤ 2 * B ∧
        ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (gSeq i) (hSeqNorm i) (j i n) (j i q),
          (gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q)) w ≤ -α) ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 → (ε : ℝ) * (2 * B) < α →
      ∀ (η : ∀ i, M i → ℝ) (e : ℕ → ℝ),
      (∀ᶠ i in atTop, e i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < e i) ∧
        LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
        ∃ Wi : Set (M i), IsOpen Wi ∧
          (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
          ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
            (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
              (gradientFun (I := I) (gSeq i) (η i) x)) →
      ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ Hs : ℝ → Diffeomorph I I (M i) (M i) ∞,
        Hs 0 = Diffeomorph.refl I (M i) ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => Hs q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => (Hs q.1).symm q.2) ∧
        (∃ S : Set (M i), IsCompact S ∧ S ⊆ η i ⁻¹' Ioo (1 / 8) 3 ∧
          ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
        Hs 1 '' ((j i : U → M i) '' (Subtype.val ⁻¹' D)) = {x | η i x ≤ ρ} := by
  have hfrD : frontier D ⊆ D := hDc.isClosed.frontier_subset
  have hnD : (n : N) ∉ frontier D := fun h =>
    h.2 (hin (Metric.mem_closedBall_self (by norm_num)))
  have hC₀n : frontier D ⊆ Metric.ball (n : N) 3 \ {(n : N)} := fun x hx =>
    ⟨_root_.Metric.ball_subset_ball (by norm_num) (hout (hfrD hx)),
      fun h => hnD (by rw [mem_singleton_iff] at h; rwa [← h])⟩
  obtain ⟨α, B, hα, hB, W, hW, hfrW, hWcpt, hWsub, hbounds⟩ :=
    Comparison.Soul.exists_uniform_collar_of_strict_point_directions g hNorm (n : N)
      (hDc.of_isClosed_subset isClosed_frontier hfrD) hC₀n hO hDO V hV.continuousOn hneg
  refine ⟨α, B, hα, hB, W, hW, hfrW, ?_, ?_⟩
  · have hWU : closure W ⊆ (U : Set N) := fun x hx =>
      hbuffer (Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball
        (by norm_num : (3 : ℝ) ≤ 10) ((hWsub hx).1.1)))
    have hC : IsCompact (Subtype.val ⁻¹' closure W : Set U) := by
      rw [Subtype.isCompact_iff,
        image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hWU hx⟩, rfl⟩)]
      exact hWcpt
    have hV' := DifferentialGeometry.Topology.VectorField.contMDiffOn_restrict_tangentSection I U hO hV
    have hm := eventually_pushed_field_collar_margin g hNorm U n hbuffer hSeq gSeq hSeqNorm
      j hj hmetric hconv hC (fun q hq => (hWsub hq).1.1) (fun q hq => (hWsub hq).1.2)
      (fun x : U => V x) (hV'.continuousOn.mono (fun x hx => (hWsub hx).2)) hα hB.le
      (fun q hq => (hbounds q hq).1) (fun q hq v hv => (hbounds q hq).2 v hv)
    filter_upwards [hm] with i hi q hq
    exact hi q (subset_closure hq)
  · intro ε hε1 hεB η e hη
    exact eventually_core_isotopy_of_collar_margin g hNorm U n hbuffer hSeq gSeq hSeqNorm j hj
      hmetric hconv hDc.isClosed hin hout hW hfrW hWcpt hWsub hO V hV hdef hα hB.le
      (fun q hq => (hbounds q hq).1) (fun q hq v hv => (hbounds q hq).2 v hv) hε1 hεB η e hη

end DifferentialGeometry.Geometry.Collapse

end CollarCoreIsotopyFolded

section FiniteCoreIsotopyApplicationsFolded

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Operator

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E (X i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (X i)] [∀ i, T2Space (TangentBundle 𝓘(ℝ, E) (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_smooth_core_isotopy_of_finite_limit {K : ℕ} (hK : 4 ≤ K)
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) (p : ∀ i, X i)
    {N : Type*} [MetricSpace N] [ProperSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) N)
    (q : N) (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (X i) K)
    (hpt : ∀ i, q ∈ (j i).source ∧ j i q = p i)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hcoef : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E) x).target →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn L (K - 1)
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → X i) ∘ (extChartAt 𝓘(ℝ, E) x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (n : N) {D : Set N} (hDc : IsCompact D) (hin : closedBall n (1 / 2) ⊆ interior D)
    (hout : D ⊆ ball n 2) {O : Set N} (hO : IsOpen O) (hDO : frontier D ⊆ O)
    (V : (x : N) → TangentSpace 𝓘(ℝ, E) x)
    (hV : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) N)) O)
    (hdef : ∀ x ∈ frontier D, ∃ L : Set N, IsOpen L ∧ x ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f L ∧ D ∩ L = {y | f y ≤ 0} ∩ L ∧
        0 < mvfderiv (I := 𝓘(ℝ, E)) f x (V x))
    (hneg : ∀ x ∈ frontier D, ∀ v ∈ G.finiteMinimizingDirectionsTo {n} x,
      G.inner x (V x) v < 0) :
    ∃ jt : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (X i) ∞,
      (∀ i, q ∈ (jt i).source ∧ jt i q = p i) ∧
      (∀ i, ∀ x ∈ (jt i).source, dist (jt i x) (j i x) < 1 / ((i : ℝ) + 1)) ∧
      ∃ α B : ℝ, 0 < α ∧ 0 < B ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 → (ε : ℝ) * (2 * B) < α →
      ∀ (η : ∀ i, X i → ℝ) (e : ℕ → ℝ),
      (∀ᶠ i in atTop, e i < 1 / 40 ∧ (∀ x, |η i x - dist (jt i n) x| < e i) ∧
        LipschitzWith ε (fun x => η i x - dist (jt i n) x) ∧
        ∃ Wi : Set (X i), IsOpen Wi ∧
          (∀ x, 1 / 10 ≤ dist (jt i n) x → dist (jt i n) x ≤ 10 → x ∈ Wi) ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
          ∀ x, 1 / 10 ≤ dist (jt i n) x → dist (jt i n) x ≤ 10 →
            (1 - (ε : ℝ)) ^ 2 ≤ (g i).inner x (gradientFun (I := 𝓘(ℝ, E)) (g i) (η i) x)
              (gradientFun (I := 𝓘(ℝ, E)) (g i) (η i) x)) →
      ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
        ∃ Hs : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (X i) (X i) ∞,
          Hs 0 = Diffeomorph.refl 𝓘(ℝ, E) (X i) ∞ ∧
          Hs 1 '' ((jt i : N → X i) '' D) = {x | η i x ≤ ρ} := by
  obtain ⟨jt, hjtpt, -, hclose, hjtexh, hjtcoef, hjtdist, hjtcov⟩ :=
    exists_smooth_comparison_maps_of_finite_limit (le_trans (by decide : (1 : ℕ) ≤ 4) hK) g hmetric
      p G q j hpt hexh hcoef hdist
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 4 := ⟨K - 4, (Nat.sub_add_cancel hK).symm⟩
  let hRB : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold 𝓘(ℝ, E) N := hRiem
  have hGnorm : ∀ (z : N) (u : TangentSpace 𝓘(ℝ, E) z),
      ‖u‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner z u u)) := by
    intro z u
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hr : (2 : ℕ∞) ≤ ((m + 2 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_left 2 m
  obtain ⟨α, B, hα, hB, -, -, -, -, -, -, hiso⟩ :=
    exists_finite_collar_constants_core_isotopy (M := X) (r := ((m + 2 : ℕ) : ℕ∞)) hr G hGnorm
      g hmetric q jt hjtexh (fun z L hL hLt => (hjtcoef z L hL hLt).mono_order (by omega))
      hjtdist
      (fun a b ha hab => (hjtcov a b ha hab).mono fun i hi => by
        rw [(hjtpt i).2]
        exact hi)
      n hDc hin hout hO hDO V hV hdef hneg
  exact ⟨jt, hjtpt, hclose, α, B, hα, hB, fun ε hε1 hεB η e hη =>
    (hiso ε hε1 hεB η e hη).mono fun i hi ρ hρ => by
      obtain ⟨Hs, h0, -, -, -, h1⟩ := hi ρ hρ
      exact ⟨Hs, h0, h1⟩⟩

end DifferentialGeometry.Geometry.Collapse

end FiniteCoreIsotopyApplicationsFolded

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem eventually_core_isotopies_of_point_distance_core
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {ζ : N → ℝ} {εN : ℝ≥0} (hεN : (εN : ℝ) ≤ 1 / 64)
    (hclose : ∀ x, |ζ x - dist (n : N) x| < 1 / 80)
    (hlip : LipschitzWith εN (fun x => ζ x - dist (n : N) x))
    {Wζ : Set N} (hWζ : IsOpen Wζ)
    (hcollarW : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → x ∈ Wζ)
    (hζW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ Wζ)
    (V : (x : N) → TangentSpace I x)
    (hVB : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → g.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 →
      ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hNorm (n : N) x, g.inner x (V x) w ≤ -(1 / 4))
    {u : N → ℝ} (hu : Continuous u) (hucpt : ∀ T, IsCompact {x | u x ≤ T})
    {T₀ : ℝ} (hT₀ : {x | u x ≤ T₀} ⊆ Metric.ball (n : N) (1 / 2))
    {Wu : Set N} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (huW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x))
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 32)
    (η : ∀ i, M i → ℝ) (e : ℕ → ℝ)
    (hη : ∀ᶠ i in atTop, e i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < e i) ∧
      LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
      ∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
            (gradientFun (I := I) (gSeq i) (η i) x)) :
    ∃ T₁ : ℝ, T₀ < T₁ ∧
      (∀ ρ' ∈ Ioo T₀ T₁, ∃ K : ℝ → Diffeomorph I I N N ∞, K 0 = Diffeomorph.refl I N ∞ ∧
        K 1 '' {x | ζ x ≤ 1} = {x | u x ≤ ρ'}) ∧
      ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ Hs : ℝ → Diffeomorph I I (M i) (M i) ∞,
        Hs 0 = Diffeomorph.refl I (M i) ∞ ∧
        Hs 1 '' ((j i : U → M i) '' (Subtype.val ⁻¹' {x | ζ x ≤ 1})) = {x | η i x ≤ ρ} := by
  obtain ⟨hDcpt, hin, hout, hfront, hmargin, T₁, hT₀₁, hiso⟩ :=
    point_distance_core_isotopy g hNorm (n : N) hεN hclose hlip hWζ hcollarW hζW V hVB hVdir
      hu hucpt hT₀ hWu hWuT huW hVW huV
  refine ⟨T₁, hT₀₁, fun ρ' hρ' => ?_, ?_⟩
  · obtain ⟨K, hK0, -, -, -, hK1⟩ := hiso ρ' hρ'
    exact ⟨K, hK0, hK1⟩
  let W : Set N := {x | 7 / 8 < dist (n : N) x ∧ dist (n : N) x < 9 / 8}
  let O : Set N := {x | 3 / 4 < dist (n : N) x ∧ dist (n : N) x < 5 / 4}
  have hdc : Continuous (fun x : N => dist (n : N) x) := continuous_const.dist continuous_id
  have hW : IsOpen W := (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hO : IsOpen O := (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hclW : closure W ⊆ {x | 7 / 8 ≤ dist (n : N) x ∧ dist (n : N) x ≤ 9 / 8} :=
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
  have hWsub : closure W ⊆ (Metric.ball (n : N) 3 \ {(n : N)}) ∩ O := by
    intro x hx
    have h := hclW hx
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm]; linarith [h.2]
    · intro hxn
      rw [mem_singleton_iff] at hxn
      have h1 : 7 / 8 ≤ dist (n : N) x := h.1
      rw [hxn, dist_self] at h1
      linarith
    · linarith [h.1]
    · linarith [h.2]
  have hWcpt : IsCompact (closure W) := by
    let : ProperSpace N := Manifold.properSpace_of_isRiemannianManifold I
    exact (isCompact_closedBall (n : N) 2).of_isClosed_subset isClosed_closure (fun x hx => by
      rw [Metric.mem_closedBall, dist_comm]; linarith [(hclW hx).2])
  have hfrW : frontier {x | ζ x ≤ 1} ⊆ W := fun x hx =>
    ⟨by linarith [(hfront hx).1], by linarith [(hfront hx).2]⟩
  have hOWu : O ⊆ Wu := by
    intro x hx
    apply hWuT
    change T₀ ≤ u x
    by_contra hlt
    push Not at hlt
    have hb := hT₀ (show u x ≤ T₀ from hlt.le)
    rw [Metric.mem_ball, dist_comm] at hb
    have : 3 / 4 < dist (n : N) x := hx.1
    linarith
  have hdef := DifferentialGeometry.Geometry.Boundary.sublevel_local_defining_functions hWζ hcollarW hζW V hfront hmargin
  have hiso' := eventually_core_isotopy_of_collar_margin g hNorm U n hbuffer hSeq gSeq hSeqNorm j
    hj hmetric hconv (isClosed_le (hlip.continuous.add hdc |>.congr
      (fun x => sub_add_cancel (ζ x) (dist (n : N) x))) continuous_const) hin hout hW hfrW hWcpt
    hWsub hO V (hVW.mono hOWu) hdef (α := 1 / 8) (B := 2) (by norm_num) (by norm_num)
    (fun q hq => by
      have h := (hWsub hq).2
      have := hVB q h.1 h.2
      linarith)
    (fun q hq v hv => by
      have h := (hWsub hq).2
      have := hVdir q h.1 h.2 v hv
      linarith)
    (by linarith) (by linarith) η e hη
  filter_upwards [hiso'] with i hi ρ hρ
  obtain ⟨Hs, h0, -, -, -, h1⟩ := hi ρ hρ
  exact ⟨Hs, h0, h1⟩

end DifferentialGeometry.Geometry.Collapse
