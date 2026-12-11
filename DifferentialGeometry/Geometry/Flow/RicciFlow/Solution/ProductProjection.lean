module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] [J.Boundaryless]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
  [IsManifold K ∞ P] [T2Space P] [SigmaCompactSpace P] [K.Boundaryless]

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem metric_hasDerivWithinAt_fst_of_prod
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (ht : t ∈ A) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace J x) :
    HasDerivWithinAt (fun s => (g s).inner x u v)
      (-2 * ricciTensor (g t) x u v) A t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : CompleteSpace F' := FiniteDimensional.completeSpace ℝ F'
  let U : TangentSpace (J.prod K) (x, y) := (u, 0)
  let V : TangentSpace (J.prod K) (x, y) := (v, 0)
  have heq (s : ℝ) (hs : s ∈ A) :
      (g s).inner x u v = (S.metric s).inner (Phi (x, y))
        (mfderiv (J.prod K) I Phi (x, y) U)
        (mfderiv (J.prod K) I Phi (x, y) V) := by
    rw [← localPullMetric_inner (S.metric s) Phi hPhi, hprod s hs,
      SmoothRiemannianMetric.prod_inner]
    change (g s).inner x u v = (g s).inner x u v + (h s).inner y 0 0
    rw [map_zero, add_zero]
  have hricci : ricciTensor (g t) x u v =
      ricciTensor (S.metric t) (Phi (x, y))
        (mfderiv (J.prod K) I Phi (x, y) U)
        (mfderiv (J.prod K) I Phi (x, y) V) := by
    rw [← ricciTensor_localPull (S.metric t) Phi hPhi, hprod t ht,
      ricciTensor_productMetric]
    change ricciTensor (g t) x u v =
      ricciTensor (g t) x u v + ricciTensor (h t) y 0 0
    rw [map_zero, add_zero]
  have hd := (metricDerivAt S hS ⟨t, htD⟩ (Phi (x, y))
    (mfderiv (J.prod K) I Phi (x, y) U)
    (mfderiv (J.prod K) I Phi (x, y) V)).hasDerivWithinAt (s := A)
  rw [hricci]
  apply HasDerivWithinAt.congr _ heq (heq t ht)
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hd

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem metric_hasDerivWithinAt_snd_of_prod
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (ht : t ∈ A) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace K y) :
    HasDerivWithinAt (fun s => (h s).inner y u v)
      (-2 * ricciTensor (h t) y u v) A t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : CompleteSpace F' := FiniteDimensional.completeSpace ℝ F'
  let U : TangentSpace (J.prod K) (x, y) := (0, u)
  let V : TangentSpace (J.prod K) (x, y) := (0, v)
  have heq (s : ℝ) (hs : s ∈ A) :
      (h s).inner y u v = (S.metric s).inner (Phi (x, y))
        (mfderiv (J.prod K) I Phi (x, y) U)
        (mfderiv (J.prod K) I Phi (x, y) V) := by
    rw [← localPullMetric_inner (S.metric s) Phi hPhi, hprod s hs,
      SmoothRiemannianMetric.prod_inner]
    change (h s).inner y u v = (g s).inner x 0 0 + (h s).inner y u v
    rw [map_zero, zero_add]
  have hricci : ricciTensor (h t) y u v =
      ricciTensor (S.metric t) (Phi (x, y))
        (mfderiv (J.prod K) I Phi (x, y) U)
        (mfderiv (J.prod K) I Phi (x, y) V) := by
    rw [← ricciTensor_localPull (S.metric t) Phi hPhi, hprod t ht,
      ricciTensor_productMetric]
    change ricciTensor (h t) y u v =
      ricciTensor (g t) x 0 0 + ricciTensor (h t) y u v
    rw [map_zero, zero_add]
  have hd := (metricDerivAt S hS ⟨t, htD⟩ (Phi (x, y))
    (mfderiv (J.prod K) I Phi (x, y) U)
    (mfderiv (J.prod K) I Phi (x, y) V)).hasDerivWithinAt (s := A)
  rw [hricci]
  apply HasDerivWithinAt.congr _ heq (heq t ht)
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hd

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem isSolutionOn_fst_of_prod
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    (Phi : N × P → M) (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi) (y₀ : P)
    {α β a : ℝ} (ha : a ∈ Ioo α β) (hreg : Ioo α β ⊆ D.regular)
    (hprod : ∀ t ∈ Ioo α β, localPullMetric (S.metric t) Phi hPhi = (g t).prod (h t)) :
    IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Analysis.TimeInterval.RealTimeInterval.openInterval α β a ha) := by
  let Y : N → M := fun x => Phi (x, y₀)
  have hY : ContMDiff J I ∞ Y :=
    hPhi.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hYder x : mfderiv J I Y x = (mfderiv (J.prod K) I Phi (x, y₀)).comp
      (ContinuousLinearMap.inl ℝ F F') := by
    have hcomp := mfderiv_comp x ((hPhi (x, y₀)).contMDiffAt.mdifferentiableAt (by decide))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    change mfderiv J I Y x = (mfderiv (J.prod K) I Phi (x, y₀)).comp
      (mfderiv J (J.prod K) (fun z : N => (z, y₀)) x) at hcomp
    rw [mfderiv_prod_left] at hcomp
    exact hcomp
  have hinner t (ht : t ∈ Ioo α β) x (u v : TangentSpace J x) :
      (g t).inner x u v = (S.metric t).inner (Y x)
        (mfderiv J I Y x u) (mfderiv J I Y x v) := by
    rw [hYder]
    let U : TangentSpace (J.prod K) (x, y₀) := (u, 0)
    let V : TangentSpace (J.prod K) (x, y₀) := (v, 0)
    have hh := congrArg (fun q : SmoothRiemannianMetric (J.prod K) (N × P) =>
      q.inner (x, y₀) U V) (hprod t ht)
    rw [localPullMetric_inner, SmoothRiemannianMetric.prod_inner] at hh
    change (S.metric t).inner (Phi (x, y₀))
      (mfderiv (J.prod K) I Phi (x, y₀) (u, 0))
      (mfderiv (J.prod K) I Phi (x, y₀) (v, 0)) =
        (g t).inner x u v + (h t).inner y₀ 0 0 at hh
    rw [map_zero, add_zero] at hh
    exact hh.symm
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (Ioo α β ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hS.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hreg hp.1))).contMDiffWithinAt
  have hgram := DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback
    S.metric (Ioo α β) hmetric g Y hY hinner
  have hjoint := DifferentialGeometry.Geometry.Metric.metricCLMSection_jointContMDiffOn_of_chartGram_Ioo g α β hgram
  apply isSolutionOn_of_joint_metric (Analysis.TimeInterval.RealTimeInterval.openInterval α β a ha)
    isOpen_Ioo.uniqueDiffOn g hjoint
  intro t ht x u v
  exact metric_hasDerivWithinAt_fst_of_prod S hS Phi hPhi g h
    ht (hreg ht) hprod x y₀ u v

end DifferentialGeometry.RicciFlow
