import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Product

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open Filter
open scoped Manifold ContDiff _root_.Topology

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
theorem metric_hasDerivWithinAt_fst_of_local_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (ht : t ∈ A) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.family.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace J x) :
    HasDerivWithinAt (fun s => (g s).inner x u v)
      (-2 * ricciTensor (g t) x u v) A t :=
  DifferentialGeometry.PDE.RicciFlow.metric_hasDerivWithinAt_fst_of_prod
    S hS Phi hPhi g h ht htD hprod x y u v

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem metric_hasDerivWithinAt_snd_of_local_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (ht : t ∈ A) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.family.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace K y) :
    HasDerivWithinAt (fun s => (h s).inner y u v)
      (-2 * ricciTensor (h t) y u v) A t :=
  DifferentialGeometry.PDE.RicciFlow.metric_hasDerivWithinAt_snd_of_prod
    S hS Phi hPhi g h ht htD hprod x y u v

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem metric_hasDerivAt_fst_of_local_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (hA : A ∈ 𝓝 t) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.family.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace J x) :
    HasDerivAt (fun s => (g s).inner x u v)
      (-2 * ricciTensor (g t) x u v) t :=
  (metric_hasDerivWithinAt_fst_of_local_product S hS Phi hPhi g h
    (mem_of_mem_nhds hA) htD hprod x y u v).hasDerivAt hA

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem metric_hasDerivAt_snd_of_local_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (Phi : N × P → M)
    (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    {A : Set ℝ} {t : ℝ} (hA : A ∈ 𝓝 t) (htD : t ∈ D.regular)
    (hprod : ∀ s ∈ A, localPullMetric (S.family.metric s) Phi hPhi = (g s).prod (h s))
    (x : N) (y : P) (u v : TangentSpace K y) :
    HasDerivAt (fun s => (h s).inner y u v)
      (-2 * ricciTensor (h t) y u v) t :=
  (metric_hasDerivWithinAt_snd_of_local_product S hS Phi hPhi g h
    (mem_of_mem_nhds hA) htD hprod x y u v).hasDerivAt hA

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] [IsManifold K ∞ P] [T2Space P]
  [SigmaCompactSpace P]

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem isSolutionOn_fst_of_local_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (g : ℝ → SmoothRiemannianMetric J N) (h : ℝ → SmoothRiemannianMetric K P)
    (Phi : N × P → M) (hPhi : IsLocalDiffeomorph (J.prod K) I ∞ Phi) (y₀ : P)
    {α β a : ℝ} (ha : a ∈ Ioo α β) (hreg : Ioo α β ⊆ D.regular)
    (hprod : ∀ t ∈ Ioo α β, localPullMetric (S.family.metric t) Phi hPhi = (g t).prod (h t)) :
    IsSolutionOn ({ base := { metric := g } } :
      SolutionOn (I := J) (M := N) (RealTimeInterval.openInterval α β a ha)) :=
  DifferentialGeometry.PDE.RicciFlow.isSolutionOn_fst_of_prod
    S hS g h Phi hPhi y₀ ha hreg hprod

end DifferentialGeometry.RicciFlow
