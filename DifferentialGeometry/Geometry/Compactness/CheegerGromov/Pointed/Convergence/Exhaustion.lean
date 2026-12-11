module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Metric.Path.Composition

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_restriction_of_eventually_contains_compacts
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {f : ℕ → ℕ}
    (Phi : ∀ i, PartialDiffeomorph I I P.M (X.obj (f i)).M ∞)
    (hbase : ∀ i, Phi i P.basepoint = (X.obj (f i)).basepoint)
    (hsource : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Phi i).source) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ F : PointedRiemannianConvergenceMaps X P (f ∘ sigma),
        (∀ i, F.map i = Phi (sigma i)) ∧
        (∀ i, ((F.partialDiffeomorph i).symm : (X.obj (f (sigma i))).M → P.M) = (Phi (sigma i)).symm) ∧
        (∀ i, F.source i ⊆ (Phi (sigma i)).source) ∧
        (∀ i, IsCompact (closure (F.source i))) ∧
        ∀ i, IsConnected (F.source i) := by
  classical
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let _ : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let _ : LocallyConnectedSpace P.M := ChartedSpace.locallyConnectedSpace H P.M
  obtain ⟨sigma, hsigma, V, hVmono, hV, hVcover⟩ :=
    DifferentialGeometry.exists_strictMono_and_connected_compact_exhaustion_subset
      (fun i => (Phi i).source) hsource P.basepoint
  let Psi := fun i => DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (Phi (sigma i)) (V i) (hV i).1
  have hPsi : ∀ i, (Psi i).source = V i := by
    intro i
    change (Phi (sigma i)).source ∩ V i = V i
    exact inter_eq_right.mpr (hV i).2.2.2.2
  let F : PointedRiemannianConvergenceMaps X P (f ∘ sigma) := {
    partialDiffeomorph := Psi
    source_exhausts := by
      have hVex : DifferentialGeometry.Topology.ExhaustsByOpen V := by
        refine ⟨fun i => (hV i).1, fun i => hVmono (Nat.le_succ i), ?_⟩
        intro K hK
        obtain ⟨n, hn⟩ := hVcover K hK
        exact ⟨n, fun m hm => hn.trans (hVmono hm)⟩
      simpa only [hPsi] using hVex
    base_mem := fun i => by rw [hPsi]; exact (hV i).2.2.2.1
    basepoint_map := fun i => hbase (sigma i) }
  refine ⟨sigma, hsigma, F, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i
    exact inter_subset_left
  · intro i
    change IsCompact (closure (Psi i).source)
    rw [hPsi]
    exact (hV i).2.2.1
  · intro i
    change IsConnected (Psi i).source
    rw [hPsi]
    exact (hV i).2.1

theorem exists_subsequence_of_eventually_contains_compacts
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {f : ℕ → ℕ}
    (Phi : ∀ i, PartialDiffeomorph I I P.M (X.obj (f i)).M ∞)
    (hbase : ∀ i, Phi i P.basepoint = (X.obj (f i)).basepoint)
    (hsource : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Phi i).source) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ F : PointedRiemannianConvergenceMaps X P (f ∘ sigma),
        (∀ i, F.map i = Phi (sigma i)) ∧
        (∀ i, IsCompact (closure (F.source i))) ∧
        ∀ i, IsConnected (F.source i) := by
  obtain ⟨sigma, hsigma, F, hmap, _, _, hcompact, hconnected⟩ :=
    PointedRiemannianConvergenceMaps.exists_subsequence_restriction_of_eventually_contains_compacts
      Phi hbase hsource
  exact ⟨sigma, hsigma, F, hmap, hcompact, hconnected⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps
