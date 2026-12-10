module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

open Filter Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Compactness.Fields
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_laplacian_gSeqExt_comp_map
    (Phi : Foundations.PointedCGHMaps X P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ k in atTop,
      letI : TopologicalSpace (X.term (phi k)).M := (X.term (phi k)).topology
      letI : ChartedSpace H (X.term (phi k)).M := (X.term (phi k)).charted
      letI : IsManifold I ∞ (X.term (phi k)).M := (X.term (phi k)).smooth
      ∀ (t : ℝ) (f : (X.term (phi k)).M → ℝ) (V : Set (X.term (phi k)).M),
        IsOpen V → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V → ∀ y ∈ K, Phi.map k y ∈ V →
          laplacian (Geometry.Connection.leviCivitaConnection (gSeqExt Phi R bf hsrc k t))
            (gSeqExt Phi R bf hsrc k t) (f ∘ Phi.map k) y =
          laplacian (Geometry.Connection.leviCivitaConnection ((X.term (phi k)).S.metric t))
            ((X.term (phi k)).S.metric t) f (Phi.map k y) := by
  filter_upwards [eventually_gSeqExt_eq_pullback Phi R bf hsrc K hK] with k hk
  let : TopologicalSpace (X.term (phi k)).M := (X.term (phi k)).topology
  let : ChartedSpace H (X.term (phi k)).M := (X.term (phi k)).charted
  let : IsManifold I ∞ (X.term (phi k)).M := (X.term (phi k)).smooth
  let : T2Space (X.term (phi k)).M := (X.term (phi k)).t2
  let : SigmaCompactSpace (X.term (phi k)).M := (X.term (phi k)).sigmaCompact
  intro t f V hV hf y hy hyV
  obtain ⟨U, hU, hKU, hUs, hm⟩ := hk
  have hPhi : IsLocalDiffeomorphOn I I ∞ (Phi.map k) U := by
    intro z
    exact (Phi.partialDiffeomorph k).isLocalDiffeomorphAt I I ∞ (hUs z.2)
  exact laplacian_comp_of_local_isometry_on
    (gSeqExt Phi R bf hsrc k t) ((X.term (phi k)).S.metric t)
    hU hPhi (hm t) hV hf (hKU hy) hyV

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
