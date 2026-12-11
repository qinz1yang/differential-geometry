module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem pointedLimit_noncompact_of_connected_noncompact_sources
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L phi)
    (hconnected : ∀ k : ℕ,
      @ConnectedSpace (X.obj (phi k)).M (X.obj (phi k)).topology)
    (hnoncompact : ∀ k : ℕ,
      @NoncompactSpace (X.obj (phi k)).M (X.obj (phi k)).topology) :
    @NoncompactSpace L.M L.topology := by
  let _ : TopologicalSpace L.M := L.topology
  constructor
  intro hcompact
  have hcompactSpace : CompactSpace L.M := ⟨hcompact⟩
  obtain ⟨k0, hk0⟩ := compactLimit_eventually_globalizes Phi hcompactSpace hconnected
  obtain ⟨_, _, _, _, _, _, hsourceCompact⟩ := hk0 k0 le_rfl
  exact (hnoncompact k0).noncompact_univ hsourceCompact.isCompact_univ


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
