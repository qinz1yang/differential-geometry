module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.Submanifold.NormalBundle.UnitNormal
public import DifferentialGeometry.Topology.Manifold.EmbeddedHypersurface.CompactSectionExtension
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

local notation "diskInterior" =>
  TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball

namespace DifferentialGeometry.Geometry

private theorem exists_diskInterior_normalAtlas_of_embedding
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hemb : _root_.Topology.IsEmbedding u)
    (hU : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (hinj : ∀ z : diskInterior, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z : diskInterior => U z) ∧
      Nonempty (SmoothEmbeddingRealNormalAtlas 𝓘(ℝ, ℂ) (𝓡 3) ∞
        (fun z : diskInterior => U z)) := by
  have hembK : _root_.Topology.IsEmbedding (fun z : closedDisk => U z) := by
    rw [show (fun z : closedDisk => U z) = u from funext hU.1]
    exact hemb
  have hembD : _root_.Topology.IsEmbedding (fun z : diskInterior => U z) :=
    hembK.comp (_root_.Topology.IsEmbedding.inclusion Metric.ball_subset_closedBall)
  obtain ⟨N, _, hDN, hUs⟩ := hU.2
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z : diskInterior => U z) :=
    hUs.comp_contMDiff contMDiff_subtype_val
      (fun z => hDN (Metric.ball_subset_closedBall z.property))
  have hImm : _root_.Manifold.IsImmersion 𝓘(ℝ, ℂ) (𝓡 3) ∞
      (fun z : diskInterior => U z) :=
    DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by simp) hsm hinj
  let : Nonempty diskInterior := ⟨⟨0, by simp⟩⟩
  have hcodim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ ℂ + 1 := by simp
  let C := smoothEmbeddingRealNormalAtlasOfIsImmersionOfComplement hembD
    (isImmersionOfComplement_real_of_finrank_succ hcodim hImm)
  exact ⟨hsm, ⟨C⟩⟩

private theorem exists_transverse_disk_field
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {U : ℂ → M}
    (C : SmoothEmbeddingRealNormalAtlas 𝓘(ℝ, ℂ) (𝓡 3) ∞
      (fun z : diskInterior => U z)) :
    ∃ V : ∀ z : diskInterior, TangentSpace (𝓡 3) (U z),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun z : diskInterior => (⟨U z, V z⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ z : diskInterior,
        V z ∉ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z).range := by
  let z₀ : diskInterior := ⟨0, by simp⟩
  let : ContractibleSpace diskInterior :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : SimplyConnectedSpace diskInterior := inferInstance
  let : LocallyPathConnectedSpace diskInterior :=
    ChartedSpace.locallyPathConnectedSpace ℂ diskInterior
  let : LocallyCompactSpace diskInterior :=
    (diskInterior : TopologicalSpace.Opens ℂ).isOpen.locallyCompactSpace
  let : SigmaCompactSpace diskInterior := inferInstance
  obtain ⟨Cplus⟩ := C.nonempty_coorientedAtlas z₀ false
  obtain ⟨V, _, htrans⟩ := Cplus.exists_contMDiff_transverseSection (m := ⊤) (by simp)
  have hV : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z : diskInterior => (⟨U z, V z⟩ : TangentBundle (𝓡 3) M)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨C.contMDiff z, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace.mp (V.contMDiff z)).2
  exact ⟨V, hV, htrans⟩

theorem exists_normalAtlas_unitNormal_of_isEmbedding
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M)
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : _root_.Topology.IsEmbedding u)
    (hU : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (hinj : ∀ z : diskInterior, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z)) :
    Nonempty (SmoothEmbeddingRealNormalAtlas 𝓘(ℝ, ℂ) (𝓡 3) ∞
      (fun z : diskInterior => U z)) ∧
    ∃ ν : ∀ z : diskInterior, TangentSpace (𝓡 3) (U z),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun z : diskInterior => (⟨U z, ν z⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ z : diskInterior, g.inner (U z) (ν z) (ν z) = 1) ∧
      ∀ (z : diskInterior) (v : ℂ),
        g.inner (U z) (ν z)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z v) = 0 := by
  obtain ⟨hsm, ⟨C⟩⟩ := exists_diskInterior_normalAtlas_of_embedding hu hU hinj
  obtain ⟨V, hV, htrans⟩ := exists_transverse_disk_field C
  obtain ⟨ν, hν, hunit, hnormal⟩ :=
    exists_contMDiff_unit_normal_of_transverse g hsm hinj V hV htrans
  exact ⟨⟨C⟩, ν, hν, hunit, hnormal⟩

theorem exists_normalAtlas_unitNormal_ambientExtension_of_isEmbedding
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M)
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : _root_.Topology.IsEmbedding u)
    (hU : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (hinj : ∀ z : diskInterior, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z))
    (O : Set M) (hO : IsOpen O) (hUO : ∀ z : diskInterior, U z ∈ O) :
    Nonempty (SmoothEmbeddingRealNormalAtlas 𝓘(ℝ, ℂ) (𝓡 3) ∞
      (fun z : diskInterior => U z)) ∧
    ∃ ν : ∀ z : diskInterior, TangentSpace (𝓡 3) (U z),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun z : diskInterior => (⟨U z, ν z⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ z : diskInterior, g.inner (U z) (ν z) (ν z) = 1) ∧
      (∀ (z : diskInterior) (v : ℂ),
        g.inner (U z) (ν z)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z v) = 0) ∧
      ∀ (ν' : ∀ z : diskInterior, TangentSpace (𝓡 3) (U z)),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
          (fun z : diskInterior => (⟨U z, ν' z⟩ : TangentBundle (𝓡 3) M)) →
        (∀ (z : diskInterior) (v : ℂ),
          g.inner (U z) (ν' z)
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : diskInterior => U w) z v) = 0) →
        ∀ (φ : diskInterior → ℝ), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ →
          HasCompactSupport φ →
          ∃ X : ∀ a : M, TangentSpace (𝓡 3) a,
            ContMDiff (𝓡 3) (𝓡 3).tangent ∞
              (fun a => (⟨a, X a⟩ : TangentBundle (𝓡 3) M)) ∧
            HasCompactSupport X ∧ tsupport X ⊆ O ∧
            (∀ z : diskInterior,
              X (u ⟨z, Metric.ball_subset_closedBall z.property⟩) = φ z • ν' z) ∧
            ∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → X (u z) = 0 := by
  obtain ⟨⟨C⟩, ν, hν, hunit, hnormal⟩ :=
    exists_normalAtlas_unitNormal_of_isEmbedding g hu hU hinj
  have hembK : _root_.Topology.IsEmbedding (fun z : closedDisk => U z) := by
    rw [show (fun z : closedDisk => U z) = u from funext hU.1]
    exact hu
  refine ⟨⟨C⟩, ν, hν, hunit, hnormal, ?_⟩
  intro ν' hν' hnormal' φ hφ hφc
  have hsub : closure {z : diskInterior | φ z • ν' z ≠ 0} ⊆ tsupport φ := by
    apply closure_mono
    intro z hz hzφ
    exact hz (by simp only [hzφ, zero_smul])
  have hcompact : IsCompact (closure {z : diskInterior | φ z • ν' z ≠ 0}) :=
    hφc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨X, hX, hXc, hXO, hXi, hXb⟩ :=
    SmoothEmbeddingRealNormalAtlas.exists_ambientSection_on_compact_domain
      (I := 𝓘(ℝ, ℂ)) (J := 𝓡 3)
      (isCompact_closedBall (0 : ℂ) 1) diskInterior Metric.ball_subset_closedBall
      hembK C (fun z => φ z • ν' z) (hφ.smul_bundle hν') hcompact hO
      (fun z _ => hUO z)
  refine ⟨X, hX, hXc, hXO, ?_, ?_⟩
  · intro z
    rw [← hU.1 ⟨z, Metric.ball_subset_closedBall z.property⟩]
    exact hXi z
  · intro z hz
    rw [← hU.1 z]
    apply hXb z
    refine ⟨z.property, ?_⟩
    change (z : ℂ) ∉ Metric.ball (0 : ℂ) 1
    simp only [Metric.mem_ball, dist_zero_right, hz, lt_self_iff_false, not_false_eq_true]

end DifferentialGeometry.Geometry
