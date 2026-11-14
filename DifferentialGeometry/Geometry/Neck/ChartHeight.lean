module

public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.OpenFunctionExtension

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

def chartHeight {δ : ℝ} (c : neckBuffer δ → M) : M → ℝ :=
  Function.extend c (fun y : neckBuffer δ => y.1.2) (fun _ => 0)

omit [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] in
theorem chartHeight_chart {δ : ℝ} {c : neckBuffer δ → M} (hc : Function.Injective c)
    (x : neckBuffer δ) : chartHeight c (c x) = x.1.2 :=
  hc.extend_apply _ _ x

omit [IsManifold ThreeModel ∞ M] [T2Space M] in
theorem isLocalDiffeomorph_of_embedding {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) :
    IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ c := fun y =>
  DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
    (by simp [ThreeSpace, Module.finrank_prod]) (hc.isImmersion.isImmersionAt y)

omit [T2Space M] in
theorem exists_chart_diffeo {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) :
    ∃ (V : TopologicalSpace.Opens M) (Φ : neckBuffer δ ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ V),
      (V : Set M) = Set.range c ∧ (∀ x, (Φ x : M) = c x) ∧ (∀ y : V, c (Φ.symm y) = (y : M)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ ThreeSpace := by
    simp [ThreeSpace]
  have hinj : ∀ y : neckBuffer δ,
      Function.Injective (mfderiv NeckCylinderModel ThreeModel c y) :=
    fun y => injective_mfderiv_of_isImmersionAt NeckCylinderModel ThreeModel c y
      (hc.isImmersion.isImmersionAt y)
  exact exists_diffeomorph_onto_range_of_injective_immersion (I := NeckCylinderModel)
    (J := ThreeModel) c hc.contMDiff hc.isEmbedding.injective hinj hdim

omit [T2Space M] in
theorem isOpen_range_chart_of_embedding {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) : IsOpen (Set.range c) := by
  obtain ⟨V, Φ, hV, -, -⟩ := exists_chart_diffeo hc
  rw [← hV]
  exact V.isOpen

omit [T2Space M] in
theorem contMDiffOn_chartHeight {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) :
    ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (chartHeight c) (Set.range c) := by
  obtain ⟨V, Φ, hV, hΦ, hΦ'⟩ := exists_chart_diffeo hc
  have hq : ContMDiff NeckCylinderModel 𝓘(ℝ) ∞ (fun y : neckBuffer δ => y.1.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hf : ContMDiff ThreeModel 𝓘(ℝ) ∞ (fun y : V => ((Φ.symm y : neckBuffer δ)).1.2) :=
    hq.comp Φ.symm.contMDiff
  have h := contMDiffOn_extend_from_open V (fun y : V => ((Φ.symm y : neckBuffer δ)).1.2)
    (fun _ => 0) (A := Set.univ) isOpen_univ hf.contMDiffOn
  rw [Set.image_univ, Subtype.range_coe, hV] at h
  refine h.congr ?_
  rintro _ ⟨x, rfl⟩
  rw [chartHeight_chart hc.isEmbedding.injective, ← hΦ x,
    Subtype.val_injective.extend_apply]
  exact congrArg (fun y : neckBuffer δ => y.1.2) (Φ.symm_apply_apply x).symm

end DifferentialGeometry.Geometry.Neck
