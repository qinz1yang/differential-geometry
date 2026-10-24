import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.HomTensor.SectionCalculus
import DifferentialGeometry.Geometry.Bundle.Hom.LocalValues

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem homTensorRSSpaceFiniteDimensional {r t : ℕ} {x : M} :
    FiniteDimensional ℝ (TensorRSSpace r t I x) :=
  Tensor0SBundle.tensorRSSpace_finiteDimensional r t x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem homTensorRSSpaceT2 {r t : ℕ} {x : M} :
    T2Space (TensorRSSpace r t I x) := by
  unfold TensorRSSpace
  exact ContinuousLinearMap.instT2Space

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private noncomputable def toSmoothCcTensor
    (g : SmoothRiemannianMetric I M) (r a : ℕ)
    (s : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x)) :
    SmoothCcTensor g r a where
  toSection := s.1
  hasCompactSupport := by
    have hs : IsCompact (closure {x : M | s.1 x ≠ 0}) := by
      simpa only [ContMDiffSection.mem_compactlySupportedSections] using s.2
    have hsupp : {x : M | s.1 x ≠ 0} =
        {x : M | TensorRSSpace.toModel (s.1 x) ≠ 0} := by
      ext x
      constructor
      · intro hx h0
        exact hx (TensorRSSpace.toModel_injective h0)
      · intro hx h0
        exact hx (by rw [h0, TensorRSSpace.toModel_zero])
    have hm : IsCompact (closure {x : M | TensorRSSpace.toModel (s.1 x) ≠ 0}) := by
      simpa only [hsupp] using hs
    simpa only [HasCompactSupport, Function.support, tsupport] using hm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem mem_compactlySupportedSections_of_smoothCcTensor
    (g : SmoothRiemannianMetric I M) (r a : ℕ) (W : SmoothCcTensor g r a) :
    W.toSection ∈ ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x) := by
  rw [ContMDiffSection.mem_compactlySupportedSections]
  have hsupp : {x : M | W.toSection x ≠ 0} =
      {x : M | TensorRSSpace.toModel (W.toSection x) ≠ 0} := by
    ext x
    constructor
    · intro hx h0
      exact hx (TensorRSSpace.toModel_injective h0)
    · intro hx h0
      exact hx (by rw [h0, TensorRSSpace.toModel_zero])
  have hm : IsCompact (closure {x : M | TensorRSSpace.toModel (W.toSection x) ≠ 0}) := by
    simpa only [HasCompactSupport, Function.support, tsupport] using W.hasCompactSupport
  simpa only [hsupp] using hm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem toSmoothCcTensor_add
    (g : SmoothRiemannianMetric I M) (r a : ℕ)
    (s t : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x)) :
    toSmoothCcTensor g r a (s + t) =
      toSmoothCcTensor g r a s + toSmoothCcTensor g r a t := by
  apply SmoothCcTensor.ext
  change ((s + t : ContMDiffSection.compactlySupportedSections (I := I)
    (F := TensorRSModel r a ℝ E)
    (V := fun x : M => TensorRSSpace r a I x)) :
      Cₛ^∞⟮I; TensorRSModel r a ℝ E, (fun x : M => TensorRSSpace r a I x)⟯) =
    (s : Cₛ^∞⟮I; TensorRSModel r a ℝ E,
      (fun x : M => TensorRSSpace r a I x)⟯) +
    (t : Cₛ^∞⟮I; TensorRSModel r a ℝ E,
      (fun x : M => TensorRSSpace r a I x)⟯)
  exact Submodule.coe_add s t

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem toSmoothCcTensor_smul
    (g : SmoothRiemannianMetric I M) (r a : ℕ) (c : ℝ)
    (s : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x)) :
    toSmoothCcTensor g r a (c • s) = c • toSmoothCcTensor g r a s := by
  apply SmoothCcTensor.ext
  change ((c • s : ContMDiffSection.compactlySupportedSections (I := I)
    (F := TensorRSModel r a ℝ E)
    (V := fun x : M => TensorRSSpace r a I x)) :
      Cₛ^∞⟮I; TensorRSModel r a ℝ E, (fun x : M => TensorRSSpace r a I x)⟯) =
    c • (s : Cₛ^∞⟮I; TensorRSModel r a ℝ E,
      (fun x : M => TensorRSSpace r a I x)⟯)
  exact Submodule.coe_smul c s

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem exists_value_local_homTensorRSFieldApply (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (F : SmoothCcTensor g r a → SmoothCcTensor g r c)
    (hadd : ∀ (W₁ W₂ : SmoothCcTensor g r a) (x : M),
      (F (W₁ + W₂)).toSection x = (F W₁).toSection x + (F W₂).toSection x)
    (hsmul : ∀ (k : ℝ) (W : SmoothCcTensor g r a) (x : M),
      (F (k • W)).toSection x = k • (F W).toSection x)
    (hloc : ∀ (W₁ W₂ : SmoothCcTensor g r a) (x : M),
      W₁.toSection x = W₂.toSection x → (F W₁).toSection x = (F W₂).toSection x) :
    ∃ Θ : HomTensorRSField (E := E) (M := M) r a c I,
      ∀ (W : SmoothCcTensor g r a), F W = homTensorRSFieldApply (I := I) (M := M) g r a c Θ W := by
  let T : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x) →
      Cₛ^∞⟮I; TensorRSModel r c ℝ E, (fun x : M => TensorRSSpace r c I x)⟯ :=
    fun s => (F (toSmoothCcTensor (I := I) (M := M) g r a s)).toSection
  have hT_add : ∀ s t : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x), T (s + t) = T s + T t := by
    intro s t
    change (F (toSmoothCcTensor (I := I) (M := M) g r a (s + t))).toSection =
      (F (toSmoothCcTensor (I := I) (M := M) g r a s)).toSection +
      (F (toSmoothCcTensor (I := I) (M := M) g r a t)).toSection
    rw [toSmoothCcTensor_add (I := I) (M := M) (E := E) g r a]
    apply ContMDiffSection.ext
    intro x
    simpa only [ContMDiffSection.coe_add, Pi.add_apply] using
      hadd (toSmoothCcTensor (I := I) (M := M) g r a s)
        (toSmoothCcTensor (I := I) (M := M) g r a t) x
  have hT_smul : ∀ (k : ℝ) (s : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x)), T (k • s) = k • T s := by
    intro k s
    change (F (toSmoothCcTensor (I := I) (M := M) g r a (k • s))).toSection =
      k • (F (toSmoothCcTensor (I := I) (M := M) g r a s)).toSection
    rw [toSmoothCcTensor_smul (I := I) (M := M) (E := E) g r a]
    apply ContMDiffSection.ext
    intro x
    simpa only [ContMDiffSection.coe_smul, Pi.smul_apply] using
      hsmul k (toSmoothCcTensor (I := I) (M := M) g r a s) x
  have hT_loc : ∀ (s t : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x)) (x : M),
      (s : Cₛ^∞⟮I; TensorRSModel r a ℝ E,
        (fun x : M => TensorRSSpace r a I x)⟯) x =
      (t : Cₛ^∞⟮I; TensorRSModel r a ℝ E,
        (fun x : M => TensorRSSpace r a I x)⟯) x → T s x = T t x := by
    intro s t x hst
    exact hloc (toSmoothCcTensor (I := I) (M := M) g r a s)
      (toSmoothCcTensor (I := I) (M := M) g r a t) x (by simpa [toSmoothCcTensor] using hst)
  obtain ⟨Θ, hΘ, hΘ_apply⟩ :=
    DifferentialGeometry.Bundle.Hom.exists_contMDiff_homSection_of_additive_homogeneous_local
      (I := I) (M := M) (F₁ := TensorRSModel r a ℝ E)
      (V₁ := fun x : M => TensorRSSpace r a I x)
      (F₂ := TensorRSModel r c ℝ E)
      (V₂ := fun x : M => TensorRSSpace r c I x)
      T hT_add hT_smul hT_loc
  refine ⟨{ toFun := Θ, contMDiff_toFun := hΘ }, ?_⟩
  intro W
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  let sW : ContMDiffSection.compactlySupportedSections (I := I)
      (F := TensorRSModel r a ℝ E)
      (V := fun x : M => TensorRSSpace r a I x) :=
    ⟨W.toSection, mem_compactlySupportedSections_of_smoothCcTensor (I := I) (M := M) g r a W⟩
  have hsW : toSmoothCcTensor (I := I) (M := M) g r a sW = W := by
    apply SmoothCcTensor.ext
    rfl
  rw [homTensorRSFieldApply_toSection]
  change (F W).toSection x = Θ x (W.toSection x)
  have h := hΘ_apply sW x
  dsimp only [T] at h
  rw [hsW] at h
  simpa only [sW] using h
end Connection
end Geometry
end DifferentialGeometry

end
