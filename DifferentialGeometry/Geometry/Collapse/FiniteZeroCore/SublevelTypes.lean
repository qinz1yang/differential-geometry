module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassification
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem nonempty_smoothOrientation_of_ball_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (o : ManifoldOrientation I3 M 3)
    {Ns : Type*} [TopologicalSpace Ns] [ChartedSpace E3 Ns]
    (Ψ : PartialDiffeomorph I3 I3 M Ns ∞) (hΨ : Ψ.target = univ)
    {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ b, NormedAddCommGroup (V b)]
    [∀ b, NormedSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V IB]
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞) :
    Nonempty (SmoothOrientation (IB.prod 𝓘(ℝ, F)) (TotalSpace F V)) := by
  let o' : ManifoldOrientation I3 M (Module.finrank ℝ E3) :=
    Eq.rec (motive := fun m _ => ManifoldOrientation I3 M m) o o.dimension_eq.symm
  let oM := smoothOrientationOfManifoldOrientation I3 o'
  let U : TopologicalSpace.Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hmem : ∀ y : Ns, y ∈ Ψ.symm.source := by
    intro y
    rw [PartialDiffeomorph.symm_source, hΨ]
    exact mem_univ y
  let f : Ns → U := fun y => ⟨Ψ.symm y, by
    have h := Ψ.symm.map_source (hmem y)
    rwa [show Ψ.symm.target = Ψ.source from rfl] at h⟩
  let e : U ≃ₜ Ns :=
    { toFun := fun x : U => Ψ x.val
      invFun := f
      left_inv := fun x : U => by
        apply Subtype.ext
        exact Ψ.left_inv x.property
      right_inv := fun y : Ns => Ψ.right_inv (hmem y)
      continuous_toFun := Ψ.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
        (fun x => x.property)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact Ψ.contMDiffOn_invFun.continuousOn.comp_continuous continuous_id hmem }
  have hf : ContMDiff I3 I3 ∞ (fun x : U => Ψ x.val) := by
    intro x
    rw [contMDiffAt_subtype_iff]
    exact Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds x.property)
  have hg : ContMDiff I3 I3 ∞ e.symm := by
    intro y
    change ContMDiffAt I3 I3 ∞ f y
    have hcomp : ContMDiffAt I3 I3 ∞ (fun y : Ns => (f y).val) y := by
      simpa [f] using Ψ.contMDiffOn_invFun.contMDiffAt (by rw [hΨ]; exact univ_mem)
    exact (ContMDiffAt.subtypeVal_comp_iff U f y).mp hcomp
  let Φ : Diffeomorph I3 (IB.prod 𝓘(ℝ, F)) U (TotalSpace F V) ∞ :=
    { toEquiv := e.toEquiv.trans D.toEquiv.symm
      contMDiff_toFun := D.symm.contMDiff.comp hf
      contMDiff_invFun := hg.comp D.contMDiff }
  exact DifferentialGeometry.Manifold.nonempty_smoothOrientation_of_diffeomorph
    (I := I3) (J := IB.prod 𝓘(ℝ, F)) (o := restrictSmoothOrientation I3 U oM) Φ

def CompactModelSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (oM : ManifoldOrientation I3 M 3) (Nc : Type) [TopologicalSpace Nc] [ChartedSpace E3 Nc]
    (A : Set M) : Prop :=
  A = univ ∧ CompactSpace Nc ∧ Nonempty (Diffeomorph I3 I3 M Nc ∞) ∧
    ∃ P : ConnectedClosedOrientedManifold.{0} 3, IsCompactNonnegativeType P ∧
      ∃ Φ : Diffeomorph I3 I3 M P.Carrier ∞, Φ.preservesOrientation oM P.orientation

def PointSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (V : (Fin 0 → ℝ) → Type)
    (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
    (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
    (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, Fin 0 → ℝ))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 0 → ℝ) ∞ F V)
    (D : Diffeomorph (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
    (hd : Module.finrank ℝ ((Fin 0 → ℝ) × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
    A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
    letI := discCoreChartedSpace D hd T₀ hT₀
    letI := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {y : Nc // ‖(D.symm y).2‖ ≤ T₀} (ClosedCell 3) ∞,
      (∀ y, T₀ * ‖(Φ y).val‖ = ‖(D.symm y.val).2‖) ∧
      ∀ y, ‖(D.symm y.val).2‖ = T₀ ↔ ‖(Φ y).val‖ = 1

def CircleSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (V : AddCircle (1 : ℝ) → Type)
    (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
    (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
    (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V)
    (D : Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
    (hd : Module.finrank ℝ (ℝ × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
    A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
    letI := discCoreChartedSpace D hd T₀ hT₀
    ∃ Φ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.model
        (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier
        {y : Nc // ‖(D.symm y).2‖ ≤ T₀} ∞,
      ∀ y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier,
        DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordHeight (y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{0}).val = 0 ↔
          ‖(D.symm (Φ y).val).2‖ = T₀

def ProjectiveSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B) (_ : IsManifold (𝓡 2) ∞ B)
    (_ : CompactSpace B) (_ : T2Space B) (_ : ConnectedSpace B),
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (V : B → Type)
      (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
      (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
      (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
      (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
      (hd : Module.finrank ℝ (E2 × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
      (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
      A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
      letI := discCoreChartedSpace D hd T₀ hT₀
      ∃ (cb : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold)
        (f : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} → projectiveThreeSpaceLift.{0}.Carrier),
        IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
        range f = {w | w ∉ cb.chart '' Metric.ball (0 : E3) 1} ∧
        ∀ y, f y ∈ cb.chart '' Metric.sphere (0 : E3) 1 ↔ ‖(D.symm y.val).2‖ = T₀

def KleinSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B) (_ : IsManifold (𝓡 2) ∞ B)
    (_ : CompactSpace B) (_ : T2Space B) (_ : ConnectedSpace B),
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (V : B → Type)
      (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
      (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
      (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
      (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
      (hd : Module.finrank ℝ (E2 × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
      (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
      A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
      letI := discCoreChartedSpace D hd T₀ hT₀
      ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
          {y : Nc // ‖(D.symm y).2‖ ≤ T₀} DifferentialGeometry.Topology.ThreeManifold.Seifert.mobiusBundleSet.{0} ∞,
        ∀ y, ‖(D.symm y.val).2‖ = T₀ ↔ DifferentialGeometry.Topology.ThreeManifold.Seifert.mobiusBundleFunction (Φ y).val = 0

end DifferentialGeometry.Geometry.Collapse
