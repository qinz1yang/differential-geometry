module

public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTowerNonempty
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

section TensorAlgebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

end TensorAlgebra

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end Restriction

section Composition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end Composition

section PartialTrans

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H₁ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace H₃ C]

def partialDiffeomorphTransMixed
    (Φ : PartialDiffeomorph I₁ I₂ A B ∞) (Ψ : PartialDiffeomorph I₂ I₃ B C ∞) :
    PartialDiffeomorph I₁ I₃ A C ∞ where
  toPartialEquiv := Φ.toPartialEquiv.trans Ψ.toPartialEquiv
  open_source := by
    have hsrc : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source
        = Φ.source ∩ (Φ : A → B) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source Ψ.open_source
  open_target := by
    have htgt : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target
        = Ψ.target ∩ (Ψ.symm : C → B) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Ψ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Ψ.open_target
      Φ.open_target
  contMDiffOn_toFun := by
    have hsrc : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source
        = Φ.source ∩ (Φ : A → B) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Ψ.contMDiffOn_toFun.comp (Φ.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)
  contMDiffOn_invFun := by
    have htgt : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target
        = Ψ.target ∩ (Ψ.symm : C → B) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Φ.symm.contMDiffOn_toFun.comp (Ψ.symm.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)

end PartialTrans

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

end NeckTransport

end DifferentialGeometry.Geometry.Metric

end

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_trans_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
    [T2Space P]
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric I N} {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (Phi : PartialDiffeomorph I DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N P ∞) (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (U W : TopologicalSpace.Opens N) {V : Set P} {times : Set ℝ}
    (hU : (U : Set N) ⊆ Phi.source) (hWU : (W : Set N) ⊆ U)
    (hUV : MapsTo Phi U V) (hV : V ⊆ F.source)
    {order order' : ℕ} {alpha eps : ℝ}
    (C : MetricComparisonOn h k Phi W times order alpha)
    (C' : MetricComparisonOn k g F V times order' eps)
    (horder : order ≤ order') (heps : 0 ≤ eps) (halpha : 0 < alpha)
    (hsmall : alpha ≤ backgroundJetSmallness E order)
    (hC : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ W,
      ∀ v : Fin 2 → TangentSpace I y,
        DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s)
    (hC' : ∀ b s, s ∈ times → ∀ z ∈ Phi '' (U : Set N),
      ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => C'.jet b a z v) times s)
    (hWK : IsCompact (closure (W : Set N))) (hWKU : closure (W : Set N) ⊆ U) :
    Nonempty (MetricComparisonOn h g (fun y => F (Phi y)) W times order
      (alpha + backgroundJetConstant E order * ((order : ℝ) + 1) * eps)) := by
  obtain ⟨chi, hchi, _hcompact, hone, hsupp, _hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hWK U.isOpen hWKU
  obtain ⟨W0, hW0open, hKW0, hW0one⟩ := mem_nhdsSet_iff_exists.mp hone
  have honeW : EqOn chi (fun _ => 1) W := fun y hy => hW0one (hKW0 (subset_closure hy))
  obtain ⟨T⟩ := MetricTransportedErrorTower.nonempty_of_partial_pullback C' h Phi U W
    hU hWU hUV chi hchi hsupp honeW C horder heps halpha hsmall hC'
  exact ⟨MetricComparisonOn.trans C C' T
    (fun _ hy => hUV (hWU hy))
    (fun _ hy => Phi.mdifferentiableAt (by simp) (hU (hWU hy)))
    (fun _ hy => F.mdifferentiableAt (by simp) (hV (hUV (hWU hy))))
    hC⟩

theorem exists_trans_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
    [T2Space P]
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric I N} {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (Phi : PartialDiffeomorph I DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N P ∞) (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (U : TopologicalSpace.Opens N) {V : Set P} {times : Set ℝ}
    (hU : (U : Set N) ⊆ Phi.source) (hV : V ⊆ F.source) (hUV : MapsTo Phi U V)
    {order order' : ℕ} {alpha eps : ℝ}
    (C : MetricComparisonOn h k Phi U times order alpha)
    (C' : MetricComparisonOn k g F V times order' eps)
    (horder : order ≤ order') (heps : 0 ≤ eps) (halpha : 0 < alpha)
    (hsmall : alpha ≤ backgroundJetSmallness E order)
    (hC : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ U,
      ∀ v : Fin 2 → TangentSpace I y,
        DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s)
    (hC' : ∀ b s, s ∈ times → ∀ z ∈ Phi '' (U : Set N),
      ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => C'.jet b a z v) times s)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) :
    Nonempty (MetricComparisonOn h g (fun y => F (Phi y)) K times order
      (alpha + backgroundJetConstant E order * ((order : ℝ) + 1) * eps)) := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨S, hSopen, hKS, hclosureSU, hScompact⟩ :=
    exists_open_between_and_isCompact_closure hK U.isOpen hKU
  have hSU : S ⊆ U := subset_closure.trans hclosureSU
  obtain ⟨T⟩ := MetricComparisonOn.exists_trans_on_open Phi F U ⟨S, hSopen⟩
    hU hSU hUV hV
    (MetricComparisonOn.mono C hSU le_rfl le_rfl)
    C' horder heps halpha hsmall
    (fun b s hs hu y hy v => hC b s hs hu y (hSU hy) v) hC'
    hScompact hclosureSU
  exact ⟨MetricComparisonOn.mono T hKS le_rfl le_rfl⟩

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn
