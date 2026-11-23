module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimArcEndExistence
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.RowFaceGeometry
public import DifferentialGeometry.Geometry.Collapse.SmoothCompactOneDomainComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
public import DifferentialGeometry.Geometry.Collapse.SlimEndGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitChoiceWithFreeEnds
public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

abbrev slimPieces3 : SlimPieces W (S.zeroDomainExit hεr).rows M.cusp :=
  slimPiecesOfExits (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint

theorem endSet_mem_slimPiece (e : (S.slimPieces3 B hT hεr A hK).End) {z : W.Carrier}
    (hz : z ∈ (S.slimPieces3 B hT hεr A hK).endSet e) :
    ∃ y : M.X, M.ψ y = z ∧
      y ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  have hU : z ∈ (S.slimPieces3 B hT hεr A hK).union :=
    mem_iUnion.2 ⟨e.1.1, (S.slimPieces3 B hT hεr A hK).endSet_subset e hz⟩
  have hU' : z ∈ (S.stagesAtZ B hT hεr A).cut.slimSet := by
    have h := (slimCutPiecesOfExit (S.slimExitAt3 B hT hεr A hK)).union_eq
    exact h ▸ hU
  rw [S.cut_slimSet_eq_image B hT hεr A (S.zeroDomainExit hεr)] at hU'
  obtain ⟨y, hy, rfl⟩ := hU'
  exact ⟨y, rfl, (S.goodCut B hT hεr).slimSet_eq ▸ hy⟩

theorem zeroPart_fwd {x : M.X}
    (hxM : x ∈ frontier (interior S.chain.zeroUnion)ᶜ)
    (hxS : x ∉ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) :
    ∃ F : (S.slimPieces3 B hT hεr A hK).ResidualFace, Sum.isLeft F = true ∧
      M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).residualSet F := by
  obtain ⟨i, Fm, hxF⟩ := S.exists_zeroFace_of_frontier hεr (S.zeroDomainExit hεr)
    ((S.frontier_M₁_eq_zero hεr) ▸ hxM)
  refine ⟨Sum.inl ⟨Sum.inl ⟨i, Fm⟩, ?_⟩, rfl, hxF⟩
  intro e' hk
  have hsh := slimPiecesOfExits_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint e' _ hk
  have hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet e' := hsh ▸ hxF
  obtain ⟨y, hy, hyS⟩ := S.endSet_mem_slimPiece B hT hεr A hK e' hxe
  rw [M.ψ.injective hy] at hyS
  exact hxS hyS

theorem zeroPart_bwd {x : M.X}
    (F : {F : NeighbourFace (S.zeroDomainExit hεr).rows M.cusp //
      ∀ e, (S.slimPieces3 B hT hεr A hK).endKind e ≠ some F})
    (hxF : M.ψ x ∈ neighbourSet F.1) :
    x ∈ frontier (interior S.chain.zeroUnion)ᶜ ∧
      x ∉ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  obtain ⟨F', hF'⟩ := F
  rcases F' with ⟨i, Fm⟩ | ⟨b, -⟩
  swap
  · exact (IsEmpty.false b).elim
  have hxZ := S.frontier_of_zeroFace hεr (S.zeroDomainExit hεr) i Fm hxF
  refine ⟨(S.frontier_M₁_eq_zero hεr).symm ▸ hxZ, fun hxS => ?_⟩
  obtain ⟨k, b, hkb, hfp⟩ := S.facePoint_arcEnd B hT hεr hxS hxZ
  obtain ⟨e, -, -, hset, hiff⟩ := S.exists_slimEnd_of_arcEnd B hT hεr A hK k b
  have hkind : (S.slimPieces3 B hT hεr A hK).endKind e ≠ none := fun h =>
    (hiff.1 h) (hkb ▸ hfp)
  obtain ⟨F'', hF''⟩ := Option.ne_none_iff_exists'.1 hkind
  have hsh := slimPiecesOfExits_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
    (S.slimExitAt3 B hT hεr A hK).disjoint e F'' hF''
  have hxe : M.ψ x ∈ neighbourSet F'' := by
    rw [← hsh, hset]
    exact ⟨x, hkb, rfl⟩
  rcases F'' with ⟨i', Fm'⟩ | ⟨b', -⟩
  swap
  · exact (IsEmpty.false b').elim
  obtain ⟨p, hp, hpx⟩ := hxF
  obtain ⟨p', hp', hpx'⟩ := hxe
  by_cases hii : i' = i
  · subst hii
    have hpp : p' = p := ((S.zeroDomainExit hεr).rows.piece i').injective (hpx'.trans hpx.symm)
    subst hpp
    have hFm : Fm' = Fm := Component.eq_of_mem hp' hp
    subst hFm
    exact hF' e hF''
  · exact disjoint_left.1 ((S.zeroDomainExit hεr).rows.disjoint hii) ⟨p', hpx'⟩ ⟨p, hpx⟩

theorem newPart_fwd {x : M.X}
    (hxS : x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier))
    (hxM : x ∉ frontier (interior S.chain.zeroUnion)ᶜ) :
    ∃ en : (S.slimPieces3 B hT hεr A hK).NewEnd,
      M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet en.1 := by
  obtain ⟨k, b, hkb⟩ := S.frontier_slim_arcEnd B hT hεr hxS
  obtain ⟨e, -, -, hset, -⟩ := S.exists_slimEnd_of_arcEnd B hT hεr A hK k b
  have hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet e := by
    rw [hset]
    exact ⟨x, hkb, rfl⟩
  by_cases hnone : (S.slimPieces3 B hT hεr A hK).endKind e = none
  · exact ⟨⟨e, hnone⟩, hxe⟩
  · exfalso
    obtain ⟨F'', hF''⟩ := Option.ne_none_iff_exists'.1 hnone
    have hsh := slimPiecesOfExits_shared_eq (S.slimExitAt3 B hT hεr A hK).exit
      (S.slimExitAt3 B hT hεr A hK).disjoint e F'' hF''
    have hxn : M.ψ x ∈ neighbourSet F'' := hsh ▸ hxe
    rcases F'' with ⟨i', Fm'⟩ | ⟨b', -⟩
    · exact hxM ((S.frontier_M₁_eq_zero hεr).symm ▸
        S.frontier_of_zeroFace hεr (S.zeroDomainExit hεr) i' Fm' hxn)
    · exact (IsEmpty.false b').elim

theorem newPart_bwd {x : M.X}
    (en : (S.slimPieces3 B hT hεr A hK).NewEnd)
    (hxe : M.ψ x ∈ (S.slimPieces3 B hT hεr A hK).endSet en.1) :
    x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∧
      x ∉ frontier (interior S.chain.zeroUnion)ᶜ := by
  obtain ⟨k, -, hset, hiff⟩ := S.slim_end_free_iff_not_mem_face_points B hT hεr A hK en.1
  have hxe' : M.ψ x ∈ M.ψ '' (S.chain.slimMap ⁻¹'
      {(S.chain.slimD₃ hεr).arc k (iccEnd en.1.1.2)}) := hset ▸ hxe
  obtain ⟨y, hy, hyx⟩ := hxe'
  have hyx' : y = x := M.ψ.injective hyx
  subst hyx'
  have hfree : (S.chain.slimD₃ hεr).arc k (iccEnd en.1.1.2) ∉ S.chain.slimFacePoints :=
    hiff.1 en.2
  obtain ⟨hfr, hxS⟩ := S.mem_frontier_slim_of_arcEnd B hT hεr k en.1.1.2 hy
  refine ⟨hfr, fun hxM => ?_⟩
  have hfp := S.facePoint_of_frontier_slim B hT hεr hxS hxM
  rw [hy] at hfp
  exact hfree hfp

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
