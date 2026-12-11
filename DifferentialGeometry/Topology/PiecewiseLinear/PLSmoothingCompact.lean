/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.SphereDiffeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundarySurfaceEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartGluing
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SmoothAnnulusTaming
public import DifferentialGeometry.Topology.PiecewiseLinear.SmoothBoundaryDisksTaming
public import DifferentialGeometry.Topology.PiecewiseLinear.ExhaustionGeneral
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndExtension
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Attachment.Coordinates
public import DifferentialGeometry.Topology.Handle.SmoothStage
public import DifferentialGeometry.Topology.Manifold.ClosedBall
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.Manifold.SphereDirection
public import DifferentialGeometry.Topology.Handle.Collar.BoundarySubmanifold
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import DifferentialGeometry.Topology.Handle.SmoothAttachment
public import DifferentialGeometry.Topology.Attachment.CellExtension
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Topology.PiecewiseLinear.ConcaveCornerChart
public import Mathlib.Topology.DiscreteSubset
public import DifferentialGeometry.Topology.Homeomorph.SphereExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismAnnulusChart
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import Mathlib.Analysis.Convex.Caratheodory
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Simplex.NormedBall
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCellBoundary
public import DifferentialGeometry.Topology.SimplicialComplex.FaceFiltration
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCellAttachment
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCellFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodTriangle
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereGluing

@[expose] public section

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_radialCollar_of_isSmoothEmbedding_sphere
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ d) (hdbd : range d ⊆ (𝓡∂ 3).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 3))
      (Θ : EuclideanSpace ℝ (Fin 3) → M),
      0 < a ∧ IsOpen V ∧ range d ⊆ V ∧
      (∀ m ∈ V, 1 ≤ ‖θ m‖ ∧ ‖θ m‖ < 1 + a) ∧
      (∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → Θ v ∈ V) ∧
      (∀ m ∈ V, Θ (θ m) = m) ∧ (∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → θ (Θ v) = v) ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Θ u = d u) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ
        {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a} := by
  classical
  obtain ⟨u₀, hu₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨u₀, hu₀⟩
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨s₀⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  obtain ⟨a, V, θ, Θ, ha, hV, hVd, hθV, hΘV, hΘθ, hθΘ, hzero, hθs, hΘs, _⟩ :=
    DifferentialGeometry.Topology.exists_collar_of_isSmoothEmbedding_boundary
      (n := 2) (M := M) (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      d hd hdbd
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      EuclideanSpace ℝ (Fin 3) := fun p => (1 + p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))
  let φ : EuclideanSpace ℝ (Fin 3) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun v => (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ v, ‖v‖ - 1)
  have hφ_mem : ∀ v : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖v‖ → ‖v‖ < 1 + a →
      φ v ∈ univ ×ˢ Ico (0 : ℝ) a := by
    intro v h1 h2
    exact ⟨mem_univ _, ⟨by change 0 ≤ ‖v‖ - 1; linarith, by change ‖v‖ - 1 < a; linarith⟩⟩
  have hψφ : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ψ (φ v) = v := by
    intro v hv
    change (1 + (‖v‖ - 1)) •
      (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ v :
        EuclideanSpace ℝ (Fin 3)) = v
    rw [show 1 + (‖v‖ - 1) = ‖v‖ by ring]
    exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection s₀ hv
  have hφψ : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      0 ≤ p.2 → φ (ψ p) = p := by
    rintro ⟨x, t⟩ ht
    change 0 ≤ t at ht
    apply Prod.ext
    · apply Subtype.ext
      change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
        ((1 + t) • (x : EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3)) = x
      have htpos : (0 : ℝ) < 1 + t := by linarith
      exact congrArg Subtype.val
        (DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ x htpos)
    · have htpos : (0 : ℝ) < 1 + t := by linarith
      simp only [φ, ψ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      simp only [norm_eq_of_mem_sphere x, mul_one]
      ring
  refine ⟨a, V, fun m => ψ (θ m), fun v => Θ (φ v), ha, hV, hVd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hp : (θ m).2 ∈ Ico (0 : ℝ) a := by
      have hmem : θ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
        rw [← hθV]
        exact ⟨m, hm, rfl⟩
      exact hmem.2
    have hnorm : ‖ψ (θ m)‖ = 1 + (θ m).2 := by
      have hpos : (0 : ℝ) < 1 + (θ m).2 := by linarith [hp.1]
      simp only [ψ, norm_smul, Real.norm_eq_abs,
        abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]
    rw [hnorm]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · intro v h1 h2
    change Θ (φ v) ∈ V
    rw [← hΘV]
    exact ⟨φ v, hφ_mem v h1 h2, rfl⟩
  · intro m hm
    change Θ (φ (ψ (θ m))) = m
    have hp : (θ m).2 ∈ Ico (0 : ℝ) a := by
      have hmem : θ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
        rw [← hθV]
        exact ⟨m, hm, rfl⟩
      exact hmem.2
    rw [hφψ (θ m) hp.1]
    exact hΘθ m hm
  · intro v h1 h2
    have hv : v ≠ 0 := by
      intro hv
      rw [hv, norm_zero] at h1
      linarith
    change ψ (θ (Θ (φ v))) = v
    rw [hθΘ (φ v) (hφ_mem v h1 h2).2]
    exact hψφ v hv
  · intro u
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
    have hφu : φ (u : EuclideanSpace ℝ (Fin 3)) = (u, 0) := by
      apply Prod.ext
      · apply Subtype.ext
        change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
          (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3)) = u
        have h := DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ u one_pos
        rw [one_smul] at h
        exact congrArg Subtype.val h
      · simp only [φ, hnorm, sub_self]
    change Θ (φ (u : EuclideanSpace ℝ (Fin 3))) = d u
    rw [hφu, hzero]
  · have hfst : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun m => ((θ m).1 : EuclideanSpace ℝ (Fin 3))) V :=
      contMDiff_coe_sphere.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hθs)
    have hsnd : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun m => (θ m).2) V :=
      contMDiff_snd.comp_contMDiffOn hθs
    have hcoef : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun m => 1 + (θ m).2) V :=
      contMDiffOn_const.add hsnd
    have hsm := hcoef.smul hfst
    convert hsm using 1
  · let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}
    have hdir : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (𝓡 2) ∞ (DifferentialGeometry.Topology.Manifold.sphereDirection s₀) S :=
      (DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection s₀).mono
        fun v hv h0 => by
          have hv0 : v = 0 := mem_singleton_iff.mp h0
          rw [hv0] at hv
          change 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ∧ _ at hv
          norm_num at hv
    have hnorm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun v => ‖v‖ - 1) S := by
      intro v hv
      have hv0 : v ≠ 0 := by
        intro h
        rw [h] at hv
        change 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ∧ _ at hv
        norm_num at hv
      exact ((contDiffAt_norm ℝ hv0).sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
    have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ S := by
      simpa only [φ] using hdir.prodMk hnorm
    exact hΘs.comp hφs (by
      intro v hv
      exact hφ_mem v hv.1 hv.2)

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective
  adjunctionCell_eq_lower_iff adjunction_inclusions_cover adjunction_t2Space
  isClosedEmbedding_adjunctionLower isClosedEmbedding_adjunctionCell)

noncomputable def halfSpaceShiftFun (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanHalfSpace 3 :=
  if h : 0 ≤ v 0 + s then ⟨v + EuclideanSpace.single 0 s, by simpa using h⟩
  else ⟨0, by simp⟩

theorem halfSpaceShiftFun_val {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ v 0 + s) :
    (halfSpaceShiftFun s v).val = v + EuclideanSpace.single 0 s := by
  simp only [halfSpaceShiftFun, dite_eq_left h]

noncomputable def halfSpaceShift (s : ℝ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3) where
  toFun := halfSpaceShiftFun s
  invFun y := y.val - EuclideanSpace.single 0 s
  source := {v | 0 < v 0 + s}
  target := {y | 0 < y.val 0}
  map_source' := by
    intro v hv
    have hv' : 0 < v 0 + s := hv
    change 0 < (halfSpaceShiftFun s v).val 0
    rw [halfSpaceShiftFun_val hv'.le]
    simpa using hv'
  map_target' := by
    intro y hy
    have hy' : 0 < y.val 0 := hy
    change 0 < (y.val - EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 3)) 0 + s
    simpa using hy'
  left_inv' := by
    intro v hv
    have hv' : 0 < v 0 + s := hv
    change (halfSpaceShiftFun s v).val - EuclideanSpace.single 0 s = v
    rw [halfSpaceShiftFun_val hv'.le, add_sub_cancel_right]
  right_inv' := by
    intro y _
    have h : 0 ≤ (y.val - EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 3)) 0 + s := by
      simpa using y.2
    apply Subtype.ext
    rw [halfSpaceShiftFun_val h, sub_add_cancel]
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).add continuous_const)
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    have hc : Continuous (fun v : {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0 + s} =>
        (⟨v.val + EuclideanSpace.single 0 s, by simpa using v.2.le⟩ : EuclideanHalfSpace 3)) :=
      (continuous_subtype_val.add continuous_const).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc.congr fun v => ?_
    apply Subtype.ext
    exact (halfSpaceShiftFun_val v.2.le).symm
  continuousOn_invFun := (Continuous.sub (f := fun y : EuclideanHalfSpace 3 => y.val)
    (g := fun _ => EuclideanSpace.single 0 s) continuous_subtype_val continuous_const).continuousOn

theorem halfSpaceShift_val {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < v 0 + s) :
    (halfSpaceShift s v).val = v + EuclideanSpace.single 0 s :=
  halfSpaceShiftFun_val h.le

theorem halfSpaceShift_contMDiffOn (s : ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (halfSpaceShift s)
      (halfSpaceShift s).source := by
  intro v hv
  have hv' : 0 < v 0 + s := hv
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨(halfSpaceShift s).continuousOn.continuousAt
    ((halfSpaceShift s).open_source.mem_nhds hv), ?_⟩
  simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq]
  apply ContDiffAt.contDiffWithinAt
  have ha : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w + EuclideanSpace.single 0 s) :=
    contDiff_id.add contDiff_const
  apply ha.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(halfSpaceShift s).open_source.mem_nhds hv] with w hw
  exact halfSpaceShift_val hw

theorem halfSpaceShift_symm_contMDiff (s : ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (halfSpaceShift s).symm := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun y : EuclideanHalfSpace 3 => (𝓡∂ 3) y - EuclideanSpace.single 0 s) :=
    (𝓡∂ 3).contMDiff.sub contMDiff_const
  exact h

theorem exists_isManifold_of_isOpenEmbedding_of_ballChart
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {X : Type} [TopologicalSpace X]
    (U : TopologicalSpace.Opens M) (ι : M → X) (hι : IsOpenEmbedding (fun p : U => ι p.val))
    (κ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) {R : ℝ}
    (hκt : κ.target = Metric.ball 0 R) (hcov : ∀ x, x ∈ ι '' U ∨ x ∈ κ.source)
    (hfwd : ∀ m ∈ U, ι m ∈ κ.source →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun m => κ (ι m)) m)
    (Θ : EuclideanSpace ℝ (Fin 3) → M)
    (hbwd : ∀ v ∈ κ.target, κ.symm v ∈ ι '' U →
      Θ v ∈ U ∧ κ.symm v = ι (Θ v) ∧
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ v) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ X ∧ (𝓡∂ 3).boundary X = ι '' (U ∩ (𝓡∂ 3).boundary M) := by
  classical
  have hshift : ∀ x ∈ κ.source, 0 < (κ x) 0 + (R + 1) := by
    intro x hx
    have hb : κ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := hκt ▸ κ.map_source hx
    have h1 := PiLp.norm_apply_le (κ x) 0
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_abs_le ((κ x) 0)
    rw [mem_ball_zero_iff] at hb
    linarith
  let κ' : OpenPartialHomeomorph X (EuclideanHalfSpace 3) := κ.trans (halfSpaceShift (R + 1))
  have hcov' : ∀ x, x ∈ ι '' U ∨ ∃ j : Unit, x ∈ ((fun _ => κ') j).source := by
    intro x
    rcases hcov x with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨(), hx, hshift x hx⟩
  have hκκ' : ∀ j k : Unit, ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
      (((fun _ => κ') j).symm.trans ((fun _ => κ') k))
      ((((fun _ => κ') j).symm.trans ((fun _ => κ') k)).source) := by
    intro j k
    exact contMDiffOn_id.congr fun y hy => κ'.right_inv hy.1
  have hfwd' : ∀ j : Unit, ∀ m ∈ U, ι m ∈ ((fun _ => κ') j).source →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun m => ((fun _ => κ') j) (ι m)) m := by
    intro j m hm hmS
    have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun m => κ (ι m)) m := hfwd m hm hmS.1
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞
        (halfSpaceShift (R + 1)) (κ (ι m)) :=
      (halfSpaceShift_contMDiffOn (R + 1)).contMDiffAt
        ((halfSpaceShift (R + 1)).open_source.mem_nhds hmS.2)
    have hcomp : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞
        (fun m => halfSpaceShift (R + 1) (κ (ι m))) m :=
      ContMDiffAt.comp (f := fun m => κ (ι m)) (g := halfSpaceShift (R + 1)) m h2 h1
    simpa only [κ', OpenPartialHomeomorph.coe_trans, Function.comp_apply] using hcomp
  have hbwd' : ∀ j : Unit, ∀ y ∈ ((fun _ => κ') j).target,
      ((fun _ => κ') j).symm y ∈ ι '' U →
      (fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j y ∈ U ∧
      ((fun _ => κ') j).symm y =
        ι ((fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j y) ∧
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞
        ((fun _ : Unit => fun y : EuclideanHalfSpace 3 => Θ ((halfSpaceShift (R + 1)).symm y)) j) y := by
    intro j y hy hyU
    have hyU' : κ.symm ((halfSpaceShift (R + 1)).symm y) ∈ ι '' U := hyU
    obtain ⟨hU, heq, hs⟩ := hbwd _ hy.2 hyU'
    refine ⟨hU, ?_, ?_⟩
    · exact heq
    · exact hs.comp y (halfSpaceShift_symm_contMDiff (R + 1)).contMDiffAt
  obtain ⟨cs, hman, hbd⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_isManifold_of_isOpenEmbedding_of_chartFamily
      (n := 3) U ι hι (fun _ : Unit => κ') hcov' hκκ' hfwd' _ hbwd'
  refine ⟨cs, hman, ?_⟩
  ext x
  constructor
  · intro hx
    rcases hcov x with hxU | hxS
    · obtain ⟨m, hm, rfl⟩ := hxU
      exact ⟨m, ⟨hm, (hbd m hm).mp hx⟩, rfl⟩
    · have hxS' : x ∈ κ'.source := ⟨hxS, hshift x hxS⟩
      have hnb : ¬ (𝓡∂ 3).IsBoundaryPoint x := by
        intro hb
        rw [isBoundaryPoint_iff_any_chart_real (𝓡∂ 3) hxS'] at hb
        rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
        have hpos : 0 < (κ' x).val 0 := (κ'.map_source hxS').1
        exact (ne_of_gt hpos) hb.symm
      exact absurd hx hnb
  · rintro ⟨m, ⟨hm, hmb⟩, rfl⟩
    exact (hbd m hm).mpr hmb

theorem isSmoothHandleStage_adjunction_of_radialCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M}
    (hψ : IsClosedEmbedding ψ) (Ext : P ≃ₜ ClosedCell 3)
    (hExt : ∀ z, ‖(Ext z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ z ∈ range i)
    {a : ℝ} {V : Set M} {θ : M → EuclideanSpace ℝ (Fin 3)}
    {Θ : EuclideanSpace ℝ (Fin 3) → M} (ha : 0 < a) (hV : IsOpen V)
    (hθV : ∀ m ∈ V, 1 ≤ ‖θ m‖ ∧ ‖θ m‖ < 1 + a)
    (hΘV : ∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → Θ v ∈ V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → θ (Θ v) = v)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ
      {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ)) := by
  classical
  let shift : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 + a)
  let ExtZ : P → EuclideanSpace ℝ (Fin 3) := fun z => (Ext z : EuclideanSpace ℝ (Fin 3))
  let O : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}
  have hExtRange : range ExtZ = {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact (Ext z).2
    · intro hv
      obtain ⟨z, hz⟩ := Ext.surjective (⟨v, hv⟩ : ClosedCell 3)
      exact ⟨z, by change (Ext z : EuclideanSpace ℝ (Fin 3)) = v; rw [hz]⟩
  have hExt' : IsClosedEmbedding ExtZ := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact continuous_subtype_val.comp Ext.continuous
    · intro x y h
      exact Ext.injective (Subtype.ext h)
  have hHO : ∀ p ∈ O, p ∈ range ExtZ → p ∈ range (ExtZ ∘ i) := by
    rintro p ⟨hp1, -⟩ hpR
    obtain ⟨b, rfl⟩ := hpR
    have hb : (ExtZ b) ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    have hn : ‖ExtZ b‖ = 1 := le_antisymm hb hp1
    obtain ⟨z, hz⟩ := (hExt b).mp hn
    exact ⟨z, by simp only [Function.comp_apply, hz]⟩
  have hiO : ∀ z, ExtZ (i z) ∈ O := by
    intro z
    have hn : ‖ExtZ (i z)‖ = 1 := (hExt (i z)).mpr ⟨z, rfl⟩
    exact ⟨hn.ge, by rw [hn]; linarith⟩
  have hOcl : closure O ∩ range ExtZ ⊆ O := by
    rintro p ⟨hpc, hpR⟩
    rw [hExtRange] at hpR
    have hcl : closure O ⊆ {v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + a} := by
      refine closure_minimal ?_ ?_
      · rintro v ⟨h1, h2⟩
        exact ⟨h1, h2.le⟩
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
    obtain ⟨h1, -⟩ := hcl hpc
    exact ⟨h1, lt_of_le_of_lt hpR (by linarith)⟩
  have hθVO : MapsTo θ V O := hθV
  have hΘOV : MapsTo Θ O V := fun p hp => hΘV p hp.1 hp.2
  let D : Unit → Set (EuclideanSpace ℝ (Fin 3)) := fun _ => Metric.ball 0 (1 + a)
  have hD : ∀ j : Unit, IsOpen (D j) := fun _ => Metric.isOpen_ball
  let Tg : Unit → Set (EuclideanHalfSpace 3) := fun _ => {y | ‖y.val - shift‖ < 1 + a}
  have hTg : ∀ j : Unit, IsOpen (Tg j) := by
    intro j
    exact isOpen_lt (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
      continuous_const
  let ζ : Unit → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ p => p + shift
  let ζinv : Unit → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ y => y - shift
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ < 1 + a → 0 ≤ (p + shift) 0 := by
    intro p hp
    have h1 : ‖p 0‖ ≤ ‖p‖ := PiLp.norm_apply_le p 0
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_abs_le (p 0)
    have h3 : 0 < p 0 + (1 + a) := by linarith
    have h4 : (p + shift) 0 = p 0 + (1 + a) := by simp [shift]
    rw [h4]
    exact h3.le
  have hζ : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O →
      0 ≤ ζ j p 0 ∧ toHalfSpace (ζ j p) ∈ Tg j := by
    intro j p hp _
    have hp' : ‖p‖ < 1 + a := by simpa [D] using hp
    have h0 := hcoord p hp'
    refine ⟨by simpa [ζ] using h0, ?_⟩
    have hval : (toHalfSpace (ζ j p)).val = p + shift :=
      toHalfSpace_val (by simpa [ζ] using h0)
    simp only [Tg, Set.mem_ofPred_eq]
    rw [hval]
    simpa [ζ] using hp'
  have hζinv : ∀ j : Unit, ∀ y ∈ Tg j,
      ζinv j y.val ∈ D j ∧ ζinv j y.val ∈ range ExtZ ∪ O := by
    intro j y hy
    have hy' : ‖y.val - shift‖ < 1 + a := hy
    refine ⟨by simpa [D, ζinv] using hy', ?_⟩
    by_cases hle : ‖y.val - shift‖ ≤ 1
    · exact Or.inl (by rw [hExtRange]; simpa [ζinv] using hle)
    · exact Or.inr ⟨(not_le.mp hle).le, by simpa [ζinv] using hy'⟩
  have hleft : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O → ζinv j (ζ j p) = p := by
    intro j p _ _
    simp [ζ, ζinv]
  have hright : ∀ j : Unit, ∀ y ∈ Tg j, ζ j (ζinv j y.val) = y.val := by
    intro j y _
    simp [ζ, ζinv]
  have hζc : ∀ j : Unit, ContinuousOn (ζ j) (D j ∩ (range ExtZ ∪ O)) := by
    intro j
    exact (continuous_id.add continuous_const).continuousOn
  have hζinvc : ∀ j : Unit,
      ContinuousOn (fun y : EuclideanHalfSpace 3 => ζinv j y.val) (Tg j) := by
    intro j
    exact (continuous_subtype_val.sub continuous_const).continuousOn
  have hA : ∀ j : Unit, ∀ y ∈ Tg j, ζinv j y.val ∉ (∅ : Set (EuclideanSpace ℝ (Fin 3))) →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanHalfSpace 3 => ζinv j y.val) y := by
    intro j y _ _
    have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanHalfSpace 3 => y.val - shift) :=
      (𝓡∂ 3).contMDiff.sub contMDiff_const
    exact h.contMDiffAt
  have hB : ∀ j : Unit, ∀ p ∈ D j, p ∈ range ExtZ ∪ O →
      p ∉ (∅ : Set (EuclideanSpace ℝ (Fin 3))) → ContDiffAt ℝ ∞ (ζ j) p := by
    intro j p _ _ _
    exact (contDiff_id.add contDiff_const).contDiffAt
  have hDcov : ∀ b, ExtZ b ∈ D () := by
    intro b
    have hb : ExtZ b ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    simpa [D] using lt_of_le_of_lt hb (by linarith)
  have hFr : ∀ j : Unit, ∀ b, ExtZ b ∈ D j →
      (ζ j (ExtZ b) 0 = 0 ↔ b ∈ (∅ : Set P)) := by
    intro j b _
    have hb : ExtZ b ∈ {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ 1} := by
      rw [← hExtRange]
      exact ⟨b, rfl⟩
    have hle : |(ExtZ b) 0| ≤ 1 := by
      have h1 : ‖(ExtZ b) 0‖ ≤ ‖ExtZ b‖ := PiLp.norm_apply_le (ExtZ b) 0
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 hb
    have hpos : 0 < (ζ j (ExtZ b)) 0 := by
      have h2 := neg_abs_le ((ExtZ b) 0)
      have h3 : 0 < (ExtZ b) 0 + (1 + a) := by linarith
      simpa [ζ, shift] using h3
    constructor
    · intro hzero
      exact (ne_of_gt hpos) hzero
    · intro hempty
      exact absurd hempty (by simp)
  simpa only [Set.image_empty, Set.union_empty] using
    DifferentialGeometry.Topology.Handle.isSmoothHandleStage_adjunction_of_collared_boundaryEmbedding hi hψ hExt' hHO hiO hOcl
    hV hθVO hΘOV hΘθ (fun p hp => hθΘ p hp.1 hp.2) hΘi hθs hΘs D hD Tg hTg ζ ζinv hζ hζinv hleft hright hζc hζinvc
    (Rim := ∅) (by simp) hA hB (fun _ => ()) (by
      intro j p _ hp
      exact absurd hp (by simp)) (fun b => ⟨(), hDcov b⟩) (Fr := ∅) hFr

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_closedCell_homeomorph_of_range_eq {M : Type} [TopologicalSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsEmbedding ψ) (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hd : IsEmbedding d) (hrange : range d = range ψ) :
    ∃ Ext : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ≃ₜ ClosedCell 3,
      (∀ z, ‖(Ext z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ z.val ∈ stdSimplexBoundary 3) ∧
      ∀ (z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3})
        (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (u : EuclideanSpace ℝ (Fin 3)) = Ext z.val → d u = ψ z := by
  classical
  let c₀ := DifferentialGeometry.Topology.Attachment.stdSimplexClosedCellHomeomorph 3
  have hcb : ∀ x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4),
      ‖((c₀ x : ClosedCell 3) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
        x.val ∈ stdSimplexBoundary 3 := by
    intro x
    change ‖((DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm x).val : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    simpa [stdSimplexBoundary, DifferentialGeometry.Simplex.boundary] using
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
        (e := (EuclideanSpace.equiv (Fin 3) ℝ).symm) x)
  let a₀ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hψ.toHomeomorph.trans ((Homeomorph.setCongr hrange.symm).trans hd.toHomeomorph.symm)
  have ha₀ : ∀ z, d (a₀ z) = ψ z := by
    intro z
    have h := hd.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr hrange.symm) (hψ.toHomeomorph z))
    exact congrArg Subtype.val h
  let c₀B : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} ≃ₜ CellBoundary 3 :=
    { toFun := fun z => ⟨(c₀ z.val : EuclideanSpace ℝ (Fin 3)), (hcb _).mpr z.2⟩
      invFun := fun u => ⟨c₀.symm (cellBoundaryInclusion 3 u), (hcb _).mp (by
        rw [Homeomorph.apply_symm_apply]
        exact u.2)⟩
      left_inv := fun z => by
        apply Subtype.ext
        have h : cellBoundaryInclusion 3 ⟨(c₀ z.val : EuclideanSpace ℝ (Fin 3)),
            (hcb _).mpr z.2⟩ = c₀ z.val := Subtype.ext rfl
        change c₀.symm (cellBoundaryInclusion 3 ⟨(c₀ z.val : EuclideanSpace ℝ (Fin 3)),
          (hcb _).mpr z.2⟩) = z.val
        rw [h, Homeomorph.symm_apply_apply]
      right_inv := fun u => by
        apply Subtype.ext
        exact congrArg (fun w : ClosedCell 3 => (w : EuclideanSpace ℝ (Fin 3)))
          (c₀.apply_symm_apply (cellBoundaryInclusion 3 u))
      continuous_toFun :=
        (continuous_subtype_val.comp (c₀.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (c₀.symm.continuous.comp (continuous_cellBoundaryInclusion 3)).subtype_mk _ }
  let sCB : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ CellBoundary 3 :=
    Homeomorph.setCongr (t := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1})
      (by ext x; exact mem_sphere_zero_iff_norm)
  let β : CellBoundary 3 ≃ₜ CellBoundary 3 := c₀B.symm.trans (a₀.trans sCB)
  refine ⟨c₀.trans (closedCellHomeomorphExtension β), fun z => ?_, fun z u hu => ?_⟩
  · change ‖(closedCellHomeomorphExtension β (c₀ z) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    rw [norm_closedCellHomeomorphExtension]
    exact hcb z
  · have hz : c₀ z.val = cellBoundaryInclusion 3 (c₀B z) := Subtype.ext rfl
    have hExt : (closedCellHomeomorphExtension β (c₀ z.val) : EuclideanSpace ℝ (Fin 3)) =
        (a₀ z : EuclideanSpace ℝ (Fin 3)) := by
      rw [hz, closedCellHomeomorphExtension_boundary]
      change ((sCB (a₀ (c₀B.symm (c₀B z)))) : EuclideanSpace ℝ (Fin 3)) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
    have hu' : u = a₀ z := Subtype.ext (hu.trans hExt)
    rw [hu', ha₀]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isSmoothHandleStage_adjunction_three
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ d) (hdbd : range d ⊆ (𝓡∂ 3).boundary M)
    (hrange : range d = range ψ) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ)) := by
  obtain ⟨a, V, θ, Θ, ha, hV, -, hθV, hΘV, hΘθ, hθΘ, hΘd, hθs, hΘs⟩ :=
    exists_radialCollar_of_isSmoothEmbedding_sphere d hd hdbd
  obtain ⟨Ext, hExt1, hExt2⟩ :=
    exists_closedCell_homeomorph_of_range_eq ψ hψ.isEmbedding d hd.isEmbedding hrange
  have hA : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} :=
    hψ.compactSpace
  have hi : IsClosedEmbedding (Subtype.val :
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  refine isSmoothHandleStage_adjunction_of_radialCollar hi hψ Ext (fun z => ?_) ha hV hθV hΘV
    hΘθ hθΘ (fun z => ?_) hθs hΘs
  · rw [hExt1, Subtype.range_coe]
    rfl
  · have hn : ‖(Ext z.val : EuclideanSpace ℝ (Fin 3))‖ = 1 := (hExt1 _).mpr z.2
    have hmem : (Ext z.val : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_sphere_zero_iff_norm.mpr hn
    have h1 := hΘd ⟨_, hmem⟩
    have h2 := hExt2 z ⟨_, hmem⟩ rfl
    exact h1.trans h2

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Complex
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def slabChartVec (σ c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * p.2 + c, p.1 0, p.1 1]

noncomputable def slabChartInv (σ c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (cornerChartPlane y, σ * (y 0 - c))

def slabChartTarget (σ c : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Set (EuclideanHalfSpace 3) :=
  {y | slabChartInv σ c y.val ∈ D}

theorem slabChartVec_zero_coord (σ c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabChartVec σ c p 0 = σ * p.2 + c := rfl

theorem slabChartInv_vec {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabChartInv σ c (slabChartVec σ c p) = p := by
  have h1 : cornerChartPlane (slabChartVec σ c p) = p.1 := by
    ext i
    fin_cases i <;> simp [cornerChartPlane, slabChartVec]
  have h2 : σ * (slabChartVec σ c p 0 - c) = p.2 := by
    rw [slabChartVec_zero_coord, add_sub_cancel_right, ← mul_assoc, hσ, one_mul]
  exact Prod.ext h1 h2

theorem slabChartVec_inv {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    slabChartVec σ c (slabChartInv σ c y) = y := by
  ext i
  fin_cases i
  · change σ * (σ * (y 0 - c)) + c = y 0
    rw [← mul_assoc, hσ, one_mul, sub_add_cancel]
  · simp [cornerChartPlane, slabChartVec, slabChartInv]
  · simp [cornerChartPlane, slabChartVec, slabChartInv]

theorem contDiff_cornerChartPlane : ContDiff ℝ ∞ cornerChartPlane := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).contDiff
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff

theorem contDiff_slabChartVec (σ c : ℝ) : ContDiff ℝ ∞ (slabChartVec σ c) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => σ * p.2 + c
    exact (contDiff_const.mul contDiff_snd).add contDiff_const
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst

theorem contDiff_slabChartInv (σ c : ℝ) : ContDiff ℝ ∞ (slabChartInv σ c) :=
  contDiff_cornerChartPlane.prodMk (contDiff_const.mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.sub contDiff_const))

theorem isOpen_slabChartTarget (σ c : ℝ) {D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hD : IsOpen D) : IsOpen (slabChartTarget σ c D) :=
  hD.preimage ((contDiff_slabChartInv σ c).continuous.comp continuous_subtype_val)

theorem slabChart_mem {σ c : ℝ} (hσ : σ * σ = 1) {D W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ D, (p ∈ W ↔ 0 ≤ σ * p.2 + c)) :
    ∀ p ∈ D, p ∈ W → 0 ≤ slabChartVec σ c p 0 ∧
      toHalfSpace (slabChartVec σ c p) ∈ slabChartTarget σ c D := by
  intro p hp hpW
  have h0 : 0 ≤ slabChartVec σ c p 0 := (hW p hp).mp hpW
  refine ⟨h0, ?_⟩
  change slabChartInv σ c (toHalfSpace (slabChartVec σ c p)).val ∈ D
  rw [toHalfSpace_val h0, slabChartInv_vec hσ]
  exact hp

theorem slabChart_inv_mem {σ c : ℝ} (hσ : σ * σ = 1)
    {D W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW : ∀ p ∈ D, (p ∈ W ↔ 0 ≤ σ * p.2 + c)) :
    ∀ y ∈ slabChartTarget σ c D, slabChartInv σ c y.val ∈ D ∧ slabChartInv σ c y.val ∈ W := by
  intro y hy
  refine ⟨hy, (hW _ hy).mpr ?_⟩
  change 0 ≤ σ * (σ * (y.val 0 - c)) + c
  rw [← mul_assoc, hσ, one_mul, sub_add_cancel]
  exact y.2

theorem contMDiffAt_slabChartInv (σ c : ℝ) (y : EuclideanHalfSpace 3) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (fun y : EuclideanHalfSpace 3 => slabChartInv σ c y.val) y :=
  contMDiffAt_comp_val_of_contDiffWithinAt
    (contDiff_slabChartInv σ c).contDiffAt.contDiffWithinAt

noncomputable def cornerModelVec (L : ℝ × ℝ → ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1)

noncomputable def cornerModelInv (Linv : ℝ × ℝ → ℝ × ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((Linv ((cornerChartInvZ y).re, (cornerChartInvZ y).im)).1 •
      (‖cornerChartPlane y‖⁻¹ • cornerChartPlane y),
    (Linv ((cornerChartInvZ y).re, (cornerChartInvZ y).im)).2)

def cornerModelSource (L : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 ≠ 0 ∧ L (‖p.1‖, p.2) ∈ Ω}

def cornerModelTarget (Ω : Set (ℝ × ℝ)) : Set (EuclideanHalfSpace 3) :=
  {y | cornerChartPlane y.val ≠ 0 ∧
    ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) ∈ Ω}

theorem isOpen_cornerModelSource {L : ℝ × ℝ → ℝ × ℝ} (hL : Continuous L) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) : IsOpen (cornerModelSource L Ω) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (hΩ.preimage (hL.comp ((continuous_norm.comp continuous_fst).prodMk continuous_snd)))

theorem isOpen_cornerModelTarget {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (cornerModelTarget Ω) := by
  have hS : IsOpen {y : EuclideanHalfSpace 3 | cornerChartPlane y.val ≠ 0} :=
    isOpen_ne_fun (contDiff_cornerChartPlane.continuous.comp continuous_subtype_val)
      continuous_const
  have hc : ContinuousOn (fun y : EuclideanHalfSpace 3 =>
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im))
      {y : EuclideanHalfSpace 3 | cornerChartPlane y.val ≠ 0} :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp_continuousOn
      continuousOn_cornerChartInv).comp continuous_subtype_val.continuousOn
      fun y hy => ⟨y.2, hy⟩
  exact hc.isOpen_inter_preimage hS hΩ

theorem cornerChartVec_facts {a b : ℝ} (hab : (a : ℂ) + b * I ∈ concaveQuadrant)
    (hab1 : ‖(a : ℂ) + b * I‖ < 1) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    cornerChartInvZ (cornerChartVec a b (‖w‖⁻¹ • w)) = a + b * I ∧
      cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w)) ≠ 0 ∧
      ‖cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w))‖⁻¹ •
        cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w)) = ‖w‖⁻¹ • w := by
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw
  refine ⟨cornerChartInvZ_cornerChartVec hab hab1 hu, ?_,
    cornerChartPlane_normalize hab hab1 hu⟩
  intro h0
  have hn := norm_cornerChartPlane_cornerChartVec hab hab1 hu
  rw [h0, norm_zero] at hn
  have h := abs_im_concaveCornerMap_lt hab hab1
  linarith [(abs_lt.mp h).1]

theorem cornerModelInv_facts {Linv : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) {y : EuclideanHalfSpace 3} (hy : y ∈ cornerModelTarget Ω) :
    (cornerModelInv Linv y.val).1 ≠ 0 ∧
      (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) =
        Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) ∧
      ‖(cornerModelInv Linv y.val).1‖⁻¹ • (cornerModelInv Linv y.val).1 =
        ‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val := by
  obtain ⟨hP, hq⟩ := hy
  have hr := hΩr _ hq
  have hu : ‖‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val‖ = 1 := norm_smul_inv_norm hP
  have hn : ‖(cornerModelInv Linv y.val).1‖ =
      (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 := by
    change ‖(Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 •
      (‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val)‖ = _
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    linarith
  · rw [hn]
    rfl
  · rw [hn]
    change (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1⁻¹ •
      (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 •
        (‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val) = _
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem cornerModel_mem {L : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ1 : ∀ q ∈ Ω, ‖((q.1 : ℂ) + q.2 * I)‖ < 1) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → 0 ≤ cornerModelVec L p 0 ∧
      toHalfSpace (cornerModelVec L p) ∈ cornerModelTarget Ω := by
  intro p hp hpW
  have hQ := (hW p hp).mp hpW
  obtain ⟨hZ, hP, -⟩ := cornerChartVec_facts hQ (hΩ1 _ hp.2) hp.1
  have h0 : 0 ≤ cornerModelVec L p 0 := cornerChartVec_nonneg hQ _
  refine ⟨h0, ?_⟩
  change cornerChartPlane (toHalfSpace (cornerModelVec L p)).val ≠ 0 ∧
    ((cornerChartInvZ (toHalfSpace (cornerModelVec L p)).val).re,
      (cornerChartInvZ (toHalfSpace (cornerModelVec L p)).val).im) ∈ Ω
  rw [toHalfSpace_val h0]
  refine ⟨hP, ?_⟩
  change ((cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1))).re, (cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1
      (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1))).im) ∈ Ω
  rw [hZ]
  simpa using hp.2

theorem cornerModel_inv_mem {L Linv : ℝ × ℝ → ℝ × ℝ} (hLL : ∀ q, L (Linv q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ y ∈ cornerModelTarget Ω, cornerModelInv Linv y.val ∈ cornerModelSource L Ω ∧
      cornerModelInv Linv y.val ∈ W := by
  intro y hy
  obtain ⟨hne, hpair, -⟩ := cornerModelInv_facts hΩr hy
  have hLq : L (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) =
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) := by
    rw [hpair, hLL]
  have hsrc : cornerModelInv Linv y.val ∈ cornerModelSource L Ω := by
    refine ⟨hne, ?_⟩
    rw [hLq]
    exact hy.2
  refine ⟨hsrc, (hW _ hsrc).mpr ?_⟩
  rw [hLq]
  simp only [Complex.re_add_im]
  exact cornerChartInvZ_mem y.2

theorem cornerModel_left {L Linv : ℝ × ℝ → ℝ × ℝ} (hLinvL : ∀ q, Linv (L q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩ1 : ∀ q ∈ Ω, ‖((q.1 : ℂ) + q.2 * I)‖ < 1)
    {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → cornerModelInv Linv (cornerModelVec L p) = p := by
  intro p hp hpW
  have hQ := (hW p hp).mp hpW
  obtain ⟨hZ, -, hN⟩ := cornerChartVec_facts hQ (hΩ1 _ hp.2) hp.1
  have hq : ((cornerChartInvZ (cornerModelVec L p)).re,
      (cornerChartInvZ (cornerModelVec L p)).im) = L (‖p.1‖, p.2) := by
    change ((cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1))).re, (cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1
      (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1))).im) = _
    rw [hZ]
    simp
  have hu : ‖cornerChartPlane (cornerModelVec L p)‖⁻¹ • cornerChartPlane (cornerModelVec L p) =
      ‖p.1‖⁻¹ • p.1 := hN
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
  unfold cornerModelInv
  rw [hq, hu, hLinvL]
  refine Prod.ext ?_ rfl
  change ‖p.1‖ • ‖p.1‖⁻¹ • p.1 = p.1
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem cornerModel_right {L Linv : ℝ × ℝ → ℝ × ℝ} (hLL : ∀ q, L (Linv q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) :
    ∀ y ∈ cornerModelTarget Ω, cornerModelVec L (cornerModelInv Linv y.val) = y.val := by
  intro y hy
  obtain ⟨-, hpair, hdir⟩ := cornerModelInv_facts hΩr hy
  unfold cornerModelVec
  rw [hpair, hdir, hLL]
  exact cornerChartVec_inv y.2 hy.1

theorem continuousOn_cornerModelVec {L : ℝ × ℝ → ℝ × ℝ} (hL : Continuous L) {Ω : Set (ℝ × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ContinuousOn (cornerModelVec L) (cornerModelSource L Ω ∩ W) := by
  have hLp : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => L (‖p.1‖, p.2)) :=
    hL.comp ((continuous_norm.comp continuous_fst).prodMk continuous_snd)
  have hdir : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖⁻¹ • p.1)
      (cornerModelSource L Ω ∩ W) :=
    ((continuous_norm.comp continuous_fst).continuousOn.inv₀
      fun p hp => by exact norm_ne_zero_iff.mpr hp.1.1).smul continuous_fst.continuousOn
  have hg : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) (cornerModelSource L Ω ∩ W) :=
    (continuous_fst.comp hLp).continuousOn.prodMk
      ((continuous_snd.comp hLp).continuousOn.prodMk hdir)
  have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) (cornerModelSource L Ω ∩ W)
      {q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) | (q.1 : ℂ) + q.2.1 * I ∈ concaveQuadrant} :=
    fun p hp => (hW p hp.1).mp hp.2
  have hc := continuousOn_cornerChartVec.comp hg hmaps
  exact hc

theorem continuousOn_cornerModelInv {Linv : ℝ × ℝ → ℝ × ℝ} (hLinv : Continuous Linv)
    (Ω : Set (ℝ × ℝ)) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => cornerModelInv Linv y.val)
      (cornerModelTarget Ω) := by
  have hG : ContinuousOn (fun y : EuclideanHalfSpace 3 =>
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im,
        ‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val)) (cornerModelTarget Ω) :=
    continuousOn_cornerChartInv.comp continuous_subtype_val.continuousOn
      fun y hy => ⟨y.2, hy.1⟩
  have hF : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((Linv (t.1, t.2.1)).1 • t.2.2, (Linv (t.1, t.2.1)).2)) := by
    have h1 : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => Linv (t.1, t.2.1)) :=
      hLinv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact ((continuous_fst.comp h1).smul (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp h1)
  exact hF.comp_continuousOn hG

theorem contMDiffAt_cornerModelInv {Linv : ℝ × ℝ → ℝ × ℝ} (hLinv : ContDiff ℝ ∞ Linv)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) :
    ∀ y ∈ cornerModelTarget Ω,
      (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) ≠ Linv 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => cornerModelInv Linv y.val) y := by
  intro y hy hne
  obtain ⟨-, hpair, -⟩ := cornerModelInv_facts hΩr hy
  have hZ : cornerChartInvZ y.val ≠ 0 := by
    intro h0
    apply hne
    rw [hpair, h0]
    rfl
  have hG := contDiffAt_cornerChartInv y.2 hy.1 hZ
  have hF : ContDiff ℝ ∞ (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((Linv (t.1, t.2.1)).1 • t.2.2, (Linv (t.1, t.2.1)).2)) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => Linv (t.1, t.2.1)) :=
      hLinv.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    exact ((contDiff_fst.comp h1).smul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_snd.comp h1)
  have h := hF.contDiffAt.comp y.val hG
  exact contMDiffAt_comp_val_of_contDiffWithinAt h.contDiffWithinAt

theorem contDiffAt_cornerModelVec {L Linv : ℝ × ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hLinvL : ∀ q, Linv (L q) = q) {Ω : Set (ℝ × ℝ)} {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → (‖p.1‖, p.2) ≠ Linv 0 →
      ContDiffAt ℝ ∞ (cornerModelVec L) p := by
  intro p hp hpW hne
  have hQ := (hW p hp).mp hpW
  have hq0 : ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ≠ 0 := by
    intro h0
    apply hne
    have h1 : (L (‖p.1‖, p.2)).1 = 0 := by simpa using congrArg Complex.re h0
    have h2 : (L (‖p.1‖, p.2)).2 = 0 := by simpa using congrArg Complex.im h0
    have h3 : L (‖p.1‖, p.2) = 0 := Prod.ext h1 h2
    rw [← h3, hLinvL]
  have hN : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) p :=
    (contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst
  have hLp : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => L (‖p.1‖, p.2)) p :=
    hL.contDiffAt.comp p (hN.prodMk contDiffAt_snd)
  have hdir : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖⁻¹ • p.1) p :=
    (hN.inv (norm_ne_zero_iff.mpr hp.1)).smul contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) p :=
    (contDiffAt_fst.comp p hLp).prodMk ((contDiffAt_snd.comp p hLp).prodMk hdir)
  have hc := (contDiffAt_cornerChartVec hQ hq0 (‖p.1‖⁻¹ • p.1)).comp p hg
  exact hc

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Complex Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_closedBall_zero_prod_iff {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]

theorem ofReal_add_mul_I_mem_concaveQuadrant_iff (x y : ℝ) :
    (x : ℂ) + y * I ∈ concaveQuadrant ↔ 0 ≤ x ∨ 0 ≤ y := by
  simp [concaveQuadrant]

theorem norm_ofReal_add_mul_I_lt_one {x y : ℝ} (h : |x| + |y| < 1) : ‖(x : ℂ) + y * I‖ < 1 := by
  calc ‖(x : ℂ) + y * I‖ ≤ |((x : ℂ) + y * I).re| + |((x : ℂ) + y * I).im| :=
        norm_le_abs_re_add_abs_im _
    _ = |x| + |y| := by simp
    _ < 1 := h

def twoHandleCollar (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ < 1 + a ∧ |p.2| < 3 / 2}

def twoHandleInterior (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (‖p.1‖ < 1 + a ∧ |p.2| < 1) ∨ (1 < ‖p.1‖ ∧ ‖p.1‖ < 1 + a ∧ |p.2| < 3 / 2)}

def twoHandleFaceBottom : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 4 ∧ p.2 < 0}

def twoHandleFaceTop : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 4 ∧ 0 < p.2}

noncomputable def twoHandleCornerDomain (a : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(1 / 2)) a ×ˢ Ioo (-(1 / 2)) (1 / 2)

def twoHandleBottomL (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - 1, q.2 + 1)

def twoHandleBottomLinv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + 1, q.2 - 1)

def twoHandleTopL (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - 1, 1 - q.2)

def twoHandleTopLinv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + 1, 1 - q.2)

def twoHandleRim : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | ‖p.1‖ = 1 ∧ |p.2| = 1}

noncomputable def twoHandleRimIndex (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 5 :=
  if p.2 < 0 then 3 else 4

noncomputable def twoHandleChartSource (a : ℝ) : Fin 5 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ![twoHandleInterior a, twoHandleFaceBottom, twoHandleFaceTop,
    cornerModelSource twoHandleBottomL (twoHandleCornerDomain a),
    cornerModelSource twoHandleTopL (twoHandleCornerDomain a)]

noncomputable def twoHandleChartTarget (a : ℝ) : Fin 5 → Set (EuclideanHalfSpace 3) :=
  ![slabChartTarget 1 2 (twoHandleInterior a), slabChartTarget 1 1 twoHandleFaceBottom,
    slabChartTarget (-1) 1 twoHandleFaceTop, cornerModelTarget (twoHandleCornerDomain a),
    cornerModelTarget (twoHandleCornerDomain a)]

noncomputable def twoHandleChartVec :
    Fin 5 → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![slabChartVec 1 2, slabChartVec 1 1, slabChartVec (-1) 1, cornerModelVec twoHandleBottomL,
    cornerModelVec twoHandleTopL]

noncomputable def twoHandleChartInv :
    Fin 5 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![slabChartInv 1 2, slabChartInv 1 1, slabChartInv (-1) 1, cornerModelInv twoHandleBottomLinv,
    cornerModelInv twoHandleTopLinv]

theorem contDiff_twoHandleBottomL : ContDiff ℝ ∞ twoHandleBottomL :=
  (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.add contDiff_const)

theorem contDiff_twoHandleBottomLinv : ContDiff ℝ ∞ twoHandleBottomLinv :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.sub contDiff_const)

theorem contDiff_twoHandleTopL : ContDiff ℝ ∞ twoHandleTopL :=
  (contDiff_fst.sub contDiff_const).prodMk (contDiff_const.sub contDiff_snd)

theorem contDiff_twoHandleTopLinv : ContDiff ℝ ∞ twoHandleTopLinv :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_const.sub contDiff_snd)

theorem twoHandleBottomL_Linv (q : ℝ × ℝ) : twoHandleBottomL (twoHandleBottomLinv q) = q := by
  simp [twoHandleBottomL, twoHandleBottomLinv]

theorem twoHandleBottomLinv_L (q : ℝ × ℝ) : twoHandleBottomLinv (twoHandleBottomL q) = q := by
  simp [twoHandleBottomL, twoHandleBottomLinv]

theorem twoHandleTopL_Linv (q : ℝ × ℝ) : twoHandleTopL (twoHandleTopLinv q) = q := by
  simp [twoHandleTopL, twoHandleTopLinv]

theorem twoHandleTopLinv_L (q : ℝ × ℝ) : twoHandleTopLinv (twoHandleTopL q) = q := by
  simp [twoHandleTopL, twoHandleTopLinv]

theorem twoHandleCornerDomain_norm_lt {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ q ∈ twoHandleCornerDomain a, ‖((q.1 : ℂ) + q.2 * I)‖ < 1 := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  apply norm_ofReal_add_mul_I_lt_one
  have e1 : |q.1| < 1 / 2 := abs_lt.mpr ⟨h1, by linarith⟩
  have e2 : |q.2| < 1 / 2 := abs_lt.mpr ⟨h3, h4⟩
  linarith

theorem twoHandleCornerDomain_bottom_pos (a : ℝ) :
    ∀ q ∈ twoHandleCornerDomain a, 0 < (twoHandleBottomLinv q).1 := by
  rintro q ⟨⟨h1, -⟩, -⟩
  change 0 < q.1 + 1
  linarith

theorem twoHandleCornerDomain_top_pos (a : ℝ) :
    ∀ q ∈ twoHandleCornerDomain a, 0 < (twoHandleTopLinv q).1 := by
  rintro q ⟨⟨h1, -⟩, -⟩
  change 0 < q.1 + 1
  linarith

theorem isOpen_twoHandleCornerDomain (a : ℝ) : IsOpen (twoHandleCornerDomain a) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem twoHandleInterior_mem_iff {a : ℝ} :
    ∀ p ∈ twoHandleInterior a, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ 1 * p.2 + 2) := by
  intro p hp
  constructor
  · intro _
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3⟩
    · linarith [(abs_lt.mp h2).1]
    · linarith [(abs_lt.mp h3).1]
  · intro _
    rw [mem_union, mem_closedBall_zero_prod_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, h2.le⟩
      · refine Or.inr ⟨(not_le.mp hw).le, h1, ?_⟩
        linarith
    · exact Or.inr ⟨h1.le, h2, h3⟩

theorem twoHandleFaceBottom_mem_iff (a : ℝ) :
    ∀ p ∈ twoHandleFaceBottom, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ 1 * p.2 + 1) := by
  rintro p ⟨h1, h2⟩
  rw [mem_union, mem_closedBall_zero_prod_iff]
  constructor
  · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
    · linarith [(abs_le.mp h3).1]
    · linarith
  · intro h3
    refine Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleFaceTop_mem_iff (a : ℝ) :
    ∀ p ∈ twoHandleFaceTop, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ -1 * p.2 + 1) := by
  rintro p ⟨h1, h2⟩
  rw [mem_union, mem_closedBall_zero_prod_iff]
  constructor
  · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
    · linarith [(abs_le.mp h3).2]
    · linarith
  · intro h3
    refine Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleBottom_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource twoHandleBottomL (twoHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
        ((twoHandleBottomL (‖p.1‖, p.2)).1 : ℂ) + (twoHandleBottomL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [twoHandleBottomL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [twoHandleBottomL]
  constructor
  · rintro (⟨-, h5⟩ | ⟨h5, -⟩)
    · right
      linarith [(abs_le.mp h5).1]
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact Or.inr ⟨(not_le.mp hw).le, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleTop_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource twoHandleTopL (twoHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
        ((twoHandleTopL (‖p.1‖, p.2)).1 : ℂ) + (twoHandleTopL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [twoHandleTopL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [twoHandleTopL]
  constructor
  · rintro (⟨-, h5⟩ | ⟨h5, -⟩)
    · right
      linarith [(abs_le.mp h5).2]
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact Or.inr ⟨(not_le.mp hw).le, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem isOpen_twoHandleChartSource (a : ℝ) (j : Fin 5) : IsOpen (twoHandleChartSource a j) := by
  have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
    continuous_norm.comp continuous_fst
  have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
    continuous_abs.comp continuous_snd
  fin_cases j
  · exact ((isOpen_lt hn continuous_const).inter (isOpen_lt hs continuous_const)).union
      ((isOpen_lt continuous_const hn).inter
        ((isOpen_lt hn continuous_const).inter (isOpen_lt hs continuous_const)))
  · exact (isOpen_lt hn continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  · exact (isOpen_lt hn continuous_const).inter (isOpen_lt continuous_const continuous_snd)
  · exact isOpen_cornerModelSource contDiff_twoHandleBottomL.continuous
      (isOpen_twoHandleCornerDomain a)
  · exact isOpen_cornerModelSource contDiff_twoHandleTopL.continuous
      (isOpen_twoHandleCornerDomain a)

theorem isOpen_twoHandleChartTarget (a : ℝ) (j : Fin 5) : IsOpen (twoHandleChartTarget a j) := by
  fin_cases j
  · exact isOpen_slabChartTarget 1 2 (isOpen_twoHandleChartSource a 0)
  · exact isOpen_slabChartTarget 1 1 (isOpen_twoHandleChartSource a 1)
  · exact isOpen_slabChartTarget (-1) 1 (isOpen_twoHandleChartSource a 2)
  · exact isOpen_cornerModelTarget (isOpen_twoHandleCornerDomain a)
  · exact isOpen_cornerModelTarget (isOpen_twoHandleCornerDomain a)

theorem twoHandleChart_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      0 ≤ twoHandleChartVec j p 0 ∧
        toHalfSpace (twoHandleChartVec j p) ∈ twoHandleChartTarget a j := by
  fin_cases j
  · exact slabChart_mem (by norm_num) twoHandleInterior_mem_iff
  · exact slabChart_mem (by norm_num) (twoHandleFaceBottom_mem_iff a)
  · exact slabChart_mem (by norm_num) (twoHandleFaceTop_mem_iff a)
  · exact cornerModel_mem (twoHandleCornerDomain_norm_lt ha2) (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_mem (twoHandleCornerDomain_norm_lt ha2) (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_inv_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartInv j y.val ∈ twoHandleChartSource a j ∧
      twoHandleChartInv j y.val ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a := by
  fin_cases j
  · exact slabChart_inv_mem (by norm_num) twoHandleInterior_mem_iff
  · exact slabChart_inv_mem (by norm_num) (twoHandleFaceBottom_mem_iff a)
  · exact slabChart_inv_mem (by norm_num) (twoHandleFaceTop_mem_iff a)
  · exact cornerModel_inv_mem twoHandleBottomL_Linv (twoHandleCornerDomain_bottom_pos a)
      (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_inv_mem twoHandleTopL_Linv (twoHandleCornerDomain_top_pos a)
      (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_left {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      twoHandleChartInv j (twoHandleChartVec j p) = p := by
  fin_cases j
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 2 p
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 1 p
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 1 p
  · exact cornerModel_left twoHandleBottomLinv_L (twoHandleCornerDomain_norm_lt ha2)
      (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_left twoHandleTopLinv_L (twoHandleCornerDomain_norm_lt ha2)
      (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_right (a : ℝ) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartVec j (twoHandleChartInv j y.val) = y.val := by
  fin_cases j
  · exact fun y _ => slabChartVec_inv (by norm_num) 2 y.val
  · exact fun y _ => slabChartVec_inv (by norm_num) 1 y.val
  · exact fun y _ => slabChartVec_inv (by norm_num) 1 y.val
  · exact cornerModel_right twoHandleBottomL_Linv (twoHandleCornerDomain_bottom_pos a)
  · exact cornerModel_right twoHandleTopL_Linv (twoHandleCornerDomain_top_pos a)

theorem continuousOn_twoHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ContinuousOn (twoHandleChartVec j)
      (twoHandleChartSource a j ∩ (Metric.closedBall 0 1 ∪ twoHandleCollar a)) := by
  fin_cases j
  · exact (contDiff_slabChartVec 1 2).continuous.continuousOn
  · exact (contDiff_slabChartVec 1 1).continuous.continuousOn
  · exact (contDiff_slabChartVec (-1) 1).continuous.continuousOn
  · exact continuousOn_cornerModelVec contDiff_twoHandleBottomL.continuous
      (twoHandleBottom_mem_iff ha2)
  · exact continuousOn_cornerModelVec contDiff_twoHandleTopL.continuous
      (twoHandleTop_mem_iff ha2)

theorem continuousOn_twoHandleChartInv (a : ℝ) (j : Fin 5) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => twoHandleChartInv j y.val)
      (twoHandleChartTarget a j) := by
  fin_cases j
  · exact ((contDiff_slabChartInv 1 2).continuous.comp continuous_subtype_val).continuousOn
  · exact ((contDiff_slabChartInv 1 1).continuous.comp continuous_subtype_val).continuousOn
  · exact ((contDiff_slabChartInv (-1) 1).continuous.comp continuous_subtype_val).continuousOn
  · exact continuousOn_cornerModelInv contDiff_twoHandleBottomLinv.continuous _
  · exact continuousOn_cornerModelInv contDiff_twoHandleTopLinv.continuous _

theorem mem_twoHandleRim_of_eq_bottomLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = twoHandleBottomLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [twoHandleBottomLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem mem_twoHandleRim_of_eq_topLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = twoHandleTopLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [twoHandleTopLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem contMDiffAt_twoHandleChartInv (a : ℝ) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartInv j y.val ∉ twoHandleRim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => twoHandleChartInv j y.val) y := by
  fin_cases j
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 2 y
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 1 y
  · exact fun y _ _ => contMDiffAt_slabChartInv (-1) 1 y
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_twoHandleBottomLinv
      (twoHandleCornerDomain_bottom_pos a) y hy fun h => hne (mem_twoHandleRim_of_eq_bottomLinv h)
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_twoHandleTopLinv
      (twoHandleCornerDomain_top_pos a) y hy fun h => hne (mem_twoHandleRim_of_eq_topLinv h)

theorem contDiffAt_twoHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      p ∉ twoHandleRim → ContDiffAt ℝ ∞ (twoHandleChartVec j) p := by
  fin_cases j
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 2).contDiffAt
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 1).contDiffAt
  · exact fun p _ _ _ => (contDiff_slabChartVec (-1) 1).contDiffAt
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_twoHandleBottomL twoHandleBottomLinv_L
      (twoHandleBottom_mem_iff ha2) p hp hW fun h => hne (mem_twoHandleRim_of_eq_bottomLinv h)
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_twoHandleTopL twoHandleTopLinv_L
      (twoHandleTop_mem_iff ha2) p hp hW fun h => hne (mem_twoHandleRim_of_eq_topLinv h)

theorem twoHandleChart_rim (a : ℝ) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ twoHandleRim → j = twoHandleRimIndex p := by
  fin_cases j
  · rintro p (⟨-, h2⟩ | ⟨h1, -⟩) ⟨h3, h4⟩
    · rw [h4] at h2
      norm_num at h2
    · rw [h3] at h1
      norm_num at h1
  · rintro p ⟨h1, -⟩ ⟨h3, -⟩
    rw [h3] at h1
    norm_num at h1
  · rintro p ⟨h1, -⟩ ⟨h3, -⟩
    rw [h3] at h1
    norm_num at h1
  · rintro p ⟨-, -, -, h2⟩ -
    simp only [twoHandleBottomL] at h2
    have hs : p.2 < 0 := by linarith
    exact (ite_eq_left hs).symm
  · rintro p ⟨-, -, -, h1⟩ -
    simp only [twoHandleTopL] at h1
    have hs : ¬ p.2 < 0 := by linarith
    exact (ite_eq_right hs).symm

theorem twoHandleChart_cover {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ Metric.closedBall 0 1) : ∃ j, p ∈ twoHandleChartSource a j := by
  obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hp
  by_cases hs1 : |p.2| < 1
  · exact ⟨0, Or.inl ⟨by linarith, hs1⟩⟩
  have hs2 : |p.2| = 1 := le_antisymm hs (not_lt.mp hs1)
  rcases (abs_eq (zero_le_one' ℝ)).mp hs2 with h | h
  · by_cases hw3 : ‖p.1‖ < 3 / 4
    · exact ⟨2, hw3, by linarith⟩
    · have hne : p.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw3
        norm_num at hw3
      refine ⟨4, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [twoHandleTopL, h] <;> linarith
  · by_cases hw3 : ‖p.1‖ < 3 / 4
    · exact ⟨1, hw3, by linarith⟩
    · have hne : p.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw3
        norm_num at hw3
      refine ⟨3, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [twoHandleBottomL, h] <;> linarith

theorem twoHandleChart_zero_coord_eq_zero_iff {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 →
      (twoHandleChartVec j p 0 = 0 ↔ |p.2| = 1) := by
  fin_cases j
  · rintro p (⟨-, h2⟩ | ⟨h1, -⟩) hp
    · obtain ⟨h3, -⟩ := abs_lt.mp h2
      change 1 * p.2 + 2 = 0 ↔ _
      constructor
      · intro h
        linarith
      · intro h
        rw [h] at h2
        norm_num at h2
    · have := (mem_closedBall_zero_prod_iff.mp hp).1
      exfalso
      linarith
  · rintro p ⟨-, h2⟩ hp
    have h3 := (mem_closedBall_zero_prod_iff.mp hp).2
    change 1 * p.2 + 1 = 0 ↔ _
    rw [abs_of_neg h2]
    constructor <;> intro h <;> linarith
  · rintro p ⟨-, h2⟩ hp
    have h3 := (mem_closedBall_zero_prod_iff.mp hp).2
    change -1 * p.2 + 1 = 0 ↔ _
    rw [abs_of_pos h2]
    constructor <;> intro h <;> linarith
  · intro p hp hpb
    have hQ := (twoHandleBottom_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, -, h3, h4⟩ := hp
    simp only [twoHandleBottomL] at h3 h4
    change cornerChartVec (twoHandleBottomL (‖p.1‖, p.2)).1 (twoHandleBottomL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [twoHandleBottomL]
    obtain ⟨hs1, -⟩ := abs_le.mp hs
    rw [abs_of_neg (by linarith : p.2 < 0)]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩
  · intro p hp hpb
    have hQ := (twoHandleTop_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, -, h3, h4⟩ := hp
    simp only [twoHandleTopL] at h3 h4
    change cornerChartVec (twoHandleTopL (‖p.1‖, p.2)).1 (twoHandleTopL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [twoHandleTopL]
    obtain ⟨-, hs2⟩ := abs_le.mp hs
    rw [abs_of_pos (by linarith : 0 < p.2)]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩

theorem isSmoothHandleStage_adjunction_of_twoHandleCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Ext : P → EuclideanSpace ℝ (Fin 2) × ℝ} (hExt : IsClosedEmbedding Ext)
    (hExtr : range Ext = Metric.closedBall 0 1) (hExti : ∀ b, ‖(Ext b).1‖ = 1 ↔ b ∈ range i)
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {V : Set M} (hV : IsOpen V)
    {θ : M → EuclideanSpace ℝ (Fin 2) × ℝ} {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    (hθV : MapsTo θ V (twoHandleCollar a)) (hΘO : MapsTo Θ (twoHandleCollar a) V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ p ∈ twoHandleCollar a, θ (Θ p) = p)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (twoHandleCollar a)) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪
        adjunctionCell i ψ '' {b | |(Ext b).2| = 1}) := by
  have hExtball : ∀ b, Ext b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
    fun b => hExtr ▸ mem_range_self b
  have hWeq : range Ext ∪ twoHandleCollar a = Metric.closedBall 0 1 ∪ twoHandleCollar a := by
    rw [hExtr]
  refine DifferentialGeometry.Topology.Handle.isSmoothHandleStage_adjunction_of_collared_boundaryEmbedding hi hψ hExt ?_ ?_ ?_ hV hθV hΘO hΘθ hθΘ
    hΘi hθs hΘs (twoHandleChartSource a) (isOpen_twoHandleChartSource a)
    (twoHandleChartTarget a) (isOpen_twoHandleChartTarget a) twoHandleChartVec twoHandleChartInv
    ?_ ?_ ?_ (twoHandleChart_right a) ?_ (continuousOn_twoHandleChartInv a) (Rim := twoHandleRim)
    ?_ (contMDiffAt_twoHandleChartInv a) ?_ twoHandleRimIndex (twoHandleChart_rim a) ?_ ?_
  · rintro p hp ⟨b, rfl⟩
    have h1 : ‖(Ext b).1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_prod_iff.mp (hExtball b)).1 hp.1
    obtain ⟨z, rfl⟩ := (hExti b).mp h1
    exact ⟨z, rfl⟩
  · intro z
    have h1 : ‖(Ext (i z)).1‖ = 1 := (hExti _).mpr ⟨z, rfl⟩
    have h2 := (mem_closedBall_zero_prod_iff.mp (hExtball (i z))).2
    exact ⟨h1.ge, by linarith, by linarith⟩
  · rw [hExtr]
    rintro p ⟨hpc, hpb⟩
    have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
      continuous_norm.comp continuous_fst
    have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
      continuous_abs.comp continuous_snd
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 + a ∧ |p.2| ≤ 3 / 2} :=
      (isClosed_le continuous_const hn).inter
        ((isClosed_le hn continuous_const).inter (isClosed_le hs continuous_const))
    have hsub : closure (twoHandleCollar a) ⊆ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 + a ∧ |p.2| ≤ 3 / 2} :=
      closure_minimal (fun q hq => ⟨hq.1, hq.2.1.le, hq.2.2.le⟩) hcl
    obtain ⟨h1, -, -⟩ := hsub hpc
    obtain ⟨h3, h4⟩ := mem_closedBall_zero_prod_iff.mp hpb
    exact ⟨h1, by linarith, by linarith⟩
  · rw [hWeq]
    exact twoHandleChart_mem ha2
  · rw [hWeq]
    exact twoHandleChart_inv_mem ha2
  · rw [hWeq]
    exact twoHandleChart_left ha2
  · rw [hWeq]
    exact continuousOn_twoHandleChartVec ha2
  · rw [hExtr]
    intro p hp
    exact mem_closedBall_zero_prod_iff.mpr ⟨hp.1.le, hp.2.le⟩
  · rw [hWeq]
    exact contDiffAt_twoHandleChartVec ha2
  · intro b
    exact twoHandleChart_cover ha (hExtball b)
  · intro j b hj
    exact twoHandleChart_zero_coord_eq_zero_iff ha2 j (Ext b) hj (hExtball b)

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_twoHandleCollar_of_isSmoothEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hfbd : range f ⊆ (𝓡∂ 3).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M),
      0 < a ∧ a ≤ 1 / 2 ∧ IsOpen V ∧ MapsTo θ V (twoHandleCollar a) ∧
      MapsTo Θ (twoHandleCollar a) V ∧ (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p ∈ twoHandleCollar a, θ (Θ p) = p) ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
        Θ ((u : EuclideanSpace ℝ (Fin 2)), s) = f (u, (s + 1) / 2)) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (twoHandleCollar a) := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let N := S × ℝ
  let J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
      (EuclideanSpace ℝ (Fin 1) × ℝ) := (𝓡 1).prod 𝓘(ℝ, ℝ)
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2) := ⟨by simp⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let _ : (𝓡 1).Boundaryless := inferInstance
  let _ : 𝓘(ℝ, ℝ).Boundaryless := inferInstance
  let _ : J.Boundaryless := ModelWithCorners.range_eq_univ_prod (𝓡 1) 𝓘(ℝ, ℝ)
  let _ : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) S :=
    EuclideanSpace.instChartedSpaceSphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let _ : IsManifold (𝓡 1) ω S :=
    EuclideanSpace.instIsManifoldSphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℝ) N :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) S ℝ ℝ
  let _ : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ω N := IsManifold.prod S ℝ
  let _ : IsManifold J ∞ N := inferInstanceAs
    (IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (S × ℝ))
  obtain ⟨a₀, V₀, θ₀, Θ₀, ha₀, hV₀, -, hθ₀V, hΘ₀V, hΘ₀θ₀, hθ₀Θ₀, hzero₀, hθ₀s, hΘ₀s, _⟩ :=
    DifferentialGeometry.Topology.exists_collar_of_isSmoothEmbedding_boundary
      (n := 2) (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (H := EuclideanSpace ℝ (Fin 1) × ℝ) (J := J) (M := M) (N := N) f hf hfbd
  obtain ⟨u₀, hu₀⟩ : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let s₀ : S := ⟨u₀, hu₀⟩
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa : a ≤ a₀ := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  let ψ : N × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => ((1 + q.2) • (q.1.1 : EuclideanSpace ℝ (Fin 2)), 2 * q.1.2 - 1)
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ → N × ℝ :=
    fun p => ((DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1,
      (p.2 + 1) / 2), ‖p.1‖ - 1)
  let O : Set (N × ℝ) :=
    {q | q.1.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) ∧ q.2 < a}
  let W : Set M := V₀ ∩ θ₀ ⁻¹' O
  have hO : IsOpen O := by
    dsimp [O]
    exact (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt continuous_snd continuous_const)
  have hW : IsOpen W := hθ₀s.continuousOn.isOpen_inter_preimage hV₀ hO
  have hθmemV : ∀ m ∈ W, θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
    intro m hm
    have h0 : θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a₀ := by
      rw [← hθ₀V]
      exact ⟨m, hm.1, rfl⟩
    exact ⟨mem_univ _, ⟨h0.2.1, hm.2.2⟩⟩
  have hφ_mem : MapsTo φ (twoHandleCollar a) (univ ×ˢ Ico (0 : ℝ) a) := by
    intro p hp
    refine ⟨mem_univ _, ⟨by change 0 ≤ ‖p.1‖ - 1; linarith [hp.1],
      by change ‖p.1‖ - 1 < a; linarith [hp.2.1]⟩⟩
  have hφ_mem₀ : MapsTo φ (twoHandleCollar a) (univ ×ˢ Ico (0 : ℝ) a₀) := by
    intro p hp
    refine ⟨mem_univ _, ⟨by change 0 ≤ ‖p.1‖ - 1; linarith [hp.1],
      by change ‖p.1‖ - 1 < a₀; linarith [hp.2.1]⟩⟩
  have hψφ : ∀ p ∈ twoHandleCollar a, ψ (φ p) = p := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hp0 : p.1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      linarith
    apply Prod.ext
    · change (1 + (‖p.1‖ - 1)) •
        (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1 :
          EuclideanSpace ℝ (Fin 2)) = p.1
      rw [show 1 + (‖p.1‖ - 1) = ‖p.1‖ by ring]
      exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection s₀ hp0
    · change 2 * ((p.2 + 1) / 2) - 1 = p.2
      ring
  have hφψ : ∀ q : N × ℝ, q.2 ∈ Ico (0 : ℝ) a → q.1.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) →
      φ (ψ q) = q := by
    rintro ⟨⟨x, s⟩, t⟩ ⟨ht0, hta⟩ hs
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
          ((1 + t) • (x : EuclideanSpace ℝ (Fin 2))) :
            EuclideanSpace ℝ (Fin 2)) = x
        have htpos : (0 : ℝ) < 1 + t := by linarith
        exact congrArg Subtype.val
          (DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ x htpos)
      · change (2 * s - 1 + 1) / 2 = s
        ring
    · change ‖(1 + t) • (x : EuclideanSpace ℝ (Fin 2))‖ - 1 = t
      have htpos : (0 : ℝ) < 1 + t := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      simp only [norm_eq_of_mem_sphere x, mul_one]
      ring
  have hθ_mem : MapsTo (fun m => ψ (θ₀ m)) W (twoHandleCollar a) := by
    intro m hm
    have hq : θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a := hθmemV m hm
    obtain ⟨ht0, hta⟩ := hq.2
    simp only [twoHandleCollar, Set.mem_ofPred_eq, ψ]
    constructor
    · rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + (θ₀ m).2),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    constructor
    · rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + (θ₀ m).2),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    · rw [abs_lt]
      constructor <;> linarith [hm.2.1.1, hm.2.1.2]
  have hΘ_mem : MapsTo (fun p => Θ₀ (φ p)) (twoHandleCollar a) W := by
    intro p hp
    have hq₀ : φ p ∈ univ ×ˢ Ico (0 : ℝ) a₀ := hφ_mem₀ hp
    refine ⟨?_, ?_⟩
    · rw [← hΘ₀V]
      exact ⟨φ p, hq₀, rfl⟩
    · change θ₀ (Θ₀ (φ p)) ∈ O
      rw [hθ₀Θ₀ (φ p) hq₀.2]
      constructor
      · change (p.2 + 1) / 2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)
        constructor <;> linarith [abs_lt.mp hp.2.2]
      · change ‖p.1‖ - 1 < a
        linarith [hp.2.1]
  have hΘθ : ∀ m ∈ W, (fun p => Θ₀ (φ p)) ((fun m => ψ (θ₀ m)) m) = m := by
    intro m hm
    change Θ₀ (φ (ψ (θ₀ m))) = m
    rw [hφψ (θ₀ m) (hθmemV m hm).2 hm.2.1]
    exact hΘ₀θ₀ m hm.1
  have hθΘ : ∀ p ∈ twoHandleCollar a, (fun m => ψ (θ₀ m)) ((fun p => Θ₀ (φ p)) p) = p := by
    intro p hp
    change ψ (θ₀ (Θ₀ (φ p))) = p
    rw [hθ₀Θ₀ (φ p) (hφ_mem₀ hp).2]
    exact hψφ p hp
  have hzero : ∀ (u : S) (s : ℝ),
      (fun p => Θ₀ (φ p)) ((u : EuclideanSpace ℝ (Fin 2)), s) = f (u, (s + 1) / 2) := by
    intro u s
    have hu : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere u
    have hdir : DifferentialGeometry.Topology.Manifold.sphereDirection s₀
        (u : EuclideanSpace ℝ (Fin 2)) = u := by
      have h := DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ u one_pos
      rw [one_smul] at h
      exact h
    have hphi : φ ((u : EuclideanSpace ℝ (Fin 2)), s) = ((u, (s + 1) / 2), 0) := by
      apply Prod.ext
      · apply Prod.ext
        · exact hdir
        · rfl
      · simp only [φ, hu, sub_self]
    change Θ₀ (φ ((u : EuclideanSpace ℝ (Fin 2)), s)) = f (u, (s + 1) / 2)
    rw [hphi, hzero₀]
  have hψs : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ ψ := by
    have hq2 : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => q.2) := contMDiff_snd
    have hq1 : ContMDiff (J.prod 𝓘(ℝ, ℝ)) J ∞
        (fun q : N × ℝ => q.1) := contMDiff_fst
    have hs2 : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun q : N => q.2) := contMDiff_snd
    have hcoef : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => 1 + q.2) :=
      contMDiff_const.add hq2
    have hSfst : ContMDiff J (𝓡 1) ∞ (fun q : N => q.1) := contMDiff_fst
    have hsphere : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : N × ℝ => ((q.1.1 : S) : EuclideanSpace ℝ (Fin 2))) :=
      contMDiff_coe_sphere.comp (hSfst.comp hq1)
    have hfirst : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : N × ℝ => (1 + q.2) • ((q.1.1 : S) : EuclideanSpace ℝ (Fin 2))) :=
      hcoef.smul hsphere
    have hax : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => q.1.2) := hs2.comp hq1
    have hsecond : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => 2 * q.1.2 - 1) :=
      (contMDiff_const.mul hax).sub contMDiff_const
    simpa only [ψ] using hfirst.prodMk_space hsecond
  have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ φ
      (twoHandleCollar a) := by
    have hdir : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
          DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1)
        (twoHandleCollar a) :=
      (DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection s₀).comp
        contDiff_fst.contMDiff.contMDiffOn (by
          intro p hp h0
          have hp1 : 1 ≤ ‖p.1‖ := hp.1
          rw [mem_singleton_iff.mp h0] at hp1
          norm_num at hp1)
    have hax : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.2 + 1) / 2) (twoHandleCollar a) :=
      ((contDiff_snd.add contDiff_const).div_const 2).contMDiff.contMDiffOn
    have hN : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) J ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
          (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1, (p.2 + 1) / 2))
        (twoHandleCollar a) := by
      simpa only [J] using hdir.prodMk hax
    have hheight : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖ - 1) (twoHandleCollar a) := by
      intro p hp
      have hp0 : p.1 ≠ 0 := by
        intro h
        have hp1 : 1 ≤ ‖p.1‖ := hp.1
        rw [h] at hp1
        norm_num at hp1
      have hnorm : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) p :=
        (contDiffAt_norm ℝ hp0).comp p contDiffAt_fst
      exact (hnorm.sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
    simpa only [φ] using hN.prodMk hheight
  have hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (fun m => ψ (θ₀ m)) W :=
    hψs.comp_contMDiffOn (hθ₀s.mono inter_subset_left)
  have hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
      (fun p => Θ₀ (φ p)) (twoHandleCollar a) :=
    hΘ₀s.comp hφs (fun p hp => hφ_mem₀ hp)
  exact ⟨a, W, (fun m => ψ (θ₀ m)), (fun p => Θ₀ (φ p)), ha, ha2, hW,
    hθ_mem, hΘ_mem, hΘθ, hθΘ, hzero, hθs, hΘs⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def prismCylinderMap
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (((prismBallHomeomorph p).1 : EuclideanSpace ℝ (Fin 2)),
    2 * ((prismBallHomeomorph p).2 : ℝ) - 1)

theorem prismCylinderMap_snd
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    (prismCylinderMap p).2 = 2 * p.val.2 - 1 := rfl

theorem norm_prismCylinderMap_fst_eq_one_iff
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    ‖(prismCylinderMap p).1‖ = 1 ↔ p.val.1 ∈ stdSimplexBoundary 2 := by
  rw [← prismBallHomeomorph_mem_sphere_iff p, mem_sphere_zero_iff_norm]
  rfl

theorem continuous_prismCylinderMap : Continuous prismCylinderMap :=
  (continuous_subtype_val.comp (continuous_fst.comp prismBallHomeomorph.continuous)).prodMk
    ((continuous_const.mul (continuous_subtype_val.comp
      (continuous_snd.comp prismBallHomeomorph.continuous))).sub continuous_const)

theorem prismCylinderMap_injective : Function.Injective prismCylinderMap := by
  intro p p' h
  apply prismBallHomeomorph.injective
  have h1 := congrArg Prod.fst h
  have h2 : 2 * p.val.2 - 1 = 2 * p'.val.2 - 1 := congrArg Prod.snd h
  refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
  change p.val.2 = p'.val.2
  linarith

theorem range_prismCylinderMap : range prismCylinderMap = closedBall 0 1 := by
  ext q
  rw [mem_closedBall_zero_prod_iff]
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := (prismBallHomeomorph p).1.2
    obtain ⟨h2, h3⟩ := p.2.2
    refine ⟨mem_closedBall_zero_iff.mp h1, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [prismCylinderMap_snd]
      linarith
    · rw [prismCylinderMap_snd]
      linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨h2a, h2b⟩ := abs_le.mp h2
    have hI : (q.2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨prismBallHomeomorph.symm (⟨q.1, mem_closedBall_zero_iff.mpr h1⟩, ⟨_, hI⟩), ?_⟩
    change (((prismBallHomeomorph (prismBallHomeomorph.symm _)).1 : EuclideanSpace ℝ (Fin 2)),
      2 * ((prismBallHomeomorph (prismBallHomeomorph.symm _)).2 : ℝ) - 1) = q
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext rfl ?_
    change 2 * ((q.2 + 1) / 2) - 1 = q.2
    ring

theorem abs_snd_eq_one_iff_norm_eq_one {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hs : q ∉ cylinderSide) (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1) :
    |q.2| = 1 ↔ ‖q‖ = 1 := by
  constructor
  · intro h
    have h1 := (mem_closedBall_zero_prod_iff.mp hq).1
    rw [Prod.norm_def, Real.norm_eq_abs, h]
    exact max_eq_right h1
  · intro h
    exact (norm_fst_lt_one_of_notMem_cylinderSide h hs).2

theorem exists_twoHandle_alignment {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsEmbedding f) (hrange : range ψ = f '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (Ext : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) →
        EuclideanSpace ℝ (Fin 2) × ℝ)
      (g : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ),
      IsClosedEmbedding Ext ∧ range Ext = closedBall 0 1 ∧
      (∀ b, ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2) ∧
      (∀ b, |(Ext b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1) ∧
      (∀ z, f (g z) = ψ z) ∧
      ∀ z, Ext z.val = (((g z).1 : EuclideanSpace ℝ (Fin 2)), 2 * (g z).2 - 1) := by
  classical
  have hAc : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := hψ.compactSpace
  have hPc : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hmem : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}, prismCylinderMap z.val ∈ cylinderSide := by
    intro z
    refine ⟨(norm_prismCylinderMap_fst_eq_one_iff _).mpr z.2.1, ?_⟩
    rw [prismCylinderMap_snd]
    obtain ⟨h0, h1⟩ := z.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let mAf : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → cylinderSide := fun z => ⟨_, hmem z⟩
  have hmAc : Continuous mAf :=
    (continuous_prismCylinderMap.comp continuous_subtype_val).subtype_mk _
  have hmAinj : Function.Injective mAf := fun z z' h =>
    Subtype.ext (prismCylinderMap_injective (congrArg Subtype.val h))
  have hmAsurj : Function.Surjective mAf := by
    intro q
    have hq : q.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
      mem_closedBall_zero_iff.mpr (norm_eq_one_of_mem_cylinderSide q.2).le
    rw [← range_prismCylinderMap] at hq
    obtain ⟨p, hp⟩ := hq
    have hp1 : p.val.1 ∈ stdSimplexBoundary 2 :=
      (norm_prismCylinderMap_fst_eq_one_iff p).mp (by rw [hp]; exact q.2.1)
    exact ⟨⟨p, hp1, p.2.2⟩, Subtype.ext hp⟩
  let mA := hmAc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mAf ⟨hmAinj, hmAsurj⟩)
  let T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  let fT : T ≃ₜ f '' T := hf.homeomorphImage T
  let gH := hψ.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans fT.symm)
  have hgH : ∀ z, f (gH z).val = ψ z := by
    intro z
    have h := congrArg Subtype.val
      (fT.apply_symm_apply ((Homeomorph.setCongr hrange) (hψ.isEmbedding.toHomeomorph z)))
    exact h
  have hnT : ∀ x : T, (((x.val.1 : EuclideanSpace ℝ (Fin 2)), 2 * x.val.2 - 1) :
      EuclideanSpace ℝ (Fin 2) × ℝ) ∈ cylinderSide := by
    intro x
    obtain ⟨-, h0, h1⟩ := x.2
    exact ⟨norm_eq_of_mem_sphere x.val.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hnTinv : ∀ q : cylinderSide,
      ((⟨q.val.1, mem_sphere_zero_iff_norm.mpr q.2.1⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), (q.val.2 + 1) / 2) ∈ T := by
    intro q
    obtain ⟨h0, h1⟩ := abs_le.mp q.2.2
    exact ⟨mem_univ _, by linarith, by linarith⟩
  let nT : T ≃ₜ cylinderSide :=
    { toFun := fun x => ⟨_, hnT x⟩
      invFun := fun q => ⟨_, hnTinv q⟩
      left_inv := fun x => by
        apply Subtype.ext
        refine Prod.ext (Subtype.ext rfl) ?_
        change (2 * x.val.2 - 1 + 1) / 2 = x.val.2
        ring
      right_inv := fun q => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change 2 * ((q.val.2 + 1) / 2) - 1 = q.val.2
        ring
      continuous_toFun :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub
            continuous_const)).subtype_mk _
      continuous_invFun :=
        ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const
            2)).subtype_mk _) }
  let σ : cylinderSide ≃ₜ cylinderSide := mA.symm.trans (gH.trans nT)
  obtain ⟨Φ, hΦn, hΦσ⟩ := exists_homeomorph_extension_of_cylinderSide σ
  refine ⟨fun p => Φ (prismCylinderMap p), fun z => (gH z).val, ?_, ?_, ?_, ?_, hgH, ?_⟩
  · exact (Φ.continuous.comp continuous_prismCylinderMap).isClosedEmbedding
      (Φ.injective.comp prismCylinderMap_injective)
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨p, rfl⟩
    · intro hy
      have hy' : Φ.symm y ∈ range prismCylinderMap := by
        rw [range_prismCylinderMap, mem_closedBall_zero_iff, ← hΦn, Φ.apply_symm_apply]
        exact mem_closedBall_zero_iff.mp hy
      obtain ⟨p, hp⟩ := hy'
      refine ⟨p, ?_⟩
      change Φ (prismCylinderMap p) = y
      rw [hp, Φ.apply_symm_apply]
  · have hball : ∀ b, Φ (prismCylinderMap b) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
      intro b
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨b, rfl⟩
    intro b
    constructor
    · intro h
      have hside : Φ (prismCylinderMap b) ∈ cylinderSide :=
        ⟨h, (mem_closedBall_zero_prod_iff.mp (hball b)).2⟩
      obtain ⟨q, hq⟩ := σ.surjective ⟨_, hside⟩
      have h1 : Φ q.val = Φ (prismCylinderMap b) := by rw [hΦσ, hq]
      rw [← norm_prismCylinderMap_fst_eq_one_iff, ← Φ.injective h1]
      exact q.2.1
    · intro h
      have hs : prismCylinderMap b ∈ cylinderSide := by
        refine ⟨(norm_prismCylinderMap_fst_eq_one_iff b).mpr h, ?_⟩
        rw [prismCylinderMap_snd]
        obtain ⟨h0, h1⟩ := b.2.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have he : Φ (prismCylinderMap b) = (σ ⟨_, hs⟩).val := hΦσ ⟨_, hs⟩
      change ‖(Φ (prismCylinderMap b)).1‖ = 1
      rw [he]
      exact (σ _).2.1
  · have hball : ∀ b, Φ (prismCylinderMap b) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
      intro b
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨b, rfl⟩
    intro b
    have hmb : |(prismCylinderMap b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1 := by
      rw [prismCylinderMap_snd]
      obtain ⟨h0, h1⟩ := b.2.2
      constructor
      · intro h
        rcases (abs_eq zero_le_one).mp h with h | h
        · right
          linarith
        · left
          linarith
      · rintro (h | h) <;> rw [h] <;> norm_num
    change |(Φ (prismCylinderMap b)).2| = 1 ↔ _
    rw [← hmb]
    by_cases hs : prismCylinderMap b ∈ cylinderSide
    · have he : Φ (prismCylinderMap b) = (σ ⟨_, hs⟩).val := hΦσ ⟨_, hs⟩
      rw [he]
      exact abs_snd_eq_one_iff_of_cylinderSide σ ⟨_, hs⟩
    · have hs' : Φ (prismCylinderMap b) ∉ cylinderSide := by
        intro h
        obtain ⟨q, hq⟩ := σ.surjective ⟨_, h⟩
        have h1 : Φ q.val = Φ (prismCylinderMap b) := by rw [hΦσ, hq]
        rw [← Φ.injective h1] at hs
        exact hs q.2
      have hmball : prismCylinderMap b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
        rw [← range_prismCylinderMap]
        exact ⟨b, rfl⟩
      rw [abs_snd_eq_one_iff_norm_eq_one hs' (hball b),
        abs_snd_eq_one_iff_norm_eq_one hs hmball, hΦn]
  · intro z
    change Φ (mA z).val = _
    rw [hΦσ]
    change (nT (gH (mA.symm (mA z)))).val = _
    rw [mA.symm_apply_apply]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isSmoothHandleStage_adjunction_two
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hfbd : range f ⊆ (𝓡∂ 3).boundary M)
    (hrange : range ψ = f '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \
          ψ '' {z | z.val.val ∈ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1}) ∪
        adjunctionCell Subtype.val ψ ''
          {z | z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}) := by
  obtain ⟨a, V, θ, Θ, ha, ha2, hV, hθV, hΘO, hΘθ, hθΘ, hΘf, hθs, hΘs⟩ :=
    exists_twoHandleCollar_of_isSmoothEmbedding f hf hfbd
  obtain ⟨Ext, g, hExt, hExtr, hExt1, hExt2, hg, hExtg⟩ :=
    exists_twoHandle_alignment ψ hψ f hf.isEmbedding hrange
  have hA : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := hψ.compactSpace
  have hP : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hi : IsClosedEmbedding (Subtype.val : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  have hExti : ∀ b, ‖(Ext b).1‖ = 1 ↔ b ∈ range (Subtype.val :
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} →
          Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) := by
    intro b
    rw [hExt1, Subtype.range_coe]
    exact ⟨fun h => ⟨h, b.2.2⟩, fun h => h.1⟩
  have hΘi : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}, Θ (Ext z.val) = ψ z := by
    intro z
    rw [hExtg z, hΘf, ← hg z]
    congr 1
    exact Prod.ext rfl (by ring)
  have hstage := isSmoothHandleStage_adjunction_of_twoHandleCollar hi hψ hExt hExtr hExti ha
    ha2 hV hθV hΘO hΘθ hθΘ hΘi hθs hΘs
  have hFr : {b : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
      |(Ext b).2| = 1} = {z | z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := by
    ext b
    change |(Ext b).2| = 1 ↔ b.val.1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∧ b.val.2 ∈ ({0, 1} : Set ℝ)
    rw [hExt2]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨b.2.1, h⟩, fun h => h.2⟩
  have hRFr : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1},
      z ∉ {z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} |
          z.val.val ∈ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1} →
      z.val ∈ {z : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := z.2
    refine ⟨z.val.2.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra hne
    push Not at hne
    exact hz ⟨h1, lt_of_le_of_ne h2 (Ne.symm hne.1), lt_of_le_of_ne h3 hne.2⟩
  rw [DifferentialGeometry.Topology.Handle.adjunctionLower_boundary_sdiff_union_eq hRFr, ← hFr]
  exact hstage

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_oneHandle_end_assignment {M : Type} [TopologicalSpace M] [T2Space M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : Continuous ψ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → M) (hf : ∀ j, Continuous (f j))
    (hdisj : Disjoint (range (f 0)) (range (f 1)))
    (hrange : range ψ = ⋃ j, f j '' closedBall 0 1) :
    ∃ Fb Ft : EuclideanSpace ℝ (Fin 2) → M, ((Fb = f 0 ∧ Ft = f 1) ∨ (Fb = f 1 ∧ Ft = f 0)) ∧
      ψ '' {z | z.val.val.2 = 0} = Fb '' closedBall 0 1 ∧
      ψ '' {z | z.val.val.2 = 1} = Ft '' closedBall 0 1 := by
  classical
  let C : Fin 2 → Set M := fun j => f j '' closedBall 0 1
  have hCc : ∀ j, IsClosed (C j) := fun j => ((isCompact_closedBall _ _).image (hf j)).isClosed
  have hCne : ∀ j, (C j).Nonempty := fun j => ⟨f j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  have hCdisj : C 0 ∩ C 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨⟨u, -, hu⟩, ⟨v, -, hv⟩⟩ := hx
    exact hdisj.ne_of_mem ⟨u, rfl⟩ ⟨v, rfl⟩ (hu.trans hv.symm)
  have hrange' : range ψ = C 0 ∪ C 1 := by
    rw [hrange]
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
    rfl
  have hend : ∀ e : ℝ, (e = 0 ∨ e = 1) → IsPreconnected (ψ '' {z | z.val.val.2 = e}) := by
    intro e he
    have heI : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have he2 : e ∈ ({0, 1} : Set ℝ) := by
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    let ι : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) → {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := fun x =>
      ⟨⟨(x.val, e), x.2, heI⟩, x.2, he2⟩
    have hι : Continuous ι :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
    have himg : ψ '' {z | z.val.val.2 = e} = range (ψ ∘ ι) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z.val.val.1, z.2.1⟩, ?_⟩
        have hz' : ι ⟨z.val.val.1, z.2.1⟩ = z := by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext rfl hz.symm
        change ψ (ι _) = ψ z
        rw [hz']
      · rintro ⟨x, rfl⟩
        exact ⟨ι x, rfl, rfl⟩
    rw [himg]
    let : PreconnectedSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
      Subtype.preconnectedSpace (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3)).isPreconnected
    exact isPreconnected_range (hψ.comp hι)
  have hsplit : ∀ e : ℝ, (e = 0 ∨ e = 1) →
      ψ '' {z | z.val.val.2 = e} ⊆ C 0 ∨ ψ '' {z | z.val.val.2 = e} ⊆ C 1 := by
    intro e he
    refine isPreconnected_iff_subset_of_disjoint_closed.mp (hend e he) (C 0) (C 1) (hCc 0)
      (hCc 1) ?_ ?_
    · rw [← hrange']
      exact image_subset_range _ _
    · rw [hCdisj, inter_empty]
  have hcover : range ψ = ψ '' {z | z.val.val.2 = 0} ∪ ψ '' {z | z.val.val.2 = 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rcases z.2.2 with h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr ⟨z, h, rfl⟩
    · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact ⟨z, rfl⟩
  have hkey : ∀ j k : Fin 2, C j ∩ C k = ∅ →
      ψ '' {z | z.val.val.2 = 0} ⊆ C j → ψ '' {z | z.val.val.2 = 1} ⊆ C k →
      ψ '' {z | z.val.val.2 = 0} = C j ∧ ψ '' {z | z.val.val.2 = 1} = C k := by
    intro j k hjk h0 h1
    have hC : C j ∪ C k = range ψ := by
      rw [hrange']
      fin_cases j <;> fin_cases k
      · simp only [inter_self] at hjk
        exact absurd hjk (hCne 0).ne_empty
      · rfl
      · exact union_comm _ _
      · simp only [inter_self] at hjk
        exact absurd hjk (hCne 1).ne_empty
    constructor
    · refine subset_antisymm h0 fun x hx => ?_
      have hx' : x ∈ range ψ := by rw [← hC]; exact Or.inl hx
      rw [hcover] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · have : x ∈ C j ∩ C k := ⟨hx, h1 hx'⟩
        rw [hjk] at this
        exact absurd this (notMem_empty x)
    · refine subset_antisymm h1 fun x hx => ?_
      have hx' : x ∈ range ψ := by rw [← hC]; exact Or.inr hx
      rw [hcover] at hx'
      rcases hx' with hx' | hx'
      · have : x ∈ C j ∩ C k := ⟨h0 hx', hx⟩
        rw [hjk] at this
        exact absurd this (notMem_empty x)
      · exact hx'
  have hsame : ∀ j : Fin 2, ψ '' {z | z.val.val.2 = 0} ⊆ C j →
      ψ '' {z | z.val.val.2 = 1} ⊆ C j → False := by
    intro j h0 h1
    have hall : range ψ ⊆ C j := by
      rw [hcover]
      exact union_subset h0 h1
    rw [hrange'] at hall
    have h01 : C 0 ⊆ C j := subset_union_left.trans hall
    have h11 : C 1 ⊆ C j := subset_union_right.trans hall
    obtain ⟨x0, hx0⟩ := hCne 0
    obtain ⟨x1, hx1⟩ := hCne 1
    fin_cases j
    · have : x1 ∈ C 0 ∩ C 1 := ⟨h11 hx1, hx1⟩
      rw [hCdisj] at this
      exact notMem_empty _ this
    · have : x0 ∈ C 0 ∩ C 1 := ⟨hx0, h01 hx0⟩
      rw [hCdisj] at this
      exact notMem_empty _ this
  rcases hsplit 0 (Or.inl rfl) with h0 | h0 <;> rcases hsplit 1 (Or.inr rfl) with h1 | h1
  · exact (hsame 0 h0 h1).elim
  · obtain ⟨e0, e1⟩ := hkey 0 1 hCdisj h0 h1
    exact ⟨f 0, f 1, Or.inl ⟨rfl, rfl⟩, e0, e1⟩
  · obtain ⟨e0, e1⟩ := hkey 1 0 (by rw [inter_comm]; exact hCdisj) h0 h1
    exact ⟨f 1, f 0, Or.inr ⟨rfl, rfl⟩, e0, e1⟩
  · exact (hsame 1 h0 h1).elim

theorem exists_endDisk_homeomorph {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (F : EuclideanSpace ℝ (Fin 2) → M) (hF : IsEmbedding F)
    {e : ℝ} (he : e = 0 ∨ e = 1) (himg : ψ '' {z | z.val.val.2 = e} = F '' closedBall 0 1) :
    ∃ γ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = e →
        ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          w.val = (prismCylinderMap z.val).1 → F (γ w).val = ψ z := by
  classical
  have hAc : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := hψ.compactSpace
  let Ae : Set {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := {z | z.val.val.2 = e}
  have hAec : CompactSpace Ae := isCompact_iff_compactSpace.mp
    ((isClosed_eq ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)
      continuous_const).isCompact)
  have heI : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have he2 : e ∈ ({0, 1} : Set ℝ) := by
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let mEf : Ae → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => (prismBallHomeomorph z.val.val).1
  have hmEc : Continuous mEf :=
    continuous_fst.comp (prismBallHomeomorph.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hmEinj : Function.Injective mEf := by
    intro z z' h
    apply Subtype.ext
    apply Subtype.ext
    apply prismBallHomeomorph.injective
    refine Prod.ext h (Subtype.ext ?_)
    change z.val.val.val.2 = z'.val.val.val.2
    rw [z.2, z'.2]
  have hmEsurj : Function.Surjective mEf := by
    intro w
    let p := prismBallHomeomorph.symm (w, ⟨e, heI⟩)
    have hp : prismBallHomeomorph p = (w, ⟨e, heI⟩) := prismBallHomeomorph.apply_symm_apply _
    have hp2 : p.val.2 = e := congrArg (fun x => (x.2 : ℝ)) hp
    refine ⟨⟨⟨p, p.2.1, by rw [hp2]; exact he2⟩, hp2⟩, ?_⟩
    change (prismBallHomeomorph p).1 = w
    rw [hp]
  let mE : Ae ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hmEc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mEf ⟨hmEinj, hmEsurj⟩)
  have hψe : IsEmbedding (fun z : Ae => ψ z.val) := hψ.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range (fun z : Ae => ψ z.val) = F '' closedBall 0 1 := by
    rw [← himg]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let γ := mE.symm.trans (hψe.toHomeomorph.trans ((Homeomorph.setCongr hr).trans
    (hF.homeomorphImage (closedBall 0 1)).symm))
  have hγ : ∀ w, F (γ w).val = ψ (mE.symm w).val := by
    intro w
    have h := congrArg Subtype.val ((hF.homeomorphImage (closedBall 0 1)).apply_symm_apply
      ((Homeomorph.setCongr hr) (hψe.toHomeomorph (mE.symm w))))
    exact h
  refine ⟨γ, fun z hz w hw => ?_⟩
  rw [hγ]
  have hw' : w = mE ⟨z, hz⟩ := Subtype.ext hw
  rw [hw', mE.symm_apply_apply]

noncomputable def closedBallReflection :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  planarReflection.toHomeomorph.subtype fun x => by
    change x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ planarReflection x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, planarReflection.norm_map]

theorem closedBallReflection_apply (w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (closedBallReflection w : EuclideanSpace ℝ (Fin 2)) = planarReflection w := rfl

theorem exists_oneHandle_alignment {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (Fb Ft : EuclideanSpace ℝ (Fin 2) → M) (hFb : IsEmbedding Fb)
    (hFt : IsEmbedding Ft) (hb : ψ '' {z | z.val.val.2 = 0} = Fb '' closedBall 0 1)
    (ht : ψ '' {z | z.val.val.2 = 1} = Ft '' closedBall 0 1) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Ext : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) →
        EuclideanSpace ℝ (Fin 2) × ℝ),
      (L = id ∨ L = planarReflection) ∧ IsClosedEmbedding Ext ∧ range Ext = closedBall 0 1 ∧
      (∀ b, ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2) ∧
      (∀ b, |(Ext b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1) ∧
      (∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = 0 →
          (Ext z.val).2 = -1 ∧ Fb (Ext z.val).1 = ψ z) ∧
      ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = 1 →
          (Ext z.val).2 = 1 ∧ Ft (L (Ext z.val).1) = ψ z := by
  classical
  have hPc : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  obtain ⟨γb, hγb⟩ := exists_endDisk_homeomorph ψ hψ Fb hFb (Or.inl rfl) hb
  obtain ⟨γt, hγt⟩ := exists_endDisk_homeomorph ψ hψ Ft hFt (Or.inr rfl) ht
  have hchoice : ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (γt' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (L = id ∨ L = planarReflection) ∧ (∀ w, Ft (L (γt' w).val) = Ft (γt w).val) ∧
      (HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γb (planarCircleParam θ))) ↔
        HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γt' (planarCircleParam θ)))) := by
    by_cases hor : (HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γb (planarCircleParam θ))) ↔
        HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γt (planarCircleParam θ))))
    · exact ⟨id, γt, Or.inl rfl, fun w => rfl, hor⟩
    · refine ⟨planarReflection, γt.trans closedBallReflection, Or.inr rfl, fun w => ?_, ?_⟩
      · change Ft (planarReflection (planarReflection (γt w).val)) = Ft (γt w).val
        rw [planarReflection_planarReflection]
      · have hrim : (fun θ => planarCircleParam.symm
            (rimHomeomorph (γt.trans closedBallReflection) (planarCircleParam θ))) =
            fun θ => planarCircleParam.symm
              (sphereReflection (rimHomeomorph γt (planarCircleParam θ))) := by
          funext θ
          congr 1
        rw [hrim, hasIncreasingCircleLift_reflect_iff]
        constructor
        · intro hA hB
          exact hor ⟨fun _ => hB, fun _ => hA⟩
        · intro hnB
          by_contra hA
          exact hor ⟨fun h => absurd h hA, fun h => absurd h hnB⟩
  obtain ⟨L, γt', hL, hLγ, hor⟩ := hchoice
  obtain ⟨Φ, hΦn, hΦb, hΦt, hΦside⟩ := exists_homeomorph_extension_of_ends γb γt' hor
  have hball : ∀ b, prismCylinderMap b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
    intro b
    rw [← range_prismCylinderMap]
    exact ⟨b, rfl⟩
  have hΦball : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1,
      Φ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
    intro q hq
    rw [mem_closedBall_zero_iff, hΦn]
    exact mem_closedBall_zero_iff.mp hq
  have hcap : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1, q ∉ cylinderSide →
      ‖q‖ = 1 → ‖(Φ q).1‖ < 1 ∧ (Φ q).2 = q.2 := by
    intro q hq hs hn
    obtain ⟨hq1, hq2⟩ := norm_fst_lt_one_of_notMem_cylinderSide hn hs
    have hw : q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_closedBall_zero_iff.mpr hq1.le
    rcases (abs_eq zero_le_one).mp hq2 with h | h
    · have hqe : q = ((⟨q.1, hw⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).val, 1) :=
        Prod.ext rfl h
      rw [hqe, hΦt]
      exact ⟨norm_lt_one_of_closedBall_homeomorph γt' _ hq1, rfl⟩
    · have hqe : q = ((⟨q.1, hw⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).val, -1) :=
        Prod.ext rfl h
      rw [hqe, hΦb]
      exact ⟨norm_lt_one_of_closedBall_homeomorph γb _ hq1, rfl⟩
  refine ⟨L, fun p => Φ (prismCylinderMap p), hL, ?_, ?_, fun b => ?_, fun b => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact (Φ.continuous.comp continuous_prismCylinderMap).isClosedEmbedding
      (Φ.injective.comp prismCylinderMap_injective)
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact hΦball _ (hball p)
    · intro hy
      have hy' : Φ.symm y ∈ range prismCylinderMap := by
        rw [range_prismCylinderMap, mem_closedBall_zero_iff, ← hΦn, Φ.apply_symm_apply]
        exact mem_closedBall_zero_iff.mp hy
      obtain ⟨p, hp⟩ := hy'
      refine ⟨p, ?_⟩
      change Φ (prismCylinderMap p) = y
      rw [hp, Φ.apply_symm_apply]
  · change ‖(Φ (prismCylinderMap b)).1‖ = 1 ↔ _
    rw [← norm_prismCylinderMap_fst_eq_one_iff]
    have hq := hball b
    constructor
    · intro h
      by_contra hne
      have hs : prismCylinderMap b ∉ cylinderSide := fun hs => hne hs.1
      have hn : ‖prismCylinderMap b‖ = 1 := by
        rw [← hΦn]
        refine le_antisymm (mem_closedBall_zero_iff.mp (hΦball _ hq)) ?_
        rw [← h]
        exact norm_fst_le _
      have := (hcap _ hq hs hn).1
      rw [h] at this
      exact lt_irrefl _ this
    · intro h
      have hs : prismCylinderMap b ∈ cylinderSide :=
        ⟨h, (mem_closedBall_zero_prod_iff.mp hq).2⟩
      exact (hΦside _ hs).1.1
  · change |(Φ (prismCylinderMap b)).2| = 1 ↔ _
    have hmb : |(prismCylinderMap b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1 := by
      rw [prismCylinderMap_snd]
      obtain ⟨h0, h1⟩ := b.2.2
      constructor
      · intro h
        rcases (abs_eq zero_le_one).mp h with h | h
        · right
          linarith
        · left
          linarith
      · rintro (h | h) <;> rw [h] <;> norm_num
    rw [← hmb]
    have hq := hball b
    by_cases hn : ‖prismCylinderMap b‖ = 1
    · by_cases hs : prismCylinderMap b ∈ cylinderSide
      · rw [(hΦside _ hs).2]
      · rw [(hcap _ hq hs hn).2]
    · have hlt : ‖prismCylinderMap b‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp hq) hn
      have h1 : |(prismCylinderMap b).2| < 1 := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_snd_le _) hlt
      have h2 : |(Φ (prismCylinderMap b)).2| < 1 := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_snd_le _) (by rw [hΦn]; exact hlt)
      exact ⟨fun h => absurd h h2.ne, fun h => absurd h h1.ne⟩
  · let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (prismBallHomeomorph z.val).1
    have hm : prismCylinderMap z.val = (w.val, -1) := by
      refine Prod.ext rfl ?_
      rw [prismCylinderMap_snd, hz]
      norm_num
    change (Φ (prismCylinderMap z.val)).2 = -1 ∧ Fb (Φ (prismCylinderMap z.val)).1 = ψ z
    rw [hm, hΦb]
    exact ⟨rfl, hγb z hz w rfl⟩
  · let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (prismBallHomeomorph z.val).1
    have hm : prismCylinderMap z.val = (w.val, 1) := by
      refine Prod.ext rfl ?_
      rw [prismCylinderMap_snd, hz]
      norm_num
    change (Φ (prismCylinderMap z.val)).2 = 1 ∧ Ft (L (Φ (prismCylinderMap z.val)).1) = ψ z
    rw [hm, hΦt]
    exact ⟨rfl, (hLγ w).trans (hγt z hz w rfl)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Complex Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

def oneHandleCollar (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 2 ∧ ((-1 - a < p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 < 1 + a))}

def oneHandleInterior (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (‖p.1‖ < 1 ∧ |p.2| < 1 + a) ∨ (‖p.1‖ < 3 / 2 ∧ 1 < |p.2| ∧ |p.2| < 1 + a)}

noncomputable def oneHandleCornerDomain (a : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(3 / 4)) (a / 2) ×ˢ Ioo (-(1 / 4)) (1 / 4)

noncomputable def oneHandleBottomL (q : ℝ × ℝ) : ℝ × ℝ := ((-1 - q.2) / 2, (1 - q.1) / 2)

def oneHandleBottomLinv (q : ℝ × ℝ) : ℝ × ℝ := (1 - 2 * q.2, -1 - 2 * q.1)

noncomputable def oneHandleTopL (q : ℝ × ℝ) : ℝ × ℝ := ((q.2 - 1) / 2, (1 - q.1) / 2)

def oneHandleTopLinv (q : ℝ × ℝ) : ℝ × ℝ := (1 - 2 * q.2, 1 + 2 * q.1)

noncomputable def oneHandleRimIndex (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 3 :=
  if p.2 < 0 then 1 else 2

noncomputable def oneHandleChartSource (a : ℝ) : Fin 3 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ![oneHandleInterior a, cornerModelSource oneHandleBottomL (oneHandleCornerDomain a),
    cornerModelSource oneHandleTopL (oneHandleCornerDomain a)]

noncomputable def oneHandleChartTarget (a : ℝ) : Fin 3 → Set (EuclideanHalfSpace 3) :=
  ![slabChartTarget 1 2 (oneHandleInterior a), cornerModelTarget (oneHandleCornerDomain a),
    cornerModelTarget (oneHandleCornerDomain a)]

noncomputable def oneHandleChartVec :
    Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![slabChartVec 1 2, cornerModelVec oneHandleBottomL, cornerModelVec oneHandleTopL]

noncomputable def oneHandleChartInv :
    Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![slabChartInv 1 2, cornerModelInv oneHandleBottomLinv, cornerModelInv oneHandleTopLinv]

theorem contDiff_oneHandleBottomL : ContDiff ℝ ∞ oneHandleBottomL :=
  ((contDiff_const.sub contDiff_snd).div_const 2).prodMk
    ((contDiff_const.sub contDiff_fst).div_const 2)

theorem contDiff_oneHandleBottomLinv : ContDiff ℝ ∞ oneHandleBottomLinv :=
  (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_const.sub (contDiff_const.mul contDiff_fst))

theorem contDiff_oneHandleTopL : ContDiff ℝ ∞ oneHandleTopL :=
  ((contDiff_snd.sub contDiff_const).div_const 2).prodMk
    ((contDiff_const.sub contDiff_fst).div_const 2)

theorem contDiff_oneHandleTopLinv : ContDiff ℝ ∞ oneHandleTopLinv :=
  (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_fst))

theorem oneHandleBottomL_Linv (q : ℝ × ℝ) : oneHandleBottomL (oneHandleBottomLinv q) = q := by
  simp only [oneHandleBottomL, oneHandleBottomLinv]
  ext <;> ring

theorem oneHandleBottomLinv_L (q : ℝ × ℝ) : oneHandleBottomLinv (oneHandleBottomL q) = q := by
  simp only [oneHandleBottomL, oneHandleBottomLinv]
  ext <;> ring

theorem oneHandleTopL_Linv (q : ℝ × ℝ) : oneHandleTopL (oneHandleTopLinv q) = q := by
  simp only [oneHandleTopL, oneHandleTopLinv]
  ext <;> ring

theorem oneHandleTopLinv_L (q : ℝ × ℝ) : oneHandleTopLinv (oneHandleTopL q) = q := by
  simp only [oneHandleTopL, oneHandleTopLinv]
  ext <;> ring

theorem oneHandleCornerDomain_norm_lt {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ q ∈ oneHandleCornerDomain a, ‖((q.1 : ℂ) + q.2 * I)‖ < 1 := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  apply norm_ofReal_add_mul_I_lt_one
  have e1 : |q.1| < 3 / 4 := abs_lt.mpr ⟨h1, by linarith⟩
  have e2 : |q.2| < 1 / 4 := abs_lt.mpr ⟨h3, h4⟩
  linarith

theorem oneHandleCornerDomain_bottom_pos (a : ℝ) :
    ∀ q ∈ oneHandleCornerDomain a, 0 < (oneHandleBottomLinv q).1 := by
  rintro q ⟨-, -, h4⟩
  change 0 < 1 - 2 * q.2
  linarith

theorem oneHandleCornerDomain_top_pos (a : ℝ) :
    ∀ q ∈ oneHandleCornerDomain a, 0 < (oneHandleTopLinv q).1 := by
  rintro q ⟨-, -, h4⟩
  change 0 < 1 - 2 * q.2
  linarith

theorem isOpen_oneHandleCornerDomain (a : ℝ) : IsOpen (oneHandleCornerDomain a) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem oneHandleInterior_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ oneHandleInterior a, (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
      0 ≤ 1 * p.2 + 2) := by
  intro p hp
  constructor
  · intro _
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3⟩
    · linarith [(abs_lt.mp h2).1]
    · linarith [(abs_lt.mp h3).1]
  · intro _
    rw [mem_union, mem_closedBall_zero_prod_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
      by_cases hs : |p.2| ≤ 1
      · exact Or.inl ⟨h1.le, hs⟩
      · right
        refine ⟨by linarith, ?_⟩
        rcases lt_abs.mp (not_le.mp hs) with h | h
        · exact Or.inr ⟨h.le, h2b⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
      right
      refine ⟨h1, ?_⟩
      rcases lt_abs.mp h2 with h | h
      · exact Or.inr ⟨h.le, h3b⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

theorem oneHandleBottom_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource oneHandleBottomL (oneHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
        ((oneHandleBottomL (‖p.1‖, p.2)).1 : ℂ) + (oneHandleBottomL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [oneHandleBottomL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [oneHandleBottomL]
  constructor
  · rintro (⟨h5, -⟩ | ⟨-, ⟨-, h5⟩ | ⟨h5, -⟩⟩)
    · right
      linarith
    · left
      linarith
    · exfalso
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
    · by_cases hs : -1 ≤ p.2
      · exact Or.inl ⟨by linarith, abs_le.mpr ⟨hs, by linarith⟩⟩
      · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩

theorem oneHandleTop_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource oneHandleTopL (oneHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
        ((oneHandleTopL (‖p.1‖, p.2)).1 : ℂ) + (oneHandleTopL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [oneHandleTopL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [oneHandleTopL]
  constructor
  · rintro (⟨h5, -⟩ | ⟨-, ⟨-, h5⟩ | ⟨h5, -⟩⟩)
    · right
      linarith
    · exfalso
      linarith
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · by_cases hs : p.2 ≤ 1
      · exact Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, hs⟩⟩
      · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem isOpen_oneHandleChartSource (a : ℝ) (j : Fin 3) : IsOpen (oneHandleChartSource a j) := by
  have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
    continuous_norm.comp continuous_fst
  have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
    continuous_abs.comp continuous_snd
  fin_cases j
  · exact ((isOpen_lt hn continuous_const).inter (isOpen_lt hs continuous_const)).union
      ((isOpen_lt hn continuous_const).inter
        ((isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const)))
  · exact isOpen_cornerModelSource contDiff_oneHandleBottomL.continuous
      (isOpen_oneHandleCornerDomain a)
  · exact isOpen_cornerModelSource contDiff_oneHandleTopL.continuous
      (isOpen_oneHandleCornerDomain a)

theorem isOpen_oneHandleChartTarget (a : ℝ) (j : Fin 3) : IsOpen (oneHandleChartTarget a j) := by
  fin_cases j
  · exact isOpen_slabChartTarget 1 2 (isOpen_oneHandleChartSource a 0)
  · exact isOpen_cornerModelTarget (isOpen_oneHandleCornerDomain a)
  · exact isOpen_cornerModelTarget (isOpen_oneHandleCornerDomain a)

theorem oneHandleChart_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      0 ≤ oneHandleChartVec j p 0 ∧
        toHalfSpace (oneHandleChartVec j p) ∈ oneHandleChartTarget a j := by
  fin_cases j
  · exact slabChart_mem (by norm_num) (oneHandleInterior_mem_iff ha2)
  · exact cornerModel_mem (oneHandleCornerDomain_norm_lt ha2) (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_mem (oneHandleCornerDomain_norm_lt ha2) (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_inv_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartInv j y.val ∈ oneHandleChartSource a j ∧
      oneHandleChartInv j y.val ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a := by
  fin_cases j
  · exact slabChart_inv_mem (by norm_num) (oneHandleInterior_mem_iff ha2)
  · exact cornerModel_inv_mem oneHandleBottomL_Linv (oneHandleCornerDomain_bottom_pos a)
      (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_inv_mem oneHandleTopL_Linv (oneHandleCornerDomain_top_pos a)
      (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_left {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      oneHandleChartInv j (oneHandleChartVec j p) = p := by
  fin_cases j
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 2 p
  · exact cornerModel_left oneHandleBottomLinv_L (oneHandleCornerDomain_norm_lt ha2)
      (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_left oneHandleTopLinv_L (oneHandleCornerDomain_norm_lt ha2)
      (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_right (a : ℝ) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartVec j (oneHandleChartInv j y.val) = y.val := by
  fin_cases j
  · exact fun y _ => slabChartVec_inv (by norm_num) 2 y.val
  · exact cornerModel_right oneHandleBottomL_Linv (oneHandleCornerDomain_bottom_pos a)
  · exact cornerModel_right oneHandleTopL_Linv (oneHandleCornerDomain_top_pos a)

theorem continuousOn_oneHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ContinuousOn (oneHandleChartVec j)
      (oneHandleChartSource a j ∩ (Metric.closedBall 0 1 ∪ oneHandleCollar a)) := by
  fin_cases j
  · exact (contDiff_slabChartVec 1 2).continuous.continuousOn
  · exact continuousOn_cornerModelVec contDiff_oneHandleBottomL.continuous
      (oneHandleBottom_mem_iff ha2)
  · exact continuousOn_cornerModelVec contDiff_oneHandleTopL.continuous
      (oneHandleTop_mem_iff ha2)

theorem continuousOn_oneHandleChartInv (a : ℝ) (j : Fin 3) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => oneHandleChartInv j y.val)
      (oneHandleChartTarget a j) := by
  fin_cases j
  · exact ((contDiff_slabChartInv 1 2).continuous.comp continuous_subtype_val).continuousOn
  · exact continuousOn_cornerModelInv contDiff_oneHandleBottomLinv.continuous _
  · exact continuousOn_cornerModelInv contDiff_oneHandleTopLinv.continuous _

theorem mem_twoHandleRim_of_eq_oneHandleBottomLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = oneHandleBottomLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [oneHandleBottomLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem mem_twoHandleRim_of_eq_oneHandleTopLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = oneHandleTopLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [oneHandleTopLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem contMDiffAt_oneHandleChartInv (a : ℝ) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartInv j y.val ∉ twoHandleRim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => oneHandleChartInv j y.val) y := by
  fin_cases j
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 2 y
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_oneHandleBottomLinv
      (oneHandleCornerDomain_bottom_pos a) y hy
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleBottomLinv h)
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_oneHandleTopLinv
      (oneHandleCornerDomain_top_pos a) y hy
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleTopLinv h)

theorem contDiffAt_oneHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      p ∉ twoHandleRim → ContDiffAt ℝ ∞ (oneHandleChartVec j) p := by
  fin_cases j
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 2).contDiffAt
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_oneHandleBottomL oneHandleBottomLinv_L
      (oneHandleBottom_mem_iff ha2) p hp hW
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleBottomLinv h)
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_oneHandleTopL oneHandleTopLinv_L
      (oneHandleTop_mem_iff ha2) p hp hW
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleTopLinv h)

theorem oneHandleChart_rim (a : ℝ) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ twoHandleRim → j = oneHandleRimIndex p := by
  fin_cases j
  · rintro p (⟨h1, -⟩ | ⟨-, h2, -⟩) ⟨h3, h4⟩
    · rw [h3] at h1
      norm_num at h1
    · rw [h4] at h2
      norm_num at h2
  · rintro p ⟨-, ⟨h1, -⟩, -⟩ ⟨-, h4⟩
    simp only [oneHandleBottomL] at h1
    have hs : p.2 < 0 := by
      rcases (abs_eq zero_le_one).mp h4 with h | h <;> linarith
    exact (ite_eq_left hs).symm
  · rintro p ⟨-, ⟨h1, -⟩, -⟩ ⟨-, h4⟩
    simp only [oneHandleTopL] at h1
    have hs : ¬ p.2 < 0 := by
      rcases (abs_eq zero_le_one).mp h4 with h | h <;> intro hlt <;> linarith
    exact (ite_eq_right hs).symm

theorem oneHandleChart_cover {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ Metric.closedBall 0 1) : ∃ j, p ∈ oneHandleChartSource a j := by
  obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hp
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  by_cases hw1 : ‖p.1‖ < 1
  · exact ⟨0, Or.inl ⟨hw1, by linarith⟩⟩
  have hw2 : ‖p.1‖ = 1 := le_antisymm hw (not_lt.mp hw1)
  have hne : p.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw2
    norm_num at hw2
  by_cases hs3 : p.2 < 1 / 2
  · refine ⟨1, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [oneHandleBottomL, hw2] <;> linarith
  · refine ⟨2, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [oneHandleTopL, hw2] <;> linarith

theorem oneHandleChart_zero_coord_eq_zero_iff {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 →
      (oneHandleChartVec j p 0 = 0 ↔ ‖p.1‖ = 1) := by
  fin_cases j
  · rintro p (⟨h1, h2⟩ | ⟨-, h2, -⟩) hp
    · change 1 * p.2 + 2 = 0 ↔ _
      constructor
      · intro h
        exfalso
        have := (abs_le.mp (mem_closedBall_zero_prod_iff.mp hp).2).1
        linarith
      · intro h
        rw [h] at h1
        norm_num at h1
    · have := (mem_closedBall_zero_prod_iff.mp hp).2
      exfalso
      linarith
  · intro p hp hpb
    have hQ := (oneHandleBottom_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨hs1, -⟩ := abs_le.mp hs
    change cornerChartVec (oneHandleBottomL (‖p.1‖, p.2)).1 (oneHandleBottomL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [oneHandleBottomL]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩
  · intro p hp hpb
    have hQ := (oneHandleTop_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, hs2⟩ := abs_le.mp hs
    change cornerChartVec (oneHandleTopL (‖p.1‖, p.2)).1 (oneHandleTopL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [oneHandleTopL]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩

theorem isSmoothHandleStage_adjunction_of_oneHandleCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Ext : P → EuclideanSpace ℝ (Fin 2) × ℝ} (hExt : IsClosedEmbedding Ext)
    (hExtr : range Ext = Metric.closedBall 0 1) (hExti : ∀ b, |(Ext b).2| = 1 ↔ b ∈ range i)
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {V : Set M} (hV : IsOpen V)
    {θ : M → EuclideanSpace ℝ (Fin 2) × ℝ} {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    (hθV : MapsTo θ V (oneHandleCollar a)) (hΘO : MapsTo Θ (oneHandleCollar a) V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ p ∈ oneHandleCollar a, θ (Θ p) = p)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (oneHandleCollar a)) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪
        adjunctionCell i ψ '' {b | ‖(Ext b).1‖ = 1}) := by
  have hExtball : ∀ b, Ext b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
    fun b => hExtr ▸ mem_range_self b
  have hWeq : range Ext ∪ oneHandleCollar a = Metric.closedBall 0 1 ∪ oneHandleCollar a := by
    rw [hExtr]
  refine DifferentialGeometry.Topology.Handle.isSmoothHandleStage_adjunction_of_collared_boundaryEmbedding hi hψ hExt ?_ ?_ ?_ hV hθV hΘO hΘθ hθΘ
    hΘi hθs hΘs (oneHandleChartSource a) (isOpen_oneHandleChartSource a)
    (oneHandleChartTarget a) (isOpen_oneHandleChartTarget a) oneHandleChartVec oneHandleChartInv
    ?_ ?_ ?_ (oneHandleChart_right a) ?_ (continuousOn_oneHandleChartInv a) (Rim := twoHandleRim)
    ?_ (contMDiffAt_oneHandleChartInv a) ?_ oneHandleRimIndex (oneHandleChart_rim a) ?_ ?_
  · rintro p ⟨-, hp⟩ ⟨b, rfl⟩
    have h1 := (abs_le.mp (mem_closedBall_zero_prod_iff.mp (hExtball b)).2)
    have h2 : |(Ext b).2| = 1 := by
      rcases hp with ⟨-, h⟩ | ⟨h, -⟩
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    obtain ⟨z, rfl⟩ := (hExti b).mp h2
    exact ⟨z, rfl⟩
  · intro z
    have h1 : |(Ext (i z)).2| = 1 := (hExti _).mpr ⟨z, rfl⟩
    have h2 := (mem_closedBall_zero_prod_iff.mp (hExtball (i z))).1
    refine ⟨by linarith, ?_⟩
    rcases (abs_eq zero_le_one).mp h1 with h | h
    · exact Or.inr ⟨h.ge, by linarith⟩
    · exact Or.inl ⟨by linarith, h.le⟩
  · rw [hExtr]
    rintro p ⟨hpc, hpb⟩
    have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
      continuous_norm.comp continuous_fst
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ≤ 3 / 2 ∧
        ((-1 - a ≤ p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 ≤ 1 + a))} :=
      (isClosed_le hn continuous_const).inter
        (((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)).union
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_const)))
    have hsub : closure (oneHandleCollar a) ⊆ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        ‖p.1‖ ≤ 3 / 2 ∧ ((-1 - a ≤ p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 ≤ 1 + a))} := by
      refine closure_minimal (fun q hq => ⟨hq.1.le, ?_⟩) hcl
      rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h1, h2.le⟩
    obtain ⟨-, h1⟩ := hsub hpc
    obtain ⟨h3, h4⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨h4a, h4b⟩ := abs_le.mp h4
    refine ⟨by linarith, ?_⟩
    rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rw [hWeq]
    exact oneHandleChart_mem ha2
  · rw [hWeq]
    exact oneHandleChart_inv_mem ha2
  · rw [hWeq]
    exact oneHandleChart_left ha2
  · rw [hWeq]
    exact continuousOn_oneHandleChartVec ha2
  · rw [hExtr]
    intro p hp
    exact mem_closedBall_zero_prod_iff.mpr ⟨hp.1.le, hp.2.le⟩
  · rw [hWeq]
    exact contDiffAt_oneHandleChartVec ha2
  · intro b
    exact oneHandleChart_cover ha (hExtball b)
  · intro j b hj
    exact oneHandleChart_zero_coord_eq_zero_iff ha2 j (Ext b) hj (hExtball b)

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Geometry.Boundary.Manifold

theorem exists_diffeomorph_boundary_of_isSmoothEmbedding_plane
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (f : EuclideanSpace ℝ (Fin 2) → M)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f) (hfbd : range f ⊆ (𝓡∂ 3).boundary M) :
    ∃ (fB : EuclideanSpace ℝ (Fin 2) → BoundaryManifold (𝓡∂ 3) M)
      (g : BoundaryManifold (𝓡∂ 3) M → EuclideanSpace ℝ (Fin 2))
      (Vb : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M)),
      (∀ w, (fB w : M) = f w) ∧ (Vb : Set (BoundaryManifold (𝓡∂ 3) M)) = range fB ∧
      (∀ w, g (fB w) = w) ∧
      ContMDiff (𝓡 2) (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ fB ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsOpen S → IsOpen (fB '' S)) ∧
      ∀ b ∈ Vb, ContMDiffAt (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞ g b := by
  classical
  let B := BoundaryManifold (𝓡∂ 3) M
  let fB : EuclideanSpace ℝ (Fin 2) → B := fun x => ⟨f x, hfbd ⟨x, rfl⟩⟩
  have hfBs : ContMDiff (𝓡 2) (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ fB :=
    (DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff le_rfl).mpr hf.contMDiff
  have hfBinj : Function.Injective fB := fun x y h =>
    hf.isEmbedding.injective (congrArg Subtype.val h)
  have hincl : ContMDiff (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3) ∞
      (boundaryInclusion (𝓡∂ 3) M) := DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff
  have hmf : ∀ x, Function.Injective (mfderiv (𝓡 2)
      (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) := by
    intro x v w hvw
    have h1 := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      (𝓡 2) (𝓡∂ 3) f x (hf.isImmersion.isImmersionAt x)
    have hcomp : mfderiv (𝓡 2) (𝓡∂ 3) (boundaryInclusion (𝓡∂ 3) M ∘ fB) x =
        (mfderiv (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3)
          (boundaryInclusion (𝓡∂ 3) M) (fB x)).comp
          (mfderiv (𝓡 2) (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) :=
      mfderiv_comp x ((hincl (fB x)).mdifferentiableAt (by simp))
        ((hfBs x).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (boundaryInclusion (𝓡∂ 3) M ∘ fB) x) at h1
    rw [hcomp, ContinuousLinearMap.coe_comp] at h1
    exact h1.of_comp hvw
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryE (I := 𝓡∂ 3)) := by
    have h := DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.finrank_boundaryE_succ (I := 𝓡∂ 3)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h ⊢
    omega
  obtain ⟨Vb, Φ, hVb, hΦ, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      fB hfBs hfBinj hmf hdim
  let g : B → EuclideanSpace ℝ (Fin 2) := fun b => if h : b ∈ Vb then Φ.symm ⟨b, h⟩ else 0
  have hfBV : ∀ x, fB x ∈ Vb := fun x => by
    rw [← SetLike.mem_coe, hVb]
    exact ⟨x, rfl⟩
  refine ⟨fB, g, Vb, fun w => rfl, hVb, fun x => ?_, hfBs, fun S hS => ?_, fun b hb => ?_⟩
  · have hΦx : Φ x = ⟨fB x, hfBV x⟩ := Subtype.ext (hΦ x)
    simp only [g, dite_eq_left (hfBV x), ← hΦx, Diffeomorph.symm_apply_apply]
  · have heq : fB '' S = Subtype.val '' (Φ '' S) := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Φ x, ⟨x, hx, rfl⟩, hΦ x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hΦ x).symm⟩
    rw [heq]
    exact Vb.isOpen.isOpenMap_subtype_val _ (Φ.toHomeomorph.isOpenMap _ hS)
  · have hres : (fun x : Vb => g x) = Φ.symm := by
      funext x
      simp only [g, dite_eq_left x.2]
    have h := Φ.symm.contMDiff ⟨b, hb⟩
    rw [← hres] at h
    exact contMDiffAt_subtype_iff.mp h

theorem exists_oneHandleCollar_of_isSmoothEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → M)
    (hF : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (F j))
    (hFbd : ∀ j, range (F j) ⊆ (𝓡∂ 3).boundary M)
    (hdisj : Disjoint (range (F 0)) (range (F 1))) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M),
      0 < a ∧ a ≤ 1 / 2 ∧ IsOpen V ∧ MapsTo θ V (oneHandleCollar a) ∧
      MapsTo Θ (oneHandleCollar a) V ∧ (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p ∈ oneHandleCollar a, θ (Θ p) = p) ∧
      (∀ w, Θ (w, -1) = F 0 w) ∧ (∀ w, Θ (w, 1) = F 1 w) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (oneHandleCollar a) := by
  classical
  obtain ⟨r, -, -, -, a₀, ha₀, c, hc, hcs, hc0, -, -, Y, -, dc, hdc⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar
      (n := 2) (M := M)
  let _ : Fact ((0 : ℝ) < a₀) := ⟨ha₀⟩
  let B := BoundaryManifold (𝓡∂ 3) M
  obtain ⟨f₀, g₀, W₀, hf₀, hW₀, hg₀, hf₀s, hf₀o, hg₀s⟩ :=
    exists_diffeomorph_boundary_of_isSmoothEmbedding_plane (F 0) (hF 0) (hFbd 0)
  obtain ⟨f₁, g₁, W₁, hf₁, hW₁, hg₁, hf₁s, hf₁o, hg₁s⟩ :=
    exists_diffeomorph_boundary_of_isSmoothEmbedding_plane (F 1) (hF 1) (hFbd 1)
  have hf₀W : ∀ w, f₀ w ∈ W₀ := fun w => by
    rw [← SetLike.mem_coe, hW₀]
    exact ⟨w, rfl⟩
  have hf₁W : ∀ w, f₁ w ∈ W₁ := fun w => by
    rw [← SetLike.mem_coe, hW₁]
    exact ⟨w, rfl⟩
  have hf₁W₀ : ∀ w, f₁ w ∉ W₀ := by
    intro w hw
    rw [← SetLike.mem_coe, hW₀] at hw
    obtain ⟨v, hv⟩ := hw
    have h1 : (f₀ v : M) = (f₁ w : M) := congrArg Subtype.val hv
    rw [hf₀, hf₁] at h1
    exact hdisj.ne_of_mem ⟨v, rfl⟩ ⟨w, rfl⟩ h1
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa : a ≤ a₀ := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  let G : B × Icc (0 : ℝ) a₀ → EuclideanSpace ℝ (Fin 2) × ℝ := fun q =>
    if q.1 ∈ W₀ then (g₀ q.1, -1 - (q.2 : ℝ)) else (g₁ q.1, 1 + (q.2 : ℝ))
  have hGs : ∀ q : B × Icc (0 : ℝ) a₀, q.1 ∈ W₀ ∨ q.1 ∈ W₁ →
      ContMDiffAt ((DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ G q := by
    intro q hq
    have ht : ContMDiffAt ((DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        (fun q : B × Icc (0 : ℝ) a₀ => (q.2 : ℝ)) q :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    rcases hq with hq | hq
    · have h1 : ContMDiffAt ((DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          (fun q : B × Icc (0 : ℝ) a₀ => (g₀ q.1, -1 - (q.2 : ℝ))) q :=
        ((hg₀s q.1 hq).comp q contMDiffAt_fst).prodMk_space (contMDiffAt_const.sub ht)
      apply h1.congr_of_eventuallyEq
      have hn : {q : B × Icc (0 : ℝ) a₀ | q.1 ∈ W₀} ∈ 𝓝 q :=
        (W₀.isOpen.preimage continuous_fst).mem_nhds hq
      filter_upwards [hn] with q' hq'
      simp only [G, ite_eq_left (show q'.1 ∈ W₀ from hq')]
    · have hq0 : q.1 ∉ W₀ := by
        rw [← SetLike.mem_coe, hW₁] at hq
        obtain ⟨w, hw⟩ := hq
        rw [← hw]
        exact hf₁W₀ w
      have h1 : ContMDiffAt ((DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          (fun q : B × Icc (0 : ℝ) a₀ => (g₁ q.1, 1 + (q.2 : ℝ))) q :=
        ((hg₁s q.1 hq).comp q contMDiffAt_fst).prodMk_space (contMDiffAt_const.add ht)
      apply h1.congr_of_eventuallyEq
      have hn : {q : B × Icc (0 : ℝ) a₀ | q.1 ∈ W₁} ∈ 𝓝 q :=
        (W₁.isOpen.preimage continuous_fst).mem_nhds hq
      filter_upwards [hn] with q' hq'
      have hq'0 : q'.1 ∉ W₀ := by
        have hq'' : q'.1 ∈ (W₁ : Set B) := hq'
        rw [hW₁] at hq''
        obtain ⟨w, hw⟩ := hq''
        rw [← hw]
        exact hf₁W₀ w
      simp only [G, ite_eq_right hq'0]
  let θ : M → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun m => if h : m ∈ Y then G (dc.symm ⟨m, h⟩).val else 0
  let Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M := fun p =>
    if p.2 < 0 then c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2))
    else c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1))
  let D : Set B := f₀ '' Metric.ball 0 (3 / 2) ∪ f₁ '' Metric.ball 0 (3 / 2)
  let V : Set M := c '' {q | q.1 ∈ D ∧ (q.2 : ℝ) < a}
  have hcU : ∀ q : B × Icc (0 : ℝ) a₀, ∀ hq : (q.2 : ℝ) < a₀,
      ∃ hY : c q ∈ Y, dc.symm ⟨c q, hY⟩ = ⟨q, hq⟩ := by
    intro q hq
    have h := hdc ⟨q, hq⟩
    refine ⟨h ▸ (dc ⟨q, hq⟩).2, ?_⟩
    have he : (⟨c q, h ▸ (dc ⟨q, hq⟩).2⟩ : Y) = dc ⟨q, hq⟩ := Subtype.ext h.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hθc : ∀ q : B × Icc (0 : ℝ) a₀, (q.2 : ℝ) < a₀ → θ (c q) = G q := by
    intro q hq
    obtain ⟨hY, hsymm⟩ := hcU q hq
    simp only [θ, dite_eq_left hY, hsymm]
  have hG0 : ∀ w (t : Icc (0 : ℝ) a₀), G (f₀ w, t) = (w, -1 - (t : ℝ)) := by
    intro w t
    simp only [G, ite_eq_left (hf₀W w), hg₀]
  have hG1 : ∀ w (t : Icc (0 : ℝ) a₀), G (f₁ w, t) = (w, 1 + (t : ℝ)) := by
    intro w t
    simp only [G, ite_eq_right (hf₁W₀ w), hg₁]
  have hΘ0 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, p.2 < 0 →
      Θ p = c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)) := fun p hp => ite_eq_left hp
  have hΘ1 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ¬ p.2 < 0 →
      Θ p = c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)) := fun p hp => ite_eq_right hp
  have hproj : ∀ x : ℝ, 0 ≤ x → x < a → (projIcc 0 a₀ ha₀.le x : ℝ) = x := by
    intro x h1 h2
    rw [projIcc_of_mem]
    exact ⟨h1, by linarith⟩
  refine ⟨a, V, θ, Θ, ha, ha2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD : IsOpen D := (hf₀o _ Metric.isOpen_ball).union (hf₁o _ Metric.isOpen_ball)
    have hVeq : V = Subtype.val '' (dc '' {p | p.val.1 ∈ D ∧ (p.val.2 : ℝ) < a}) := by
      ext m
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
        exact ⟨dc ⟨q, hqa⟩, ⟨⟨q, hqa⟩, ⟨hq1, hq2⟩, rfl⟩, hdc _⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p.val, hp, (hdc p).symm⟩
    rw [hVeq]
    exact Y.isOpen.isOpenMap_subtype_val _ (dc.toHomeomorph.isOpenMap _
      ((hD.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          continuous_const)))
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    rcases hq1 with ⟨w, hw, hwq⟩ | ⟨w, hw, hwq⟩
    · have hq : q = (f₀ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG0]
      refine ⟨mem_ball_zero_iff.mp hw, Or.inl ⟨by linarith, by linarith⟩⟩
    · have hq : q = (f₁ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG1]
      refine ⟨mem_ball_zero_iff.mp hw, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro p ⟨h1, h2⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hΘ0 p (by linarith)]
      refine ⟨(f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)), ⟨Or.inl ⟨p.1, ?_, rfl⟩, ?_⟩, rfl⟩
      · exact mem_ball_zero_iff.mpr h1
      · rw [hproj _ (by linarith) (by linarith)]
        linarith
    · rw [hΘ1 p (by linarith)]
      refine ⟨(f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)), ⟨Or.inr ⟨p.1, ?_, rfl⟩, ?_⟩, rfl⟩
      · exact mem_ball_zero_iff.mpr h1
      · rw [hproj _ (by linarith) (by linarith)]
        linarith
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    rcases hq1 with ⟨w, -, hwq⟩ | ⟨w, -, hwq⟩
    · have hq : q = (f₀ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG0, hΘ0 _ (by change -1 - (q.2 : ℝ) < 0; linarith)]
      congr 2
      apply Subtype.ext
      rw [hproj _ (by linarith) (by linarith)]
      ring
    · have hq : q = (f₁ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG1, hΘ1 _ (by change ¬ (1 + (q.2 : ℝ) < 0); linarith)]
      congr 2
      apply Subtype.ext
      rw [hproj _ (by linarith) (by linarith)]
      ring
  · rintro p ⟨h1, h2⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hΘ0 p (by linarith)]
      have hq : ((f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)) : B × Icc (0 : ℝ) a₀).2.val < a₀ := by
        change (projIcc 0 a₀ ha₀.le (-1 - p.2) : ℝ) < a₀
        rw [hproj _ (by linarith) (by linarith)]
        linarith
      rw [hθc _ hq, hG0, hproj _ (by linarith) (by linarith)]
      ext
      · rfl
      · change -1 - (-1 - p.2) = p.2
        ring
    · rw [hΘ1 p (by linarith)]
      have hq : ((f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)) : B × Icc (0 : ℝ) a₀).2.val < a₀ := by
        change (projIcc 0 a₀ ha₀.le (p.2 - 1) : ℝ) < a₀
        rw [hproj _ (by linarith) (by linarith)]
        linarith
      rw [hθc _ hq, hG1, hproj _ (by linarith) (by linarith)]
      ext
      · rfl
      · change 1 + (p.2 - 1) = p.2
        ring
  · intro w
    rw [hΘ0 _ (by norm_num)]
    change c (f₀ w, projIcc 0 a₀ ha₀.le (-1 - -1)) = F 0 w
    rw [sub_neg_eq_add, neg_add_cancel, projIcc_left, hc0, hf₀]
  · intro w
    rw [hΘ1 _ (by norm_num)]
    change c (f₁ w, projIcc 0 a₀ ha₀.le (1 - 1)) = F 1 w
    rw [sub_self, projIcc_left, hc0, hf₁]
  · intro m hm
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
    have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
    obtain ⟨hY, hsymm⟩ := hcU q hqa
    have hqW : q.1 ∈ W₀ ∨ q.1 ∈ W₁ := by
      rcases hq1 with ⟨w, -, hwq⟩ | ⟨w, -, hwq⟩
      · rw [← hwq]
        exact Or.inl (hf₀W w)
      · rw [← hwq]
        exact Or.inr (hf₁W w)
    apply ContMDiffAt.contMDiffWithinAt
    have hres : (fun x : Y => θ x) = G ∘ Subtype.val ∘ dc.symm := by
      funext x
      simp only [θ, dite_eq_left x.2, Function.comp_apply]
    have h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x : Y => θ x)
        ⟨c q, hY⟩ := by
      rw [hres]
      have hq : (dc.symm ⟨c q, hY⟩).val = q := by rw [hsymm]
      refine ContMDiffAt.comp (I' := (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        _ ?_ (contMDiff_subtype_val.contMDiffAt.comp _ (dc.symm.contMDiff _))
      rw [Function.comp_apply, hq]
      exact hGs q hqW
    exact contMDiffAt_subtype_iff.mp h
  · intro p hp
    obtain ⟨h1, h2⟩ := hp
    have hfst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1) := contDiff_fst.contMDiff
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have hN : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.2 < 0} ∈ 𝓝 p :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (by change p.2 < 0; linarith)
      have hsl' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => -1 - p.2) :=
        contDiff_const.sub contDiff_snd
      have hpr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 1) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => projIcc 0 a₀ ha₀.le (-1 - p.2))
          (oneHandleCollar a ∩ {p | p.2 < 0}) := by
        refine contMDiffOn_projIcc.comp hsl'.contMDiff.contMDiffOn fun q hq => ?_
        obtain ⟨-, hq2⟩ := hq.1
        rcases hq2 with ⟨hq2, hq3⟩ | ⟨hq2, -⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso
          have := hq.2
          change q.2 < 0 at this
          linarith
      have hG : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)))
          (oneHandleCollar a ∩ {p | p.2 < 0}) :=
        hcs.comp_contMDiffOn ((hf₀s.comp hfst).contMDiffOn.prodMk hpr)
      have hW : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ
          (oneHandleCollar a ∩ {p | p.2 < 0}) p := by
        refine (hG p ⟨⟨h1, Or.inl ⟨h2, h3⟩⟩, by change p.2 < 0; linarith⟩).congr
          (fun q hq => hΘ0 q hq.2) (hΘ0 p (by linarith))
      exact (contMDiffWithinAt_inter hN).mp hW
    · have hN : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ¬ p.2 < 0} ∈ 𝓝 p := by
        have ho : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < p.2} :=
          isOpen_lt continuous_const continuous_snd
        exact Filter.mem_of_superset (ho.mem_nhds (by change 0 < p.2; linarith))
          fun q hq => not_lt.mpr (le_of_lt hq)
      have hsl' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 - 1) :=
        contDiff_snd.sub contDiff_const
      have hpr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 1) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => projIcc 0 a₀ ha₀.le (p.2 - 1))
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) := by
        refine contMDiffOn_projIcc.comp hsl'.contMDiff.contMDiffOn fun q hq => ?_
        obtain ⟨-, hq2⟩ := hq.1
        rcases hq2 with ⟨-, hq3⟩ | ⟨hq2, hq3⟩
        · exfalso
          have := hq.2
          change ¬ q.2 < 0 at this
          linarith
        · exact ⟨by linarith, by linarith⟩
      have hG : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)))
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) :=
        hcs.comp_contMDiffOn ((hf₁s.comp hfst).contMDiffOn.prodMk hpr)
      have hW : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) p := by
        refine (hG p ⟨⟨h1, Or.inr ⟨h2, h3⟩⟩, by change ¬ p.2 < 0; linarith⟩).congr
          (fun q hq => hΘ1 q hq.2) (hΘ1 p (by linarith))
      exact (contMDiffWithinAt_inter hN).mp hW

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

noncomputable def planarReflectionDiffeomorph :
    Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ where
  toEquiv := planarReflection.toLinearEquiv.toEquiv
  contMDiff_toFun := planarReflection.toContinuousLinearEquiv.contDiff.contMDiff
  contMDiff_invFun := planarReflection.symm.toContinuousLinearEquiv.contDiff.contMDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isSmoothHandleStage_adjunction_one
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → M)
    (hf : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f j))
    (hfbd : ∀ j, range (f j) ⊆ (𝓡∂ 3).boundary M)
    (hdisj : Disjoint (range (f 0)) (range (f 1)))
    (hrange : range ψ = ⋃ j, f j '' Metric.closedBall 0 1) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \
          ψ '' {z | z.val.val ∈ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ
            ({0, 1} : Set ℝ)}) ∪
        adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}) := by
  classical
  obtain ⟨Fb, Ft, hFF, hb, ht⟩ := exists_oneHandle_end_assignment ψ hψ.continuous f
    (fun j => (hf j).contMDiff.continuous) hdisj hrange
  have hFbS : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ Fb := by
    rcases hFF with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hf 0
    · exact hf 1
  have hFtS : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ Ft := by
    rcases hFF with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hf 1
    · exact hf 0
  have hFbbd : range Fb ⊆ (𝓡∂ 3).boundary M := by
    rcases hFF with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hfbd 0
    · exact hfbd 1
  have hFtbd : range Ft ⊆ (𝓡∂ 3).boundary M := by
    rcases hFF with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hfbd 1
    · exact hfbd 0
  have hFdisj : Disjoint (range Fb) (range Ft) := by
    rcases hFF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj
    · exact hdisj.symm
  obtain ⟨L, Ext, hL, hExt, hExtr, hExt1, hExt2, hEb, hEt⟩ :=
    exists_oneHandle_alignment ψ hψ Fb Ft hFbS.isEmbedding hFtS.isEmbedding hb ht
  have hFtL : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Ft ∘ L) := by
    rcases hL with rfl | rfl
    · exact hFtS
    · exact hFtS.comp_diffeomorph planarReflectionDiffeomorph
  have hrangeL : range (Ft ∘ L) = range Ft := by
    rcases hL with rfl | rfl
    · exact Function.surjective_id.range_comp Ft
    · exact planarReflection.surjective.range_comp Ft
  let Fc : Fin 2 → EuclideanSpace ℝ (Fin 2) → M := ![Fb, Ft ∘ L]
  have hFcS : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Fc j) := by
    intro j
    fin_cases j
    · exact hFbS
    · exact hFtL
  have hFcbd : ∀ j, range (Fc j) ⊆ (𝓡∂ 3).boundary M := by
    intro j
    fin_cases j
    · exact hFbbd
    · change range (Ft ∘ L) ⊆ _
      rw [hrangeL]
      exact hFtbd
  have hFcdisj : Disjoint (range (Fc 0)) (range (Fc 1)) := by
    change Disjoint (range Fb) (range (Ft ∘ L))
    rw [hrangeL]
    exact hFdisj
  obtain ⟨a, V, θ, Θ, ha, ha2, hV, hθV, hΘO, hΘθ, hθΘ, hΘb, hΘt, hθs, hΘs⟩ :=
    exists_oneHandleCollar_of_isSmoothEmbedding Fc hFcS hFcbd hFcdisj
  have hA : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := hψ.compactSpace
  have hP : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hi : IsClosedEmbedding (Subtype.val : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} →
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  have hExti : ∀ b, |(Ext b).2| = 1 ↔ b ∈ range (Subtype.val :
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} →
          Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) := by
    intro b
    rw [hExt2, Subtype.range_coe]
    exact ⟨fun h => ⟨b.2.1, h⟩, fun h => h.2⟩
  have hΘi : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, Θ (Ext z.val) = ψ z := by
    intro z
    rcases z.2.2 with h | h
    · obtain ⟨h1, h2⟩ := hEb z h
      have he : Ext z.val = ((Ext z.val).1, -1) := Prod.ext rfl h1
      rw [he, hΘb]
      exact h2
    · obtain ⟨h1, h2⟩ := hEt z h
      have he : Ext z.val = ((Ext z.val).1, 1) := Prod.ext rfl h1
      rw [he, hΘt]
      exact h2
  have hstage := isSmoothHandleStage_adjunction_of_oneHandleCollar hi hψ hExt hExtr hExti ha
    ha2 hV hθV hΘO hΘθ hθΘ hΘi hθs hΘs
  have hFr : {b : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
      ‖(Ext b).1‖ = 1} = {z | z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := by
    ext b
    change ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2 ∧ b.val.2 ∈ Icc (0 : ℝ) 1
    rw [hExt1]
    exact ⟨fun h => ⟨h, b.2.2⟩, fun h => h.1⟩
  have hRFr : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)},
      z ∉ {z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} |
          z.val.val ∈ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ)} →
      z.val ∈ {z : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := by
    intro z hz
    refine ⟨?_, z.val.2.2⟩
    by_contra hbd
    exact hz ⟨⟨z.2.1, hbd⟩, z.2.2⟩
  rw [DifferentialGeometry.Topology.Handle.adjunctionLower_boundary_sdiff_union_eq hRFr, ← hFr]
  exact hstage

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSmoothHandleStage_adjunction_zero
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ (∅ : Set (Fin 4 → ℝ))} → M) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ψ)
      (adjunctionLower ψ '' (𝓡∂ 3).boundary M ∪
        adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 3}) := by
  let q : AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ψ ≃ₜ
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ⊕ M) :=
    { toFun := Quot.lift id (by
        intro x y hxy
        rcases hxy with ⟨z, _⟩
        exact (Set.notMem_empty _ z.property).elim)
      invFun := adjunctionMk _ ψ
      left_inv := by
        intro x
        refine Quot.inductionOn x ?_
        intro y
        rfl
      right_inv := by
        intro x
        rfl
      continuous_toFun := continuous_adjunction_lift _ _ (by
        intro x y hxy
        rcases hxy with ⟨z, _⟩
        exact (Set.notMem_empty _ z.property).elim) continuous_id
      continuous_invFun := continuous_adjunctionMk _ _ }
  let c := DifferentialGeometry.Topology.Attachment.stdSimplexClosedCellHomeomorph 3
  let e := q.trans (Homeomorph.sumCongr c (Homeomorph.refl M))
  let _ : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
    DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
  let _ : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
    DifferentialGeometry.Topology.Handle.closedCellIsManifold 2
  refine ⟨ClosedCell 3 ⊕ M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, ?_⟩
  have hq_lower (x : M) : q (adjunctionLower ψ x) = Sum.inr x := rfl
  have hq_cell (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) : q (adjunctionCell Subtype.val ψ x) = Sum.inl x := rfl
  have he_lower (x : M) : e (adjunctionLower ψ x) = Sum.inr x := by
    change (Homeomorph.sumCongr c (Homeomorph.refl M)) (q (adjunctionLower ψ x)) = _
    rw [hq_lower x]
    rfl
  have he_cell (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :
      e (adjunctionCell Subtype.val ψ x) = Sum.inl (c x) := by
    change (Homeomorph.sumCongr c (Homeomorph.refl M))
      (q (adjunctionCell Subtype.val ψ x)) = _
    rw [hq_cell x]
    rfl
  have hc_boundary (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :
      ‖((c x : ClosedCell 3).val : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
        x.val ∈ stdSimplexBoundary 3 := by
    change ‖((DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm x).val : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    simpa [stdSimplexBoundary, DifferentialGeometry.Simplex.boundary] using
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
        (e := (EuclideanSpace.equiv (Fin 3) ℝ).symm) x)
  have h_lower : e '' (adjunctionLower ψ '' (𝓡∂ 3).boundary M) =
      Sum.inr '' (𝓡∂ 3).boundary M := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, he_lower z⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨adjunctionLower ψ y, ⟨y, hy, rfl⟩, he_lower y⟩
  have h_cell : e '' (adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 3}) =
      Sum.inl '' {z : ClosedCell 3 | ‖z.val‖ = 1} := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨c z, (hc_boundary z).mpr hz, he_cell z⟩
    · rintro ⟨y, hy, rfl⟩
      let z := c.symm y
      have hcz : c z = y := by
        dsimp [z]
        exact c.apply_symm_apply y
      have hz : z.val ∈ stdSimplexBoundary 3 := (hc_boundary z).mp (by
        rw [hcz]
        exact hy)
      exact ⟨adjunctionCell Subtype.val ψ z, ⟨z, hz, rfl⟩, by
        simpa [hcz] using he_cell z⟩
  rw [Set.image_union, h_lower, h_cell]
  rw [ModelWithCorners.boundary_disjointUnion]
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  exact Set.union_comm _ _

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
def IsPLCellAttachment (n : ℕ) (P B : Set F) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) : Prop :=
  IsPLBall n P ∧ B ⊆ P ∧
    ∃ g : F → E, IsPLHomeomorphOn g P C ∧ IsPLHomeomorphOn g B (C ∩ L.space) ∧
      let A : Set P := {z | z.val ∈ B}
      ∃ φ : A → L.space, IsClosedEmbedding φ ∧
        (∀ z, (φ z : E) = g z.val.val) ∧
        (∀ z, (φ z : E) ∈ (boundaryComplex n L).space) ∧
        ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ N,
          (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
          ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val

theorem IsPLCellAttachment.nonempty {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : C.Nonempty := by
  obtain ⟨hP, _, g, hg, _⟩ := h
  obtain ⟨x, hx⟩ := hP.nonempty
  exact ⟨g x, hg.bijOn.mapsTo hx⟩

theorem IsPLCellAttachment.cell_subset {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : C ⊆ N := by
  obtain ⟨_, _, g, hg, _, φ, _, _, _, e, _, he⟩ := h
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hg.bijOn.surjOn hx
  exact he ⟨z, hz⟩ ▸ (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property

theorem IsPLCellAttachment.lower_subset {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : L.space ⊆ N := by
  obtain ⟨_, _, _, _, _, φ, _, _, _, e, he, _⟩ := h
  intro x hx
  have hxe : (e (adjunctionLower φ ⟨x, hx⟩) : E) = x := he ⟨x, hx⟩
  exact hxe ▸ (e (adjunctionLower φ ⟨x, hx⟩)).property

open Classical in
def IsPLThreeHandleAttachment (k : Fin 4) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) : Prop :=
  match k.val with
  | 0 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N
  | 1 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N
  | 2 => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N
  | _ => IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C N

open Classical in
def IsPLCellAttachmentWith (n : ℕ) (P B : Set F) (L : Geometry.SimplicialComplex ℝ E)
    (C N : Set E) (g : F → E) : Prop :=
  IsPLBall n P ∧ B ⊆ P ∧ IsPLHomeomorphOn g P C ∧ IsPLHomeomorphOn g B (C ∩ L.space) ∧
    let A : Set P := {z | z.val ∈ B}
    ∃ φ : A → L.space, IsClosedEmbedding φ ∧
      (∀ z, (φ z : E) = g z.val.val) ∧
      (∀ z, (φ z : E) ∈ (boundaryComplex n L).space) ∧
      ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ N,
        (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
        ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val

theorem IsPLCellAttachment.exists_isPLCellAttachmentWith {n : ℕ} {P B : Set F}
    {L : Geometry.SimplicialComplex ℝ E} {C N : Set E}
    (h : IsPLCellAttachment n P B L C N) : ∃ g : F → E, IsPLCellAttachmentWith n P B L C N g := by
  obtain ⟨hP, hBP, g, hg, hgB, hrest⟩ := h
  exact ⟨g, hP, hBP, hg, hgB, hrest⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_zero [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 4 → ℝ) → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N'.space g) :
    (boundaryComplex 3 N').space = (boundaryComplex 3 L).space ∪ g '' stdSimplexBoundary 3 := by
  obtain ⟨hP, hBP, hg, hgB, φ, hφ, hφg, hφbd, e, helow, hecell⟩ := hatt
  have hN : N'.space = L.space ∪ C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨q, hq⟩ := Quot.exists_rep (e.symm ⟨x, hx⟩)
      have hqe : e (Quot.mk (adjunctionRel Subtype.val φ) q) = ⟨x, hx⟩ := by
        rw [hq, e.apply_symm_apply]
      cases q with
      | inl z =>
          have hzx : (e (adjunctionCell Subtype.val φ z) : E) = x := by
            change (e (Quot.mk (adjunctionRel Subtype.val φ) (Sum.inl z)) : E) = x
            exact congrArg Subtype.val hqe
          have hzC : g z ∈ C := hg.bijOn.mapsTo z.property
          right
          rw [← hzx, hecell z]
          exact hzC
      | inr z =>
          have hzx : (e (adjunctionLower φ z) : E) = x := by
            change (e (Quot.mk (adjunctionRel Subtype.val φ) (Sum.inr z)) : E) = x
            exact congrArg Subtype.val hqe
          left
          rw [← hzx, helow z]
          exact z.property
    · rintro x (hx | hx)
      · have hxN := (e (adjunctionLower φ ⟨x, hx⟩)).property
        rwa [helow ⟨x, hx⟩] at hxN
      · obtain ⟨z, hz, hzx⟩ := hg.bijOn.surjOn hx
        have hzN := (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property
        rw [hecell ⟨z, hz⟩] at hzN
        rwa [hzx] at hzN
  have hdis : Disjoint L.space C := by
    have hCL : C ∩ L.space = ∅ := by
      simpa using hgB.image_eq.symm
    rw [Set.disjoint_left]
    intro x hxL hxC
    have hx : x ∈ C ∩ L.space := ⟨hxC, hxL⟩
    rw [hCL] at hx
    exact Set.notMem_empty x hx
  have hCpoly : IsPolyhedron C := by
    rw [← hg.image_eq]
    exact hg.isPiecewiseAffineOn.isPolyhedron_image hP.isPolyhedron
  obtain ⟨Q, hQfin, hQspace⟩ := hCpoly.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQball : IsPLBall 3 Q.space := by
    rw [hQspace]
    exact ⟨g, hg⟩
  have hQ : IsCombinatorialManifoldWithBoundary 3 Q := hQball.isCombinatorialManifoldWithBoundary
  have hNL : L.space ⊆ N'.space := by
    rw [hN]
    exact subset_union_left
  have hNQ : Q.space ⊆ N'.space := by
    rw [hN, hQspace]
    exact subset_union_right
  have hLclosed : IsClosed L.space := (isPolyhedron_space L).isClosed
  have hCclosed : IsClosed C := hCpoly.isClosed
  have hLnhds : ∀ x ∈ L.space, L.space ∈ 𝓝[N'.space] x := by
    intro x hx
    have hxC : x ∉ C := fun hxC => disjoint_left.mp hdis hx hxC
    have hO : Cᶜ ∈ 𝓝 x := hCclosed.isOpen_compl.mem_nhds hxC
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
    rw [hN] at hyN
    rcases hyN with hyL | hyC
    · exact hyL
    · exact (hyO hyC).elim
  have hQnhds : ∀ x ∈ Q.space, Q.space ∈ 𝓝[N'.space] x := by
    intro x hx
    have hxL : x ∉ L.space := by
      intro hxL
      exact disjoint_left.mp hdis hxL (by rwa [← hQspace])
    have hO : L.spaceᶜ ∈ 𝓝 x := hLclosed.isOpen_compl.mem_nhds hxL
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
    rw [hN] at hyN
    rcases hyN with hyL | hyQ
    · exact (hyO hyL).elim
    · exact hQspace.symm ▸ hyQ
  have hQbd : (boundaryComplex 3 Q).space = g '' stdSimplexBoundary 3 := by
    simpa using (hg.image_stdSimplexBoundary_eq_boundaryComplex (m := 2) Q hQspace).symm
  ext x
  constructor
  · intro hx
    have hxN : x ∈ N'.space := boundaryComplex_space_subset 3 N' hx
    rw [hN] at hxN
    rcases hxN with hxL | hxC
    · left
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' L hN' hL hNL hxL
        (hLnhds x hxL)).mpr hx
    · right
      have hxQ : x ∈ Q.space := by rwa [hQspace]
      have hxQbd := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' Q hN' hQ hNQ hxQ
        (hQnhds x hxQ)).mpr hx
      rwa [hQbd] at hxQbd
  · rintro (hxL | hxC)
    · have hxLspace : x ∈ L.space := boundaryComplex_space_subset 3 L hxL
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' L hN' hL hNL hxLspace
        (hLnhds x hxLspace)).mp hxL
    · have hxQbd : x ∈ (boundaryComplex 3 Q).space := by rwa [hQbd]
      have hxQ : x ∈ Q.space := boundaryComplex_space_subset 3 Q hxQbd
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' Q hN' hQ hNQ hxQ
        (hQnhds x hxQ)).mp hxQbd

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Geometry.Boundary.Manifold

theorem nonempty_homeomorph_stdSimplexBoundary_three_sphere :
    Nonempty ({z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hset : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} =
      DifferentialGeometry.Simplex.boundary (Fin (3 + 1)) := by
    ext z
    exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  exact ⟨(Homeomorph.setCongr hset).trans
    (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)⟩

theorem isClopen_boundaryManifold_preimage_range_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    IsClopen ((fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  obtain ⟨a₀⟩ := nonempty_homeomorph_stdSimplexBoundary_three_sphere
  let ψ' : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} →
      BoundaryManifold (𝓡∂ 3) M := fun z => ⟨ψ z, hψbd (mem_range_self z)⟩
  have hψ'c : Continuous ψ' := hψ.continuous.subtype_mk _
  have hψ'i : Function.Injective ψ' := fun z w h => hψ.injective (congrArg Subtype.val h)
  have hpre : (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ = range ψ' := by
    ext b
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  refine ⟨hψ.isClosed_range.preimage continuous_subtype_val, ?_⟩
  rw [hpre, isOpen_iff_forall_mem_open]
  rintro _ ⟨z, rfl⟩
  let σ := chartAt (EuclideanSpace ℝ (Fin 2)) (a₀ z)
  let f : σ.target → BoundaryManifold (𝓡∂ 3) M := fun u => ψ' (a₀.symm (σ.symm u))
  have hfc : Continuous f := hψ'c.comp (a₀.symm.continuous.comp
    (σ.continuousOn_symm.comp_continuous continuous_subtype_val fun u => u.2))
  have hfi : Function.Injective f := fun u v h =>
    Subtype.ext (σ.symm.injOn u.2 v.2 (a₀.symm.injective (hψ'i h)))
  refine ⟨range f, ?_, isOpen_range_of_isOpen_of_continuous_injective_real (𝓡 2)
    σ.open_target f hfc hfi, ⟨σ (a₀ z), σ.map_source (mem_chart_source _ _)⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  · change ψ' (a₀.symm (σ.symm (σ (a₀ z)))) = ψ' z
    rw [σ.left_inv (mem_chart_source _ _), Homeomorph.symm_apply_apply]

theorem exists_opens_boundaryManifold_homeomorph_sphere
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ W : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M),
      IsClosed (W : Set (BoundaryManifold (𝓡∂ 3) M)) ∧ CompactSpace W ∧
      (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) '' W = range ψ ∧
      Nonempty (W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have hcl := isClopen_boundaryManifold_preimage_range_of_isClosedEmbedding ψ hψ hψbd
  obtain ⟨a₀⟩ := nonempty_homeomorph_stdSimplexBoundary_three_sphere
  let ψ' : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} →
      BoundaryManifold (𝓡∂ 3) M := fun z => ⟨ψ z, hψbd (mem_range_self z)⟩
  have hψ'e : IsEmbedding ψ' := IsEmbedding.subtypeVal.of_comp_iff.mp hψ.isEmbedding
  have hpre : (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ = range ψ' := by
    ext b
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  let W : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M) := ⟨_, hcl.isOpen⟩
  let hW : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((Homeomorph.setCongr hpre).trans hψ'e.toHomeomorph.symm).trans a₀
  refine ⟨W, hcl.isClosed, hW.symm.compactSpace, ?_, ⟨hW⟩⟩
  change (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ''
    ((fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ) = range ψ
  rw [image_preimage_eq_inter_range, inter_eq_left]
  rintro _ ⟨z, rfl⟩
  exact ⟨ψ' z, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex
  (exists_face_enumeration_monotone_card geometricFacePrefix geometricFacePrefix_faces
    geometricFacePrefix_le geometricFacePrefix_last facePrefix facePrefix_zero facePrefix_le
    facePrefix_monotone facePrefix_succ_faces notMem_facePrefix_self mem_facePrefix_of_ssubset
    card_le_of_mem_facePrefix)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {m : ℕ} (e : Fin m ≃ K.faces)
  (he : Monotone fun i => (e i).val.card)

theorem geometricFacePrefix_succ (i : Fin m) :
    geometricFacePrefix K e he (i.val + 1) =
      subcomplexGeneratedBy K (insert (e i).val (geometricFacePrefix K e he i.val).faces) := by
  ext s
  rw [geometricFacePrefix_faces, facePrefix_succ_faces]
  constructor
  · rintro (rfl | hs)
    · exact ⟨(e i).val, ⟨(e i).property, Or.inl rfl⟩,
        Finset.Subset.refl _, K.nonempty_of_mem_faces (e i).property⟩
    · exact ⟨s, ⟨geometricFacePrefix_le K e he i.val hs, Or.inr hs⟩,
        Finset.Subset.refl _, (geometricFacePrefix K e he i.val).nonempty_of_mem_faces hs⟩
  · rintro ⟨t, ⟨_, ht⟩, hst, hs⟩
    rcases ht with rfl | ht
    · by_cases hsi : s = (e i).val
      · exact Or.inl hsi
      · exact Or.inr (mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i hs
          (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hsi⟩))
    · exact Or.inr ((geometricFacePrefix K e he i.val).down_closed ht hst hs)

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_zero :
    (derivedNeighborhood K (geometricFacePrefix K e he 0)).space = ∅ := by
  classical
  rw [← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he 0),
    geometricFacePrefix_faces, facePrefix_zero]
  change (⋃ s ∈ (∅ : Set (Finset E)), (derivedNeighborhoodCell K s).space) = ∅
  simp

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_last :
    (derivedNeighborhood K (geometricFacePrefix K e he m)).space = K.space := by
  classical
  rw [geometricFacePrefix_last]
  refine Subset.antisymm (derivedNeighborhood_space_subset K K) ?_
  rw [← iUnion_derivedNeighborhoodCell_space K K Subset.rfl]
  exact space_subset_iUnion_derivedNeighborhoodCell_space K K Subset.rfl

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_succ (i : Fin m) :
    (derivedNeighborhood K (geometricFacePrefix K e he (i.val + 1))).space =
      (derivedNeighborhood K (geometricFacePrefix K e he i.val)).space ∪
        (derivedNeighborhoodCell K (e i).val).space := by
  classical
  rw [geometricFacePrefix_succ, derivedNeighborhood_space_of_insert_face K _
    (geometricFacePrefix_le K e he i.val) (e i).property
    (fun _ ht hti => mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i ht hti)]
  exact union_comm _ _

open Classical in
theorem derivedNeighborhood_geometricFacePrefix_monotone :
    Monotone fun i => (derivedNeighborhood K (geometricFacePrefix K e he i)).space := by
  classical
  intro i j hij
  dsimp only
  rw [← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he i),
    ← iUnion_derivedNeighborhoodCell_space K _ (geometricFacePrefix_le K e he j)]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨s, facePrefix_monotone K.toPreAbstractSimplicialComplex e he hij hs, hxs⟩

open Classical in
theorem exists_derivedNeighborhood_filtration [FiniteDimensional ℝ E] [Finite K.faces]
    {n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) :
    ∃ m : ℕ, ∃ e : Fin m ≃ K.faces, ∃ he : Monotone (fun i => (e i).val.card),
      let L := geometricFacePrefix K e he
      let N := fun i => derivedNeighborhood K (L i)
      (N 0).space = ∅ ∧ (N m).space = K.space ∧ Monotone (fun i => (N i).space) ∧
        (∀ i, IsCombinatorialManifoldWithBoundary (n + 2) (N i)) ∧
        ∀ i : Fin m, (e i).val ∉ (L i.val).faces ∧
          (∀ t : Finset E, t.Nonempty → t ⊂ (e i).val → t ∈ (L i.val).faces) ∧
          (∀ t ∈ (L i.val).faces, t.card ≤ (e i).val.card) ∧
          L (i.val + 1) = subcomplexGeneratedBy K (insert (e i).val (L i.val).faces) ∧
          (N (i.val + 1)).space = (N i.val).space ∪ (derivedNeighborhoodCell K (e i).val).space ∧
          (derivedNeighborhoodCell K (e i).val).space ∩ (N i.val).space ⊆
            (boundaryComplex (n + 2) (N i.val)).space := by
  classical
  obtain ⟨m, e, he⟩ := exists_face_enumeration_monotone_card K.toPreAbstractSimplicialComplex
  refine ⟨m, e, he, derivedNeighborhood_geometricFacePrefix_zero K e he,
    derivedNeighborhood_geometricFacePrefix_last K e he,
    derivedNeighborhood_geometricFacePrefix_monotone K e he,
    fun i => hK.derivedNeighborhood _, ?_⟩
  intro i
  have hnot := notMem_facePrefix_self K.toPreAbstractSimplicialComplex e he i
  exact ⟨hnot,
    fun _ ht hti => mem_facePrefix_of_ssubset K.toPreAbstractSimplicialComplex e he i ht hti,
    fun _ ht => card_le_of_mem_facePrefix K.toPreAbstractSimplicialComplex e he i ht,
    geometricFacePrefix_succ K e he i, derivedNeighborhood_geometricFacePrefix_succ K e he i,
    derivedNeighborhoodCell_inter_subset_boundary_derivedNeighborhood K _ hK
      (geometricFacePrefix_le K e he i.val) (e i).property hnot⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLCellAttachment_derivedNeighborhoodCell
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    {P B : Set F} (hBP : B ⊆ P) {g : F → E}
    (hg : IsPLHomeomorphOn g P (derivedNeighborhoodCell K s).space)
    (hgB : IsPLHomeomorphOn g B
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space)) :
    IsPLCellAttachment (n + 2) P B (derivedNeighborhood K L) (derivedNeighborhoodCell K s).space
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
  classical
  let A : Set P := {z | z.val ∈ B}
  have hset : (fun z : P => g z.val) '' A = g '' B := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hBP hz⟩, hz, rfl⟩
  refine ⟨(hK.isPLBall_derivedNeighborhoodCell hs).of_isPLHomeomorphOn hg.symm,
    hBP, g, hg, hgB, ?_⟩
  exact exists_derivedNeighborhoodCell_attachment K L hK hLK hs hsL hproper A hg
    (hset.trans hgB.image_eq)

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_vertex
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 1) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 1) (hsL : s ∉ L.faces) :
    ∃ g : (Fin (n + 3) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3))) (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g ∅
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  have hmeet : (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxs, hxL⟩
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK] at hxL
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxL
    have htc : t.card = 1 := by
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht)
      have hle := hL t ht
      omega
    have hne : s ≠ t := fun h => hsL (h.symm ▸ ht)
    exact disjoint_left.mp (disjoint_derivedNeighborhoodCell_of_card_eq K hs (hLK ht)
      (hcard.trans htc.symm) hne) hxs hxt
  obtain ⟨g, hg⟩ := hK.isPLBall_derivedNeighborhoodCell hs
  refine ⟨g, hg, ?_⟩
  rw [hmeet]
  simpa using hg.restrict IsPolyhedron.empty (empty_subset _)

open Classical in
theorem exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge_pair
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 2) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 2) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc 0 1) (derivedNeighborhoodCell K s).space ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hea : ({a, b} : Finset E) ≠ {a} := by simpa [Finset.ext_iff] using hab.symm
  have heb : ({a, b} : Finset E) ≠ {b} := by simpa [Finset.ext_iff] using hab
  have ha := hproper {a} (Finset.singleton_nonempty a)
    (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, hea.symm⟩)
  have hb := hproper {b} (Finset.singleton_nonempty b)
    (Finset.ssubset_iff_subset_ne.mpr ⟨by simp, heb.symm⟩)
  have hfin : L.faces.Finite := (Set.toFinite K.faces).subset hLK
  let d := hfin.toFinset
  have hmeet := derivedNeighborhoodCell_edge_inter_iUnion K hab hs d
    (fun t ht => ⟨hLK (hfin.mem_toFinset.mp ht), hL t (hfin.mem_toFinset.mp ht)⟩)
    (fun ht => hsL (hfin.mem_toFinset.mp ht)) (hfin.mem_toFinset.mpr ha) (hfin.mem_toFinset.mpr hb)
  have hU : (⋃ t ∈ d, (derivedNeighborhoodCell K t).space) = (derivedNeighborhood K L).space := by
    change (⋃ t ∈ (hfin.toFinset : Set (Finset E)), (derivedNeighborhoodCell K t).space) = _
    rw [hfin.coe_toFinset]
    exact iUnion_derivedNeighborhoodCell_space K L hLK
  rw [hU] at hmeet
  obtain ⟨g, hg, hg0, hg1⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge K hK hab hs
  let P := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  have hends : P ×ˢ ({0, 1} : Set ℝ) = P ×ˢ {0} ∪ P ×ˢ {1} := by
    ext z
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  have himage : g '' (P ×ˢ ({0, 1} : Set ℝ)) =
      (derivedNeighborhoodCell K {a, b}).space ∩ (derivedNeighborhood K L).space := by
    rw [hends, image_union, hg0, hg1, hmeet]
  have hpoly : IsPolyhedron (P ×ˢ ({0, 1} : Set ℝ)) := by
    rw [hends]
    exact (isPolyhedron_prod_singleton (isPLBall_stdSimplex 2).isPolyhedron 0).union
      (isPolyhedron_prod_singleton (isPLBall_stdSimplex 2).isPolyhedron 1)
  have hsub : P ×ˢ ({0, 1} : Set ℝ) ⊆ P ×ˢ Icc 0 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases ht with rfl | rfl <;> exact ⟨hx, by norm_num⟩
  refine ⟨g, hg, ?_⟩
  rw [← himage]
  exact hg.restrict hpoly hsub

open Classical in
theorem isPLThreeHandleAttachment_derivedNeighborhoodCell
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ s.card)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    (k : Fin 4) (hcard : s.card = k.val + 1) :
    IsPLThreeHandleAttachment k (derivedNeighborhood K L) (derivedNeighborhoodCell K s).space
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
  classical
  have hKw := hK.isCombinatorialManifoldWithBoundary
  fin_cases k
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_vertex K L hKw hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (empty_subset _) hg hgB
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_edge_pair K L hKw hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL hproper
    apply isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper ?_ hg hgB
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases ht with rfl | rfl <;> exact ⟨hx, by norm_num⟩
  · obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_triangle K L hK hLK
      (fun t ht => by simpa [hcard] using hL t ht) hs hcard hsL hproper
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (prod_mono (fun _ hx => hx.1) Subset.rfl) hg hgB
  · have hmax (t : Finset E) (ht : t ∈ K.faces) (hst : s ⊆ t) : s = t := by
      apply Finset.eq_of_subset_of_card_le hst
      have htcard := hK.card_le K ht
      simpa [hcard] using htcard
    obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_maximal
      K L hK hLK hs hmax hsL hproper
    exact isPLCellAttachment_derivedNeighborhoodCell K L hKw hLK hs hsL hproper
      (fun _ hx => hx.1) hg hgB

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex (geometricFacePrefix geometricFacePrefix_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_pl_three_handle_filtration
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) :
    ∃ m : ℕ, ∃ e : Fin m ≃ K.faces, ∃ he : Monotone (fun i => (e i).val.card),
      ∃ k : Fin m → Fin 4, (∀ i, (k i).val + 1 = (e i).val.card) ∧ Monotone k ∧
      let L := geometricFacePrefix K e he
      let N := fun i => derivedNeighborhood K (L i)
      (N 0).space = ∅ ∧ (N m).space = K.space ∧ Monotone (fun i => (N i).space) ∧
        (∀ i, IsCombinatorialManifoldWithBoundary 3 (N i)) ∧
        ∀ i : Fin m, IsPLThreeHandleAttachment (k i) (N i.val)
          (derivedNeighborhoodCell K (e i).val).space (N (i.val + 1)).space := by
  classical
  obtain ⟨m, e, he, hzero, hlast, hmono, hman, hstep⟩ :=
    exists_derivedNeighborhood_filtration K hK.isCombinatorialManifoldWithBoundary
  have hbound (i : Fin m) : (e i).val.card - 1 < 4 := by
    have hcard := hK.card_le K (e i).property
    omega
  let k : Fin m → Fin 4 := fun i => ⟨(e i).val.card - 1, hbound i⟩
  have hk (i : Fin m) : (k i).val + 1 = (e i).val.card := by
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces (e i).property)
    dsimp only [k]
    omega
  refine ⟨m, e, he, k, hk, ?_, hzero, hlast, hmono, hman, ?_⟩
  · intro i j hij
    change (e i).val.card - 1 ≤ (e j).val.card - 1
    exact Nat.sub_le_sub_right (he hij) 1
  · intro i
    have hi := hstep i
    dsimp only at hi ⊢
    rw [hi.2.2.2.1]
    exact isPLThreeHandleAttachment_derivedNeighborhoodCell K _ hK
      (geometricFacePrefix_le K e he i.val) (e i).property hi.1 hi.2.2.1 hi.2.1 (k i)
      (hk i).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem boundaryComplex_space_eq_of_isPLBall_of_subset {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall n K.space) (hL : IsPLBall n L.space)
    (hsub : (boundaryComplex n K).space ⊆ (boundaryComplex n L).space) :
    (boundaryComplex n K).space = (boundaryComplex n L).space := by
  cases n with
  | zero =>
    have hempty (A : Geometry.SimplicialComplex ℝ E) : (boundaryComplex 0 A).space = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ := (boundaryComplex 0 A).mem_space_iff.mp hx
      have := Finset.card_pos.mpr (A.nonempty_of_mem_faces ht)
      omega
    rw [hempty K, hempty L]
  | succ n =>
    have hBK := isPLSphere_boundaryComplex_space_of_isPLBall K hK
    have hBL := isPLSphere_boundaryComplex_space_of_isPLBall L hL
    cases n with
    | zero =>
      obtain ⟨a, b, hab, hAB⟩ := isPLSphere_zero_iff.mp hBK
      obtain ⟨c, d, -, hCD⟩ := isPLSphere_zero_iff.mp hBL
      rw [hAB, hCD] at hsub ⊢
      have ha := hsub (mem_insert a {b})
      have hb := hsub (mem_insert_of_mem a (mem_singleton b))
      simp only [mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact pair_comm _ _
      · exact (hab rfl).elim
    | succ n => exact eq_of_subset_of_isPLSphere hBK hBL hsub

open Classical in
private theorem not_mem_boundaryComplex_unionComplex_of_boundary_mem_nhdsWithin {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hU : IsCombinatorialManifoldWithBoundary (n + 1) (unionComplex K L h))
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) L).space)
    {x : E} (hxL : {x} ∈ (boundaryComplex (n + 1) L).faces)
    (hnhds : K.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x) :
    x ∉ (boundaryComplex (n + 1) (unionComplex K L h)).space := by
  classical
  let I := restrict K L.space
  let KL := SimplicialComplex.geometricLink K {x}
  let LL := SimplicialComplex.geometricLink L {x}
  let _ : Finite KL.faces :=
    (Set.toFinite K.faces |>.subset (geometricLink_faces_subset K {x})).to_subtype
  let _ : Finite LL.faces :=
    (Set.toFinite L.faces |>.subset (geometricLink_faces_subset L {x})).to_subtype
  let _ : Finite (unionComplex K L h).faces :=
    (unionComplex_faces_finite K L h (Set.toFinite K.faces) (Set.toFinite L.faces)).to_subtype
  have hIKU : K.faces ⊆ (unionComplex K L h).faces := fun _ hs => Or.inl hs
  have hILU : L.faces ⊆ (unionComplex K L h).faces := fun _ hs => Or.inr hs
  have hIspace : I.space = K.space ∩ L.space :=
    restrict_space_eq_inter_of_faces_subset (unionComplex K L h) K L hIKU hILU
  have hIfaces {s : Finset E} : s ∈ I.faces ↔ s ∈ K.faces ∧ s ∈ L.faces :=
    mem_restrict_faces_iff_of_faces_subset (unionComplex K L h) K L hIKU hILU
  have hxLb : x ∈ (boundaryComplex (n + 1) L).space :=
    (boundaryComplex (n + 1) L).subset_space hxL (Finset.mem_singleton_self x)
  have hxK : x ∈ K.space := mem_of_mem_nhdsWithin hxLb hnhds
  have hKface : {x} ∈ K.faces := by
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
    have hxLface := boundaryComplex_faces_subset (n + 1) L hxL
    have hxinter := h s hs {x} hxLface ⟨hxs, by simp⟩
    have hxmem : x ∈ s := by
      by_contra hn
      have he : (s : Set E) ∩ (({x} : Finset E) : Set E) = ∅ := by simp [hn]
      rw [he, convexHull_empty] at hxinter
      exact hxinter
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hxmem) (Finset.singleton_nonempty x)
  have hIx : {x} ∈ I.faces := hIfaces.mpr
    ⟨hKface, boundaryComplex_faces_subset (n + 1) L hxL⟩
  have hface (A : Geometry.SimplicialComplex ℝ E)
      (hIA : I.faces ⊆ A.faces)
      (hi : I.space ⊆ (boundaryComplex (n + 1) A).space) :
      I.faces ⊆ (boundaryComplex (n + 1) A).faces := by
    intro s hs
    have hp := centroid_mem_openSimplex_of_mem_faces A s (hIA hs)
    exact mem_faces_of_mem_openSimplex_of_mem_space
      (boundaryComplex_faces_subset (n + 1) A) (hIA hs) hp
      (hi (I.convexHull_subset_space hs (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hp)))
  have hIKface : I.faces ⊆ (boundaryComplex (n + 1) K).faces :=
    hface K (fun _ hs => (hIfaces.mp hs).1) (by rw [hIspace]; exact hIK)
  have hILface : I.faces ⊆ (boundaryComplex (n + 1) L).faces :=
    hface L (fun _ hs => (hIfaces.mp hs).2) (by rw [hIspace]; exact hIL)
  have hKball : IsPLBall n KL.space := by
    simpa [KL] using ((hK.mem_boundaryComplex_faces_iff K).mp (hIKface hIx)).2.2
  have hLball : IsPLBall n LL.space := by
    simpa [LL] using ((hL.mem_boundaryComplex_faces_iff L).mp hxL).2.2
  have hlinkCompat : ∀ s ∈ KL.faces, ∀ t ∈ LL.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact h s (geometricLink_faces_subset K {x} hs) t (geometricLink_faces_subset L {x} ht)
  have hinter : KL.space ∩ LL.space = (SimplicialComplex.geometricLink I {x}).space := by
    rw [geometricLink_restrict_space_of_faces_subset (unionComplex K L h) K L hIKU hILU]
    exact (restrict_space_eq_inter_of_faces_subset
      (SimplicialComplex.geometricLink (unionComplex K L h) {x}) KL LL
      (fun _ hs => ⟨hs.1, hs.2.1, Or.inl hs.2.2⟩)
      (fun _ hs => ⟨hs.1, hs.2.1, Or.inr hs.2.2⟩)).symm
  have hlinkSub (A : Geometry.SimplicialComplex ℝ E)
      (hIA : I.faces ⊆ (boundaryComplex (n + 1) A).faces) :
      (SimplicialComplex.geometricLink I {x}).space ⊆
        (boundaryComplex n (SimplicialComplex.geometricLink A {x})).space := by
    rw [← geometricLink_boundaryComplex]
    exact space_mono_of_faces_subset fun _ hs => ⟨hs.1, hs.2.1, hIA hs.2.2⟩
  have hILnhds : I.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x := by
    rw [hIspace]
    exact Filter.inter_mem hnhds
      (Filter.mem_of_superset self_mem_nhdsWithin (boundaryComplex_space_subset (n + 1) L))
  have hlinkEq := geometricLink_eq_of_space_mem_nhdsWithin hILface hILnhds
  have hmeetL : KL.space ∩ LL.space = (boundaryComplex n LL).space := by
    rw [hinter, hlinkEq, geometricLink_boundaryComplex]
  have hboundSub : (boundaryComplex n LL).space ⊆ (boundaryComplex n KL).space := by
    rw [← hmeetL, hinter]
    exact hlinkSub K hIKface
  have hmeetK : KL.space ∩ LL.space = (boundaryComplex n KL).space :=
    hmeetL.trans (boundaryComplex_space_eq_of_isPLBall_of_subset LL KL hLball hKball hboundSub)
  have hS : IsPLSphere n (SimplicialComplex.geometricLink (unionComplex K L h) {x}).space := by
    have heq : SimplicialComplex.geometricLink (unionComplex K L h) {x} =
        unionComplex KL LL hlinkCompat := by
      ext s
      simp only [mem_geometricLink_faces_iff, mem_unionComplex_faces_iff, KL, LL]
      tauto
    rw [heq, unionComplex_space]
    exact isPLSphere_union_of_isPLBall KL LL hKball hLball hmeetK hmeetL
  intro hxU
  have hball := (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
    (unionComplex K L h) (unionComplex K L h) hU (IsSubdivision.refl _)
    (show {x} ∈ (unionComplex K L h).faces from Or.inl hKface)).mpr hxU
  exact hball.not_isPLSphere hS

open Classical in
theorem not_mem_boundaryComplex_of_boundary_mem_nhdsWithin {n : ℕ}
    (K L N : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N)
    (hNspace : N.space = K.space ∪ L.space)
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) L).space)
    {x : E} (hxL : x ∈ (boundaryComplex (n + 1) L).space)
    (hnhds : K.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x) :
    x ∉ (boundaryComplex (n + 1) N).space := by
  classical
  have hKN : K.space ⊆ N.space := hNspace.symm ▸ subset_union_left
  have hLN : L.space ⊆ N.space := hNspace.symm ▸ subset_union_right
  have hxN := hLN (boundaryComplex_space_subset (n + 1) L hxL)
  obtain ⟨T₀, hT₀, hT₀fin, hxT₀⟩ := exists_isSubdivision_singleton_mem N hxN
  let _ : Finite T₀.faces := hT₀fin.to_subtype
  obtain ⟨T₁, hT₁, hT₁fin, hT₁K⟩ := exists_isSubdivision_restrict_isSubdivision T₀ K
    (hT₀.space_eq.symm ▸ hKN)
  let _ : Finite T₁.faces := hT₁fin.to_subtype
  obtain ⟨T₂, hT₂, hT₂fin, hT₂L⟩ := exists_isSubdivision_restrict_isSubdivision T₁ L
    ((hT₁.trans hT₀).space_eq.symm ▸ hLN)
  let _ : Finite T₂.faces := hT₂fin.to_subtype
  let A := restrict T₂ K.space
  let B := restrict T₂ L.space
  let _ : Finite A.faces := (restrict_faces_finite T₂ K.space).to_subtype
  let _ : Finite B.faces := (restrict_faces_finite T₂ L.space).to_subtype
  have hA : IsSubdivision A K := by
    have ha := (hT₂.restrict (restrict T₁ K.space) (restrict_faces_subset T₁ K.space)).trans hT₁K
    rwa [hT₁K.space_eq] at ha
  have hB : IsSubdivision B L := hT₂L
  have hAm := hK.of_isSubdivision hA
  have hBm := hL.of_isSubdivision hB
  have hcompat : ∀ s ∈ A.faces, ∀ t ∈ B.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) :=
    fun _ hs _ ht => T₂.inter_subset_convexHull hs.1 ht.1
  let U := unionComplex A B hcompat
  let _ : Finite U.faces :=
    (unionComplex_faces_finite A B hcompat (Set.toFinite A.faces) (Set.toFinite B.faces)).to_subtype
  have hUspace : U.space = N.space := by
    rw [unionComplex_space, hA.space_eq, hB.space_eq, hNspace]
  have hid : IsPLHomeomorphOn (id : E → E) N.space U.space := by
    rw [hUspace]
    exact (isPolyhedron_space N).isPLHomeomorphOn_id
  have hUm := hN.of_isPLHomeomorphOn hid
  have hUbd : (boundaryComplex (n + 1) U).space = (boundaryComplex (n + 1) N).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn N U hN hid
  have hAbd := boundaryComplex_space_of_isSubdivision K A hK hA
  have hBbd := boundaryComplex_space_of_isSubdivision L B hL hB
  have hxB : {x} ∈ B.faces :=
    ⟨hT₂.singleton_mem (hT₁.singleton_mem hxT₀), by
      simpa using boundaryComplex_space_subset (n + 1) L hxL⟩
  have hxBdB : {x} ∈ (boundaryComplex (n + 1) B).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset (n + 1) B) hxB
      (mem_openSimplex_singleton x) (hBbd.symm ▸ hxL)
  rw [← hUbd]
  exact not_mem_boundaryComplex_unionComplex_of_boundary_mem_nhdsWithin A B hcompat hAm hBm
    hUm (by rwa [hA.space_eq, hB.space_eq, hAbd])
    (by rwa [hA.space_eq, hB.space_eq, hBbd]) hxBdB
    (by rwa [hA.space_eq, hBbd])

open Classical in
theorem boundaryComplex_space_of_relative_gluing {n : ℕ}
    (K L N : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N)
    (hNspace : N.space = K.space ∪ L.space) {B F : Set E}
    (hB : K.space ∩ L.space = B)
    (hBK : B ⊆ (boundaryComplex (n + 1) K).space)
    (hBL : (boundaryComplex (n + 1) L).space = B ∪ F)
    (hF : IsClosed F) (hFdense : F ⊆ closure (F \ B)) :
    (boundaryComplex (n + 1) N).space =
      ((boundaryComplex (n + 1) K).space \ (B \ F)) ∪ F := by
  classical
  let _ : Finite (boundaryComplex (n + 1) N).faces :=
    (boundaryComplex_faces_finite (n + 1) N).to_subtype
  have hKN : K.space ⊆ N.space := hNspace.symm ▸ subset_union_left
  have hLN : L.space ⊆ N.space := hNspace.symm ▸ subset_union_right
  have hBbdL : B ⊆ (boundaryComplex (n + 1) L).space := hBL.symm ▸ subset_union_left
  have hFbdL : F ⊆ (boundaryComplex (n + 1) L).space := hBL.symm ▸ subset_union_right
  have hFsubL := hFbdL.trans (boundaryComplex_space_subset (n + 1) L)
  have hoff (A D : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite D.faces]
      (hA : IsCombinatorialManifoldWithBoundary (n + 1) A)
      (hAN : A.space ⊆ N.space) (hunion : N.space = A.space ∪ D.space)
      {x : E} (hxA : x ∈ A.space) (hxD : x ∉ D.space) :
      x ∈ (boundaryComplex (n + 1) A).space ↔ x ∈ (boundaryComplex (n + 1) N).space := by
    apply mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N A hN hA hAN hxA
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isPolyhedron_space D).isClosed.isOpen_compl.mem_nhds hxD)]
      with y hyN hyD
    exact (hunion ▸ hyN).resolve_right hyD
  have hFbdN : F ⊆ (boundaryComplex (n + 1) N).space := by
    apply hFdense.trans
    apply closure_minimal
    · rintro x ⟨hxF, hxB⟩
      have hxK : x ∉ K.space := fun hx => hxB (hB ▸ ⟨hx, hFsubL hxF⟩)
      exact (hoff L K hL hLN (by rw [hNspace, union_comm]) (hFsubL hxF) hxK).mp (hFbdL hxF)
    · exact (isPolyhedron_space (boundaryComplex (n + 1) N)).isClosed
  have hcancel : Disjoint (B \ F) (boundaryComplex (n + 1) N).space := by
    rw [disjoint_left]
    rintro x ⟨hxB, hxF⟩
    apply not_mem_boundaryComplex_of_boundary_mem_nhdsWithin K L N hK hL hN hNspace
      (hB.subset.trans hBK) (hB.subset.trans hBbdL) (hBbdL hxB)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hF.isOpen_compl.mem_nhds hxF)] with y hyL hyF
    have hyB := (hBL ▸ hyL).resolve_right hyF
    exact (hB.symm ▸ hyB).1
  ext x
  constructor
  · intro hx
    have hxN := boundaryComplex_space_subset (n + 1) N hx
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · have hxB : x ∉ B := fun h => disjoint_left.mp hcancel ⟨h, hxF⟩ hx
      have hxL : x ∉ L.space := by
        intro hxL
        have hxK : x ∉ K.space := fun hxK => hxB (hB ▸ ⟨hxK, hxL⟩)
        have hxBdL := (hoff L K hL hLN (by rw [hNspace, union_comm]) hxL hxK).mpr hx
        exact hxB ((hBL ▸ hxBdL).resolve_right hxF)
      have hxK : x ∈ K.space := (hNspace ▸ hxN).resolve_right hxL
      exact Or.inl ⟨(hoff K L hK hKN hNspace hxK hxL).mpr hx, fun h => hxB h.1⟩
  · rintro (⟨hxK, hxBF⟩ | hxF)
    · by_cases hxF : x ∈ F
      · exact hFbdN hxF
      · have hxL : x ∉ L.space := fun hxL => hxBF
          ⟨hB ▸ ⟨boundaryComplex_space_subset (n + 1) K hxK, hxL⟩, hxF⟩
        exact (hoff K L hK hKN hNspace
          (boundaryComplex_space_subset (n + 1) K hxK) hxL).mp hxK
    · exact hFbdN hxF

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLCellAttachmentWith.boundaryComplex_space {n : ℕ}
    {P B V : Set F} {K N : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N) {C : Set E} {g : F → E}
    (hatt : IsPLCellAttachmentWith (n + 1) P B K C N.space g)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces] (hQspace : Q.space = P)
    (hQboundary : (boundaryComplex (n + 1) Q).space = B ∪ V)
    (hV : IsClosed V) (hVdense : V ⊆ closure (V \ B)) :
    (boundaryComplex (n + 1) N).space =
      ((boundaryComplex (n + 1) K).space \ g '' (B \ V)) ∪ g '' V := by
  classical
  obtain ⟨hP, hBP, hg, hgB, φ, -, hφg, hφbd, e, helow, hecell⟩ := hatt
  have hNspace : N.space = K.space ∪ C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨q, hq⟩ := Quot.exists_rep (e.symm ⟨x, hx⟩)
      have hqe : e (Quot.mk (adjunctionRel Subtype.val φ) q) = ⟨x, hx⟩ := by
        rw [hq, e.apply_symm_apply]
      cases q with
      | inl z =>
        have heq : (e (adjunctionCell Subtype.val φ z) : E) = x := congrArg Subtype.val hqe
        exact Or.inr (heq ▸ hecell z ▸ hg.bijOn.mapsTo z.property)
      | inr z =>
        have heq : (e (adjunctionLower φ z) : E) = x := congrArg Subtype.val hqe
        exact Or.inl (heq ▸ helow z ▸ z.property)
    · rintro x (hx | hx)
      · have hxN := (e (adjunctionLower φ ⟨x, hx⟩)).property
        rwa [helow ⟨x, hx⟩] at hxN
      · obtain ⟨z, hz, rfl⟩ := hg.bijOn.surjOn hx
        have hzN := (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property
        rwa [hecell ⟨z, hz⟩] at hzN
  have hBboundary : g '' B ⊆ (boundaryComplex (n + 1) K).space := by
    rintro x ⟨z, hz, rfl⟩
    have hh := hφbd ⟨⟨z, hBP hz⟩, hz⟩
    rwa [hφg ⟨⟨z, hBP hz⟩, hz⟩] at hh
  have hCball : IsPLBall (n + 1) C := hP.of_isPLHomeomorphOn hg
  obtain ⟨L, hLfin, hLspace⟩ := hCball.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hLball : IsPLBall (n + 1) L.space := hLspace.symm ▸ hCball
  have hQball : IsPLBall (n + 1) Q.space := hQspace.symm ▸ hP
  have hgQL : IsPLHomeomorphOn g Q.space L.space := by rwa [hQspace, hLspace]
  have hLboundary : (boundaryComplex (n + 1) L).space = g '' B ∪ g '' V := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn Q L hQball.isCombinatorialManifoldWithBoundary
      hgQL, hQboundary, image_union]
  have hVP : V ⊆ P := by
    rw [← hQspace]
    exact (hQboundary.symm ▸ subset_union_right).trans (boundaryComplex_space_subset (n + 1) Q)
  have himageDiff (X Y : Set F) (hX : X ⊆ P) (hY : Y ⊆ P) :
      g '' (X \ Y) = g '' X \ g '' Y := by
    rw [(hg.bijOn.injOn.mono hX).image_sdiff, hg.bijOn.injOn.image_inter hX hY]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hVclosed : IsClosed (g '' V) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset hV hVP).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hVP)).isClosed
  have hVimageDense : g '' V ⊆ closure (g '' V \ g '' B) := by
    rw [← himageDiff V B hVP hBP,
      ← hg.image_closure hP.isPolyhedron.isCompact (sdiff_subset.trans hVP)]
    exact image_mono hVdense
  rw [himageDiff B V hBP hVP]
  exact boundaryComplex_space_of_relative_gluing K L N hK
    hLball.isCombinatorialManifoldWithBoundary hN (by rwa [hLspace])
    (by rw [hLspace, inter_comm]; exact hgB.image_eq.symm) hBboundary
    hLboundary hVclosed hVimageDense

end General

private theorem isClosed_stdSimplexBoundary (n : ℕ) : IsClosed (stdSimplexBoundary n) := by
  have hc : IsClosed (⋃ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | x i = 0}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  convert (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (n + 1))).isClosed.inter hc using 1
  ext x
  simp [stdSimplexBoundary]

open Classical in
private theorem boundaryComplex_space_stdSimplex_prism
    [d : DecidableEq ((Fin 3 → ℝ) × ℝ)]
    (Q : Geometry.SimplicialComplex ℝ ((Fin 3 → ℝ) × ℝ)) [Finite Q.faces]
    (hQspace : Q.space = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :
    (boundaryComplex 3 Q).space =
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪
        stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
  classical
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  obtain ⟨D, hDfin, hDspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_stdSimplex 2
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hDbd : (boundaryComplex 2 D).space = stdSimplexBoundary 2 := by
    simpa only [image_id] using (hid.image_stdSimplexBoundary_eq_boundaryComplex D hDspace).symm
  have hQ : Q.space = D.space ×ˢ Icc (0 : ℝ) 1 := by rwa [hDspace]
  rw [boundaryComplex_space_prism D hDball (by norm_num : (0 : ℝ) < 1) Q hQ,
    hDspace, hDbd]

private theorem stdSimplex_prism_ends_sdiff_side :
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) \
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    refine ⟨⟨hx, fun hJ => hn ⟨hJ, ?_⟩⟩, ht⟩
    rcases ht with rfl | rfl <;> norm_num
  · rintro ⟨⟨hx, hn⟩, ht⟩
    exact ⟨⟨hx, ht⟩, fun h => hn h.1⟩

private theorem stdSimplex_prism_side_sdiff_ends :
    (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) \
        (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) =
      stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    have ht0 : t ≠ 0 := fun h => hn ⟨hx.1, Or.inl h⟩
    have ht1 : t ≠ 1 := fun h => hn ⟨hx.1, Or.inr h⟩
    exact ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  · rintro ⟨hx, ht⟩
    refine ⟨⟨hx, ht.1.le, ht.2.le⟩, ?_⟩
    rintro ⟨-, ht0 | ht1⟩
    · exact ht.1.ne ht0.symm
    · exact ht.2.ne ht1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_one [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N'.space g) :
    (boundaryComplex 3 N').space =
      ((boundaryComplex 3 L).space \
          g '' ((Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ))) ∪
        g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hclosed : IsClosed (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    (isClosed_stdSimplexBoundary 2).prod isClosed_Icc
  have hdense : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ⊆
      closure ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) \
        (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))) := by
    rw [stdSimplex_prism_side_sdiff_ends, closure_prod_eq,
      (isClosed_stdSimplexBoundary 2).closure_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have h := hatt.boundaryComplex_space hL hN' Q hQspace
    (boundaryComplex_space_stdSimplex_prism Q hQspace) hclosed hdense
  rwa [stdSimplex_prism_ends_sdiff_side] at h

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_two [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N'.space g) :
    (boundaryComplex 3 N').space =
      ((boundaryComplex 3 L).space \ g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) ∪
        g '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) := by
  classical
  let _ : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hZclosed : IsClosed ({0, 1} : Set ℝ) :=
    (Set.Finite.insert 0 (finite_singleton 1)).isClosed
  have hclosed : IsClosed (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) :=
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).isClosed.prod hZclosed
  have hdense : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ⊆
      closure ((Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) \
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
    have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
    have hcl : closure (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) =
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
      simpa only [image_id] using hid.closure_sdiff_image_stdSimplexBoundary
    rw [stdSimplex_prism_ends_sdiff_side, closure_prod_eq, hcl, hZclosed.closure_eq]
  have hQbd : (boundaryComplex 3 Q).space =
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∪
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) := by
    rw [boundaryComplex_space_stdSimplex_prism Q hQspace, union_comm]
  have h := hatt.boundaryComplex_space hL hN' Q hQspace hQbd hclosed hdense
  rwa [stdSimplex_prism_side_sdiff_ends] at h

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_three [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 4 → ℝ) → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C
      N'.space g) :
    (boundaryComplex 3 N').space = (boundaryComplex 3 L).space \ g '' stdSimplexBoundary 3 := by
  classical
  let _ : DecidableEq (Fin 4 → ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hid := (isPLBall_stdSimplex 3).isPolyhedron.isPLHomeomorphOn_id
  have hQbd : (boundaryComplex 3 Q).space = stdSimplexBoundary 3 ∪ ∅ := by
    simpa only [image_id, union_empty] using
      (hid.image_stdSimplexBoundary_eq_boundaryComplex Q hQspace).symm
  have h := hatt.boundaryComplex_space hL hN' Q hQspace hQbd isClosed_empty (empty_subset _)
  simpa only [sdiff_empty, image_empty, union_empty] using h

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex (geometricFacePrefix)

universe u

def PLSmoothingCompact (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ C' : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C'
      IsManifold (𝓡 n) ∞ X

def PLSmoothingModelCompact (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N),
      IsManifold (𝓡 n) ∞ N ∧ Nonempty (X ≃ₜ N)

theorem plSmoothingCompact_of_plSmoothingModelCompact {n : ℕ}
    (h : PLSmoothingModelCompact.{u} n) : PLSmoothingCompact.{u} n := by
  intro X _ _ _ _ C hC
  obtain ⟨N, _, _, hN, ⟨e⟩⟩ := h C hC
  exact ⟨DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace e,
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 n) (n := ∞) e⟩

theorem exists_isManifold_of_plApproximation_of_plSmoothingCompact {n : ℕ} {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (hA : PLApproximation.{u} n) (hB : PLSmoothingCompact.{u} n) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C
      IsManifold (𝓡 n) ∞ X := by
  have hsc : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin n)) (M := X)
  obtain ⟨C, hC⟩ := exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation (X := X) hA
  exact hB C hC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section SphereRecognition

open DifferentialGeometry.Geometry.Boundary.Manifold

theorem nonempty_diffeomorph_sphere_of_homeomorph_sphere
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (h : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := by
  let _ := (inferInstance : CompactSpace S)
  exact h.nonempty_diffeomorph_sphere

theorem exists_isSmoothEmbedding_sphere_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ d ∧ range d = range ψ := by
  obtain ⟨W, -, hWc, hWimg, ⟨h⟩⟩ := exists_opens_boundaryManifold_homeomorph_sphere ψ hψ hψbd
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  let _ : IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.isManifold (I := 𝓡∂ 3)
  obtain ⟨D⟩ := nonempty_diffeomorph_sphere_of_homeomorph_sphere (S := W) h
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine ⟨fun x => ((D x : BoundaryManifold (𝓡∂ 3) M) : M),
    isSmoothEmbedding_coe_of_diffeomorph_boundary_opens W D, ?_⟩
  rw [← hWimg]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨D x, (D x).2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨D.symm ⟨q, hq⟩, ?_⟩
    change (((D (D.symm ⟨q, hq⟩)) : BoundaryManifold (𝓡∂ 3) M) : M) = q
    rw [D.apply_symm_apply]

end SphereRecognition

theorem isSmoothHandleStage_of_attachment
    {P B R Fr : Set F} (hRB : R ⊆ B) (hBR : B \ R ⊆ Fr) (hFrP : Fr ⊆ P) (hBP : B ⊆ P)
    {L : Geometry.SimplicialComplex ℝ E} {C N' : Set E} {g : F → E}
    (hg : IsPLHomeomorphOn g P C) (hgB : IsPLHomeomorphOn g B (C ∩ L.space))
    {S T : Set E} (hSL : S ⊆ L.space) (hT : T = (S \ g '' R) ∪ g '' Fr)
    (φ : {z : P | z.val ∈ B} → L.space) (hφg : ∀ z, (φ z : E) = g z.val.val)
    (e : AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) φ ≃ₜ N')
    (helow : ∀ x, (e (adjunctionLower φ x) : E) = x)
    (hecell : ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : L.space ≃ₜ M) (hbd : h '' (Subtype.val ⁻¹' S) = (𝓡∂ 3).boundary M)
    (θ : M ≃ₜ M) (hθ : θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M)
    (ψ : {z : P | z.val ∈ B} → M) (hψ : ∀ z, ψ z = θ (h (φ z)))
    (hstage : DifferentialGeometry.Topology.Handle.IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
        adjunctionCell Subtype.val ψ '' {z : P | z.val ∈ Fr})) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage N' (Subtype.val ⁻¹' T) := by
  have hgim : g '' B = C ∩ L.space := hgB.bijOn.image_eq
  have hmemB : ∀ w ∈ P, g w ∈ L.space → w ∈ B := by
    intro w hw hwL
    have hw' : g w ∈ g '' B := by
      rw [hgim]
      exact ⟨hg.bijOn.mapsTo hw, hwL⟩
    obtain ⟨b, hb, hbw⟩ := hw'
    rwa [← hg.bijOn.injOn (hBP hb) hw hbw]
  have hθmem : ∀ {x}, x ∈ (𝓡∂ 3).boundary M → θ x ∈ (𝓡∂ 3).boundary M := by
    intro x hx
    rw [← hθ]
    exact ⟨x, hx, rfl⟩
  have hθmem' : ∀ {x}, θ x ∈ (𝓡∂ 3).boundary M → x ∈ (𝓡∂ 3).boundary M := by
    intro x hx
    rw [← hθ] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← θ.injective hyx]
  have hS : ∀ x : L.space, x.val ∈ S ↔ h x ∈ (𝓡∂ 3).boundary M := by
    intro x
    rw [← hbd]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x', hx', hxx⟩
      rwa [← h.injective hxx]
  let adjH := adjunctionHomeomorph (Subtype.val : {z : P | z.val ∈ B} → P) φ
    (Subtype.val : {z : P | z.val ∈ B} → P) ψ (Equiv.refl _) (Homeomorph.refl P) (h.trans θ)
    (fun _ => rfl) (fun u => (hψ u).symm)
  let E' : N' ≃ₜ AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) ψ := e.symm.trans adjH
  have hE'lower : ∀ x, E' (e (adjunctionLower φ x)) = adjunctionLower ψ (θ (h x)) := by
    intro x
    change adjH (e.symm (e (adjunctionLower φ x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hE'cell : ∀ z,
      E' (e (adjunctionCell Subtype.val φ z)) = adjunctionCell Subtype.val ψ z := by
    intro z
    change adjH (e.symm (e (adjunctionCell Subtype.val φ z))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have key : adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
      adjunctionCell Subtype.val ψ '' {z | z.val ∈ Fr} = E' '' (Subtype.val ⁻¹' T) := by
    apply Subset.antisymm
    · rintro p (⟨m, ⟨hm, hmR⟩, rfl⟩ | ⟨z, hz, rfl⟩)
      · have hθhx : θ (h (h.symm (θ.symm m))) = m := by simp
        refine ⟨e (adjunctionLower φ (h.symm (θ.symm m))), ?_, ?_⟩
        · change (e (adjunctionLower φ (h.symm (θ.symm m)))).val ∈ T
          rw [helow, hT]
          refine Or.inl ⟨?_, ?_⟩
          · exact (hS _).mpr (hθmem' (by rw [hθhx]; exact hm))
          · rintro ⟨r, hr, hrx⟩
            apply hmR
            refine ⟨⟨⟨r, hBP (hRB hr)⟩, hRB hr⟩, hr, ?_⟩
            have hφu : φ ⟨⟨r, hBP (hRB hr)⟩, hRB hr⟩ = h.symm (θ.symm m) := by
              apply Subtype.ext
              rw [hφg]
              exact hrx
            rw [hψ, hφu, hθhx]
        · rw [hE'lower, hθhx]
      · refine ⟨e (adjunctionCell Subtype.val φ z), ?_, hE'cell z⟩
        change (e (adjunctionCell Subtype.val φ z)).val ∈ T
        rw [hecell, hT]
        exact Or.inr ⟨z.val, hz, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hq : ∀ q : AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) φ,
          (e q).val ∈ T →
          E' (e q) ∈ adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
            adjunctionCell Subtype.val ψ '' {z | z.val ∈ Fr} := by
        intro q hqT
        induction q using Quot.ind with
        | mk s =>
          cases s with
          | inl z =>
            change (e (adjunctionCell Subtype.val φ z)).val ∈ T at hqT
            change E' (e (adjunctionCell Subtype.val φ z)) ∈ _
            rw [hE'cell]
            rw [hecell, hT] at hqT
            refine Or.inr ⟨z, ?_, rfl⟩
            change z.val ∈ Fr
            rcases hqT with ⟨hzS, hzR⟩ | ⟨w, hw, hwz⟩
            · have hzB : z.val ∈ B := hmemB z.val z.property (hSL hzS)
              exact hBR ⟨hzB, fun hr => hzR ⟨z.val, hr, rfl⟩⟩
            · have hwz' : w = z.val := hg.bijOn.injOn (hFrP hw) z.property hwz
              rw [← hwz']
              exact hw
          | inr x =>
            change (e (adjunctionLower φ x)).val ∈ T at hqT
            change E' (e (adjunctionLower φ x)) ∈ _
            rw [hE'lower]
            rw [helow, hT] at hqT
            rcases hqT with ⟨hxS, hxR⟩ | ⟨w, hw, hwx⟩
            · refine Or.inl ⟨θ (h x), ⟨hθmem ((hS x).mp hxS), ?_⟩, rfl⟩
              rintro ⟨u, hu, hux⟩
              rw [hψ] at hux
              exact hxR ⟨u.val.val, hu,
                (hφg u).symm.trans (congrArg Subtype.val (h.injective (θ.injective hux)))⟩
            · have hwB : w ∈ B := hmemB w (hFrP hw) (by rw [hwx]; exact x.property)
              have hφu : φ ⟨⟨w, hBP hwB⟩, hwB⟩ = x := by
                apply Subtype.ext
                rw [hφg]
                exact hwx
              refine Or.inr ⟨(⟨⟨w, hBP hwB⟩, hwB⟩ : {z : P | z.val ∈ B}).val, hw, ?_⟩
              rw [adjunction_coherence, hψ, hφu]
      have hq' := hq (e.symm y) (by rw [Homeomorph.apply_symm_apply]; exact hy)
      rwa [Homeomorph.apply_symm_apply] at hq'
  have hfinal := hstage.transport E'.symm
  have hUU : E'.symm '' (E' '' (Subtype.val ⁻¹' T)) = Subtype.val ⁻¹' T :=
    E'.toEquiv.symm_image_image _
  rw [key, hUU] at hfinal
  exact hfinal

open Classical in
theorem isSmoothHandleStage_step [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} (k : Fin 4)
    (hatt : IsPLThreeHandleAttachment k L C N'.space)
    (hstage : DifferentialGeometry.Topology.Handle.IsSmoothHandleStage L.space (Subtype.val ⁻¹' (boundaryComplex 3 L).space)) :
    DifferentialGeometry.Topology.Handle.IsSmoothHandleStage N'.space (Subtype.val ⁻¹' (boundaryComplex 3 N').space) := by
  obtain ⟨M, iT, iC, hM, hT2, hc, h, hbd⟩ := hstage
  have hrefl : (Homeomorph.refl M) '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hSL : (boundaryComplex 3 L).space ⊆ L.space := boundaryComplex_space_subset 3 L
  fin_cases k
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_zero hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, -, hφg, -, e, helow, hecell⟩ := hg
    refine isSmoothHandleStage_of_attachment (R := ∅) (Fr := stdSimplexBoundary 3) Subset.rfl
      (fun _ hx => absurd hx.1 (Set.notMem_empty _)) (fun _ hx => hx.1) hBP hgP hgB hSL ?_ φ
      hφg e helow hecell h hbd (Homeomorph.refl M) hrefl (fun z => h (φ z)) (fun _ => rfl) ?_
    · rw [hT, Set.image_empty, Set.sdiff_empty]
    · have hR : (fun z => h (φ z)) '' {z | z.val.val ∈ (∅ : Set (Fin 4 → ℝ))} = ∅ := by
        ext p
        simp
      rw [hR, Set.sdiff_empty]
      exact isSmoothHandleStage_adjunction_zero _
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_one hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨θ, hθ, f, hf, hfbd, hdisj, hrange⟩ :=
      exists_homeomorph_smooth_disks_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hψ : IsClosedEmbedding (fun z => θ (h (φ z))) := θ.isClosedEmbedding.comp hψ₀
    have hrange' : range (fun z => θ (h (φ z))) = ⋃ j, f j '' Metric.closedBall 0 1 := by
      rw [← hrange, ← Set.range_comp']
    refine isSmoothHandleStage_of_attachment
      (R := (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ))
      (Fr := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (Set.prod_mono Set.sdiff_subset Subset.rfl) ?_ (Set.prod_mono (fun _ hx => hx.1) Subset.rfl)
      hBP hgP hgB hSL hT φ hφg e helow hecell h hbd θ hθ (fun z => θ (h (φ z))) (fun _ => rfl)
      (isSmoothHandleStage_adjunction_one _ hψ f hf hfbd hdisj hrange')
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hnot⟩
    refine ⟨?_, ?_⟩
    · by_contra hxb
      exact hnot ⟨⟨hx, hxb⟩, ht⟩
    · rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_two hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨θ, hθ, f, hf, hfbd, hrange⟩ :=
      exists_homeomorph_smooth_annulus_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hψ : IsClosedEmbedding (fun z => θ (h (φ z))) := θ.isClosedEmbedding.comp hψ₀
    have hrange' : range (fun z => θ (h (φ z))) = f '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [← hrange, ← Set.range_comp']
    refine isSmoothHandleStage_of_attachment
      (R := stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
      (Fr := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))
      (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self) ?_ ?_
      hBP hgP hgB hSL hT φ hφg e helow hecell h hbd θ hθ (fun z => θ (h (φ z))) (fun _ => rfl)
      (isSmoothHandleStage_adjunction_two _ hψ f hf hfbd hrange')
    · rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hnot⟩
      refine ⟨hx.1, ?_⟩
      by_contra htn
      apply hnot
      refine ⟨hx, ?_⟩
      have h0 : t ≠ 0 := fun h0 => htn (Or.inl h0)
      have h1 : t ≠ 1 := fun h1 => htn (Or.inr h1)
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨hx, ?_⟩
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C N'.space
      at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_three hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨d, hd, hrange⟩ := exists_isSmoothEmbedding_sphere_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hdbd : range d ⊆ (𝓡∂ 3).boundary M := by
      rw [hrange]
      exact hψ₀bd
    refine isSmoothHandleStage_of_attachment (R := stdSimplexBoundary 3) (Fr := ∅) Subset.rfl
      (fun _ hx => (hx.2 hx.1).elim) (Set.empty_subset _) hBP hgP hgB hSL ?_ φ hφg e helow
      hecell h hbd (Homeomorph.refl M) hrefl (fun z => h (φ z)) (fun _ => rfl) ?_
    · rw [hT, Set.image_empty, Set.union_empty]
    · have hR : (fun z => h (φ z)) '' {z | z.val.val ∈ stdSimplexBoundary 3} =
          range (fun z => h (φ z)) := by
        rw [← Set.image_univ]
        congr 1
        exact Set.eq_univ_of_forall fun z => z.property
      have hFr : adjunctionCell Subtype.val (fun z => h (φ z)) ''
          {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ (∅ : Set (Fin 4 → ℝ))} = ∅ := by
        ext p
        simp
      rw [hR, hFr, Set.union_empty]
      exact isSmoothHandleStage_adjunction_three _ hψ₀ d hd hdbd hrange

open Classical in
theorem exists_boundarylessManifold_of_isCombinatorialManifold_three [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M),
      IsManifold (𝓡∂ 3) ∞ M ∧ BoundarylessManifold (𝓡∂ 3) M ∧ Nonempty (K.space ≃ₜ M) := by
  obtain ⟨m, e, he, k, -, -, hzero, hlast, -, hman, hstep⟩ :=
    exists_pl_three_handle_filtration K hK
  let N : ℕ → Geometry.SimplicialComplex ℝ E :=
    fun i => derivedNeighborhood K (geometricFacePrefix K e he i)
  have hzero' : (N 0).space = ∅ := hzero
  have hlast' : (N m).space = K.space := hlast
  have hman' : ∀ i, IsCombinatorialManifoldWithBoundary 3 (N i) := hman
  have hstep' : ∀ i : Fin m, IsPLThreeHandleAttachment (k i) (N i.val)
      (derivedNeighborhoodCell K (e i).val).space (N (i.val + 1)).space := hstep
  have hfin : ∀ i, Finite (N i).faces := fun i => (derivedNeighborhood_faces_finite _ _).to_subtype
  have hind : ∀ i, i ≤ m →
      DifferentialGeometry.Topology.Handle.IsSmoothHandleStage (N i).space (Subtype.val ⁻¹' (boundaryComplex 3 (N i)).space) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : IsEmpty (N 0).space := ⟨fun x => Set.notMem_empty x.val (hzero' ▸ x.property)⟩
      exact DifferentialGeometry.Topology.Handle.isSmoothHandleStage_of_isEmpty _ _
    | succ i ih =>
      intro hi
      have := hfin i
      have := hfin (i + 1)
      exact isSmoothHandleStage_step (hman' i) (hman' (i + 1)) (k ⟨i, hi⟩) (hstep' ⟨i, hi⟩)
        (ih (Nat.le_of_succ_le hi))
  obtain ⟨M, iT, iC, hM, -, -, h, hbd⟩ := hind m le_rfl
  have := hfin m
  have hbdempty : (boundaryComplex 3 (N m)).space = ∅ := by
    have h1 : (boundaryComplex 3 (N m)).space = id '' (boundaryComplex 3 K).space :=
      boundaryComplex_space_of_isPLHomeomorphOn (n := 2) K (N m)
        hK.isCombinatorialManifoldWithBoundary (f := id)
        (by rw [hlast']; exact (isPolyhedron_space K).isPLHomeomorphOn_id)
    have h2 : (boundaryComplex 3 K).faces = ∅ := hK.boundaryComplex_faces_eq_empty K
    rw [h1, Set.image_id, Geometry.SimplicialComplex.space, h2]
    simp
  have hbdM : (𝓡∂ 3).boundary M = ∅ := by
    rw [← hbd, hbdempty, Set.preimage_empty, Set.image_empty]
  exact ⟨M, iT, iC, hM, ModelWithCorners.Boundaryless.of_boundary_eq_empty hbdM,
    ⟨(Homeomorph.setCongr hlast'.symm).trans h⟩⟩

theorem plSmoothingModelCompact_three : PLSmoothingModelCompact.{u} 3 := by
  intro X _ _ _ _ C hC
  let _ := C
  by_cases hX : Nonempty X
  · obtain ⟨T, hT⟩ := plManifoldTriangulation 3 C hC
    have : Finite T.complex.faces := T.finite_faces
    obtain ⟨M, iT, iC, hM, hbl, ⟨h⟩⟩ :=
      exists_boundarylessManifold_of_isCombinatorialManifold_three T.complex hT
    let iC' : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
      DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞ (M := M)
    have hM' : IsManifold (𝓡 3) ∞ M :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞ (M := M)
    refine ⟨ULift.{u} M, inferInstance,
      DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
        (Homeomorph.ulift : ULift.{u} M ≃ₜ M),
      DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 3) (n := ∞) _,
      ⟨?_⟩⟩
    have e₀ : T.complex.space ≃ₜ X := T.toPieceIn.homeomorph.trans (Homeomorph.Set.univ X)
    exact e₀.symm.trans (h.trans Homeomorph.ulift.symm)
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨X, inferInstance, C, IsManifold.empty _, ⟨Homeomorph.refl X⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
