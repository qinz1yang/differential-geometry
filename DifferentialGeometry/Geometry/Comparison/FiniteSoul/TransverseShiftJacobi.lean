module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftGauss
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftRegularity
public import DifferentialGeometry.Analysis.Calculus.Derivative
public import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnet
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.TransverseSpeedKernel
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Monoid.WithTop
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {r : ℕ∞}
  (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))

theorem contMDiffAt_transverseShift (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {z : ℝ × ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) z.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I r (transverseShift g p ξ) z := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent r
      (fun z : ℝ × ℝ => (⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M)) z :=
    ContMDiffAt.comp (x := z) (f := Prod.fst) hV (contDiff_fst.contMDiff.contMDiffAt)
  have hin : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) r
      (fun z : ℝ × ℝ => ((⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M), z.2)) z :=
    h1.prodMk (contDiff_snd.contMDiff.contMDiffAt)
  have hfl := ((g.contMDiffOn_geodesicFlow hr).contMDiffAt
    ((g.isOpen_geodesicFlowDomain hr).mem_nhds (hmem _))).comp z hin
  exact (Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp z hfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem mfderiv_apply_eq_slice {F : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F z) :
    (@Eq E (mfderiv 𝓘(ℝ, ℝ × ℝ) I F z ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (s, z.2)) z.1 1)) ∧
    (@Eq E (mfderiv 𝓘(ℝ, ℝ × ℝ) I F z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (z.1, s)) z.2 1)) := by
  rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hF ⊢
  constructor
  · have h := mfderiv_prod_eq_add_apply (𝕜 := ℝ) (M := ℝ) (M' := ℝ) (M'' := M)
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (f := F) (p := z) hF
      (v := ((1 : TangentSpace 𝓘(ℝ, ℝ) z.1), (0 : TangentSpace 𝓘(ℝ, ℝ) z.2)))
    have hB : ((mfderiv% (fun z_1 : ℝ => F (z.1, z_1)) z.2)
        (((1 : TangentSpace 𝓘(ℝ, ℝ) z.1),
          (0 : TangentSpace 𝓘(ℝ, ℝ) z.2)) :
            TangentSpace ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) z).2) = 0 := by
      change ((mfderiv% (fun z_1 : ℝ => F (z.1, z_1)) z.2)
        (0 : TangentSpace 𝓘(ℝ, ℝ) z.2)) = 0
      exact map_zero _
    rw [hB, add_zero] at h
    simp only [TangentSpace] at h
    exact h
  · have h := mfderiv_prod_eq_add_apply (𝕜 := ℝ) (M := ℝ) (M' := ℝ) (M'' := M)
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (f := F) (p := z) hF
      (v := ((0 : TangentSpace 𝓘(ℝ, ℝ) z.1), (1 : TangentSpace 𝓘(ℝ, ℝ) z.2)))
    have hA : ((mfderiv% (fun z_1 : ℝ => F (z_1, z.2)) z.1)
        (((0 : TangentSpace 𝓘(ℝ, ℝ) z.1),
          (1 : TangentSpace 𝓘(ℝ, ℝ) z.2)) :
            TangentSpace ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) z).1) = 0 := by
      change ((mfderiv% (fun z_1 : ℝ => F (z_1, z.2)) z.1)
        (0 : TangentSpace 𝓘(ℝ, ℝ) z.1)) = 0
      exact map_zero _
    rw [hA, zero_add] at h
    simp only [TangentSpace] at h
    exact h

theorem mfderiv_transverseShift_snd (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) (ξ : ℝ → E) (z : ℝ × ℝ) :
    @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (z.1, s)) z.2 1)
      (g.geodesicFlow (⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M) z.2).snd := by
  have hm := (g.hasMFDerivAt_geodesicFlow_proj hr
    (p := (⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M)) (t := z.2)
    (by rw [hdom]; exact mem_univ _)).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (fun s => (g.geodesicFlow
    (⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M) s).proj) z.2 1 = _
  rw [hm]
  change ((1 : ℝ →L[ℝ] ℝ) 1) • (g.geodesicFlow
    (⟨(g.geodesicFlow p z.1).proj, ξ z.1⟩ : TangentBundle I M) z.2).snd = _
  rw [one_apply_eq_self, one_smul]

omit [FiniteDimensional ℝ E] in
private theorem quadratic_of_orthonormal_snd (B : E →L[ℝ] E →L[ℝ] ℝ) {v₁ v₂ : E}
    (h12 : B v₁ v₂ = 0) (h21 : B v₂ v₁ = 0) (h22 : B v₂ v₂ = 1) (a c : ℝ) :
    B (a • v₁ + c • v₂) (a • v₁ + c • v₂) = a ^ 2 * B v₁ v₁ + c ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h12, h21, h22]
  ring

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (bE : Module.Basis (Fin 2) ℝ F)

def finTwoCoords : F →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap ((bE.coord 0).prod (bE.coord 1))

theorem finTwoCoords_apply (y : F) : finTwoCoords bE y = (bE.repr y 0, bE.repr y 1) := rfl

theorem finTwoCoords_basis_zero : finTwoCoords bE (bE 0) = ((1 : ℝ), (0 : ℝ)) := by
  rw [finTwoCoords_apply, bE.repr_self]; simp

theorem finTwoCoords_basis_one : finTwoCoords bE (bE 1) = ((0 : ℝ), (1 : ℝ)) := by
  rw [finTwoCoords_apply, bE.repr_self]; simp

theorem finTwoCoords_smul_add (t h : ℝ) : finTwoCoords bE (t • bE 0 + h • bE 1) = (t, h) := by
  rw [map_add, map_smul, map_smul, finTwoCoords_basis_zero, finTwoCoords_basis_one]
  simp

omit [FiniteDimensional ℝ F] in
theorem finTwoCoords_repr (y : F) : bE.repr y 0 • bE 0 + bE.repr y 1 • bE 1 = y := by
  have h := bE.sum_repr y
  rw [Fin.sum_univ_two] at h
  exact h

end Coordinates

def shiftChart {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (p : TangentBundle I M)
    (ξ : ℝ → E) (bE : Module.Basis (Fin 2) ℝ E) (y : E) : M :=
  transverseShift g p ξ (finTwoCoords bE y)

def shiftCoeff {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (p : TangentBundle I M)
    (ξ : ℝ → E) (bE : Module.Basis (Fin 2) ℝ E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (by exact g.inner (shiftChart g p ξ bE y) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp (E' := E) (F' := E)
    (E'' := E) (F'' := E) (by exact mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y : E →L[ℝ] E)
    (by exact mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y : E →L[ℝ] E)

variable (bE : Module.Basis (Fin 2) ℝ E)

theorem contMDiffOn_shiftChart (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ}
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t) :
    ContMDiffOn 𝓘(ℝ, E) I r (shiftChart g p ξ bE) (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
  fun y hy => ((contMDiffAt_transverseShift g hr hdom p (hV _ hy.1)).comp y
    ((finTwoCoords bE).contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt

theorem contDiffOn_shiftCoeff (hr : 3 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t) :
    ContDiffOn ℝ 2 (shiftCoeff g p ξ bE) (finTwoCoords bE ⁻¹' (J ×ˢ univ)) := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have h3r : ((3 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 :=
    calc (2 : ℕ∞ω) ≤ ((3 : ℕ∞) : ℕ∞ω) := by norm_num
      _ ≤ (r : ℕ∞ω) := h3r
      _ ≤ (r : ℕ∞ω) + 1 := le_self_add
  have h3 : ContMDiffOn 𝓘(ℝ, E) I 3 (shiftChart g p ξ bE) (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
    (contMDiffOn_shiftChart g bE hr1 hdom p hV).of_le (by
      calc (3 : ℕ∞ω) = ((3 : ℕ∞) : ℕ∞ω) := by norm_num
        _ ≤ (r : ℕ∞ω) := h3r)
  exact g.contDiffOn_pullback_inner (r := 2) (s := 3) hn (by norm_num)
    ((hJ.prod isOpen_univ).preimage (finTwoCoords bE).continuous) h3

theorem mfderiv_shiftChart (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ}
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    {y : E} (hy : y ∈ finTwoCoords bE ⁻¹' (J ×ˢ univ)) :
    @Eq E (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 0))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, (finTwoCoords bE y).2))
        (finTwoCoords bE y).1 1) ∧
    @Eq E (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 1))
      (g.geodesicFlow (⟨(g.geodesicFlow p (finTwoCoords bE y).1).proj,
        ξ (finTwoCoords bE y).1⟩ : TangentBundle I M) (finTwoCoords bE y).2).snd := by
  have hαd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (transverseShift g p ξ) (finTwoCoords bE y) :=
    (contMDiffAt_transverseShift g hr hdom p (hV _ hy.1)).mdifferentiableAt
      (by exact_mod_cast (zero_lt_one.trans_le hr).ne')
  have hder : ∀ v : E, @Eq E (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (transverseShift g p ξ) (finTwoCoords bE y) (finTwoCoords bE v)) := by
    intro v
    have hL := ((finTwoCoords bE).hasFDerivAt (x := y)).hasMFDerivAt
    have hc := hαd.hasMFDerivAt.comp y hL
    change mfderiv 𝓘(ℝ, E) I (transverseShift g p ξ ∘ finTwoCoords bE) y v = _
    rw [hc.mfderiv]
    rfl
  refine ⟨(hder (bE 0)).trans ?_, (hder (bE 1)).trans ?_⟩
  · rw [finTwoCoords_basis_zero]
    exact (mfderiv_apply_eq_slice hαd).1
  · rw [finTwoCoords_basis_one]
    exact (mfderiv_apply_eq_slice hαd).2.trans
      (mfderiv_transverseShift_snd g hr hdom p ξ (finTwoCoords bE y))

theorem shiftCoeff_structure (hr : 2 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hunit : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {y : E} (hy : y ∈ finTwoCoords bE ⁻¹' (J ×ˢ univ)) :
    shiftCoeff g p ξ bE y (bE 0) (bE 0) = transverseSpeedSq g p ξ (finTwoCoords bE y) ∧
    shiftCoeff g p ξ bE y (bE 0) (bE 1) = 0 ∧ shiftCoeff g p ξ bE y (bE 1) (bE 1) = 1 := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  obtain ⟨hdt, hdh⟩ := mfderiv_shiftChart g bE hr1 hdom p hV hy
  refine ⟨?_, ?_, ?_⟩
  · change g.inner (shiftChart g p ξ bE y) (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 0))
      (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 0)) = _
    rw [hdt]
    rfl
  · change g.inner (shiftChart g p ξ bE y) (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 0))
      (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 1)) = 0
    rw [hdt, hdh]
    exact (g.symm _ _ _).trans (inner_transverseShift_gauss g hr hdom p (hV _ hy.1)
      (eventually_of_mem (hJ.mem_nhds hy.1) hunit) (hperp _ hy.1) (finTwoCoords bE y).2)
  · change g.inner (shiftChart g p ξ bE y) (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 1))
      (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) y (bE 1)) = 1
    rw [hdh]
    exact (g.inner_geodesicFlow_eq hr1 _ _ (hmem _)).trans (hunit _ hy.1)

theorem shiftCoeff_pos (hr : 2 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hunit : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {y : E} (hy : y ∈ finTwoCoords bE ⁻¹' (J ×ˢ univ))
    (hG : 0 < transverseSpeedSq g p ξ (finTwoCoords bE y)) (v : E) (hv : v ≠ 0) :
    0 < shiftCoeff g p ξ bE y v v := by
  obtain ⟨h11, h12, h22⟩ := shiftCoeff_structure g bE hr hdom p hJ hV hunit hperp hy
  have h21 : shiftCoeff g p ξ bE y (bE 1) (bE 0) = 0 := (g.symm _ _ _).trans h12
  obtain ⟨a, c, hv'⟩ : ∃ a c : ℝ, v = a • bE 0 + c • bE 1 := ⟨_, _, (finTwoCoords_repr bE v).symm⟩
  rw [hv', quadratic_of_orthonormal_snd _ h12 h21 h22, h11]
  by_cases ha : a = 0
  · have hc : c ≠ 0 := by
      intro hc
      apply hv
      rw [hv', ha, hc, zero_smul, zero_smul, add_zero]
    rw [ha]
    positivity
  · have : 0 < a ^ 2 * transverseSpeedSq g p ξ (finTwoCoords bE y) :=
      mul_pos (lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))) hG
    positivity

theorem coefficientSectional_shiftCoeff (hr : 3 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hunit : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {t₀ h₀ : ℝ} (ht₀ : t₀ ∈ J) (hG : 0 < transverseSpeedSq g p ξ (t₀, h₀)) :
    DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional (shiftCoeff g p ξ bE)
        (t₀ • bE 0 + h₀ • bE 1) (bE 0) (bE 1) =
      g.sectionalCurvature (transverseShift g p ξ (t₀, h₀))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, h₀)) t₀ 1)
        (g.geodesicFlow (⟨(g.geodesicFlow p t₀).proj, ξ t₀⟩ : TangentBundle I M) h₀).snd := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have h3r : ((3 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 :=
    calc (2 : ℕ∞ω) ≤ ((3 : ℕ∞) : ℕ∞ω) := by norm_num
      _ ≤ (r : ℕ∞ω) := h3r
      _ ≤ (r : ℕ∞ω) + 1 := le_self_add
  have hLy₀ := finTwoCoords_smul_add bE t₀ h₀
  have hU₀ : IsOpen (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
    (hJ.prod isOpen_univ).preimage (finTwoCoords bE).continuous
  have hy₀ : t₀ • bE 0 + h₀ • bE 1 ∈ finTwoCoords bE ⁻¹' (J ×ˢ univ) := by
    change finTwoCoords bE (t₀ • bE 0 + h₀ • bE 1) ∈ J ×ˢ univ
    rw [hLy₀]; exact ⟨ht₀, mem_univ _⟩
  have hc := contMDiffOn_shiftChart g bE hr1 hdom p hV
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1) :=
    ((hc _ hy₀).contMDiffAt (hU₀.mem_nhds hy₀)).mdifferentiableAt
      (by exact_mod_cast (zero_lt_one.trans_le hr1).ne')
  have hGy : 0 < transverseSpeedSq g p ξ (finTwoCoords bE (t₀ • bE 0 + h₀ • bE 1)) := by
    rw [hLy₀]; exact hG
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have h := shiftCoeff_pos g bE hr2 hdom p hJ hV hunit hperp hy₀ hGy v hne
    change 0 < g.inner _ (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1) v)
      (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1) v) at h
    rw [hv, map_zero] at h
    exact lt_irrefl _ h
  have hinv' : (mfderiv 𝓘(ℝ, E) I (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1)).IsInvertible := by
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext v; rfl⟩
  have hinv : (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) I (t₀ • bE 0 + h₀ • bE 1)
      (shiftChart g p ξ bE)) (extChartAt 𝓘(ℝ, E) (t₀ • bE 0 + h₀ • bE 1)
        (t₀ • bE 0 + h₀ • bE 1))).IsInvertible := by
    rwa [hmd.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ] at hinv'
  have h3 : ContMDiffOn 𝓘(ℝ, E) I 3 (shiftChart g p ξ bE) (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
    hc.of_le (by
      calc (3 : ℕ∞ω) = ((3 : ℕ∞) : ℕ∞ω) := by norm_num
        _ ≤ (r : ℕ∞ω) := h3r)
  obtain ⟨Φ, hy₀Φ, -, heqΦ⟩ :=
    DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.exists_partialDiffeomorph_of_contMDiffOn (n := 3)
      (by norm_num) (by simp) hU₀ hy₀ h3 hinv
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 3 (shiftChart g p ξ bE) (t₀ • bE 0 + h₀ • bE 1) :=
    ⟨Φ, hy₀Φ, heqΦ⟩
  have hsec := g.sectionalCurvature_comp_eq_coefficientSectional hn le_rfl hloc (bE 0) (bE 1)
  obtain ⟨hdt, hdh⟩ := mfderiv_shiftChart g bE hr1 hdom p hV hy₀
  rw [hLy₀] at hdt hdh
  have hKc : ∀ (x x' : M) (a a' c c' : E), x = x' → a = a' → c = c' →
      g.sectionalCurvature x a c = g.sectionalCurvature x' a' c' := by
    rintro x x' a a' c c' rfl rfl rfl
    rfl
  refine hsec.symm.trans (hKc _ _ _ _ _ _ ?_ hdt hdh)
  change transverseShift g p ξ (finTwoCoords bE (t₀ • bE 0 + h₀ • bE 1)) = _
  rw [hLy₀]

private theorem transverseShift_jacobi_of_basis (hr : 3 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (bE : Module.Basis (Fin 2) ℝ E) (hdom : g.geodesicFlowDomain = univ) (p : TangentBundle I M)
    {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hunit : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    Continuous (fun h => transverseSpeedSq g p ξ (t₀, h)) ∧
    ∀ h₀, 0 < transverseSpeedSq g p ξ (t₀, h₀) →
      HasDerivAt (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h)))
        (deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))) h₀) h₀ ∧
      HasDerivAt (deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))))
        (-(g.sectionalCurvature (transverseShift g p ξ (t₀, h₀))
            (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, h₀)) t₀ 1)
            (g.geodesicFlow (⟨(g.geodesicFlow p t₀).proj, ξ t₀⟩ : TangentBundle I M) h₀).snd *
          Real.sqrt (transverseSpeedSq g p ξ (t₀, h₀)))) h₀ := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hU₀ : IsOpen (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
    (hJ.prod isOpen_univ).preimage (finTwoCoords bE).continuous
  have hline : ∀ h : ℝ, t₀ • bE 0 + h • bE 1 ∈ finTwoCoords bE ⁻¹' (J ×ˢ univ) := fun h => by
    change finTwoCoords bE (t₀ • bE 0 + h • bE 1) ∈ J ×ˢ univ
    rw [finTwoCoords_smul_add]; exact ⟨ht₀, mem_univ _⟩
  have hbc := contDiffOn_shiftCoeff g bE hr hdom p hJ hV
  have hGline : ∀ h : ℝ, transverseSpeedSq g p ξ (t₀, h) =
      shiftCoeff g p ξ bE (t₀ • bE 0 + h • bE 1) (bE 0) (bE 0) := fun h => by
    rw [(shiftCoeff_structure g bE hr2 hdom p hJ hV hunit hperp (hline h)).1,
      finTwoCoords_smul_add]
  have hb11c : ContinuousOn (fun y => shiftCoeff g p ξ bE y (bE 0) (bE 0))
      (finTwoCoords bE ⁻¹' (J ×ˢ univ)) :=
    (hbc.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hlinec : Continuous fun h : ℝ => t₀ • bE 0 + h • bE 1 :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine ⟨(hb11c.comp_continuous hlinec hline).congr fun h => (hGline h).symm, ?_⟩
  intro h₀ hG₀
  have hU₁ : IsOpen ((finTwoCoords bE ⁻¹' (J ×ˢ univ)) ∩
      (fun y => shiftCoeff g p ξ bE y (bE 0) (bE 0)) ⁻¹' Ioi 0) :=
    hb11c.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hy₀U₁ : t₀ • bE 0 + h₀ • bE 1 ∈ (finTwoCoords bE ⁻¹' (J ×ˢ univ)) ∩
      (fun y => shiftCoeff g p ξ bE y (bE 0) (bE 0)) ⁻¹' Ioi 0 :=
    ⟨hline h₀, by simp only [mem_preimage, mem_Ioi]; rw [← hGline]; exact hG₀⟩
  have hpos : ∀ y ∈ (finTwoCoords bE ⁻¹' (J ×ˢ univ)) ∩
      (fun y => shiftCoeff g p ξ bE y (bE 0) (bE 0)) ⁻¹' Ioi 0, ∀ v, v ≠ 0 →
        0 < shiftCoeff g p ξ bE y v v := by
    intro y hy v hv
    have hG : 0 < transverseSpeedSq g p ξ (finTwoCoords bE y) := by
      rw [← (shiftCoeff_structure g bE hr2 hdom p hJ hV hunit hperp hy.1).1]; exact hy.2
    exact shiftCoeff_pos g bE hr2 hdom p hJ hV hunit hperp hy.1 hG v hv
  have hli : LinearIndependent ℝ ![bE 0, bE 1] := by
    have heq : ![bE 0, bE 1] = ⇑bE := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact bE.linearIndependent
  obtain ⟨hφd, hφ''⟩ := DifferentialGeometry.Geometry.Curvature.Surface.hasDerivAt_deriv_sqrt_of_geodesicParallel
    hdim hU₁ (hbc.mono inter_subset_left) (fun y _ u v => g.symm _ _ _) hpos hli
    (fun y hy => (shiftCoeff_structure g bE hr2 hdom p hJ hV hunit hperp hy.1).2.1)
    (fun y hy => (shiftCoeff_structure g bE hr2 hdom p hJ hV hunit hperp hy.1).2.2) hy₀U₁
  have hφeq : (fun s : ℝ => Real.sqrt (shiftCoeff g p ξ bE (t₀ • bE 0 + h₀ • bE 1 + s • bE 1)
      (bE 0) (bE 0))) = fun s => Real.sqrt (transverseSpeedSq g p ξ (t₀, h₀ + s)) := by
    funext s
    have hpt : t₀ • bE 0 + h₀ • bE 1 + s • bE 1 = t₀ • bE 0 + (h₀ + s) • bE 1 := by
      rw [add_smul, add_assoc]
    rw [hpt, ← hGline]
  rw [hφeq] at hφd hφ''
  have hdφ : deriv (fun s : ℝ => Real.sqrt (transverseSpeedSq g p ξ (t₀, h₀ + s))) =
      fun s => deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))) (h₀ + s) := by
    funext s
    exact deriv_comp_const_add (f := fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h)))
      (a := h₀) (x := s)
  rw [hdφ] at hφ''
  have hj₁ := (HasDerivAt.of_comp_add
    (g := fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))) hφd.self_of_nhds)
  refine ⟨hj₁.differentiableAt.hasDerivAt, ?_⟩
  have hj₂ := HasDerivAt.of_comp_add
    (g := deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h)))) hφ''
  rw [coefficientSectional_shiftCoeff g bE hr hdom p hJ hV hunit hperp ht₀ hG₀, ← hGline] at hj₂
  exact hj₂

theorem transverseShift_jacobi (hr : 3 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (hdom : g.geodesicFlowDomain = univ) (p : TangentBundle I M)
    (hp : g.inner p.proj p.snd p.snd = 1) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hcont : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) J)
    (hunit : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    Continuous (fun h => transverseSpeedSq g p ξ (t₀, h)) ∧
    ∀ h₀, 0 < transverseSpeedSq g p ξ (t₀, h₀) →
      HasDerivAt (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h)))
        (deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))) h₀) h₀ ∧
      HasDerivAt (deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))))
        (-(g.sectionalCurvature (transverseShift g p ξ (t₀, h₀))
            (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, h₀)) t₀ 1)
            (g.geodesicFlow (⟨(g.geodesicFlow p t₀).proj, ξ t₀⟩ : TangentBundle I M) h₀).snd *
          Real.sqrt (transverseSpeedSq g p ξ (t₀, h₀)))) h₀ := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t := fun t ht =>
    contMDiffAt_unitNormal_dim_two g hr1 hdim p (fun t => by rw [hdom]; exact mem_univ _) hp hJ
      hcont hunit hperp ht
  let bE : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  exact transverseShift_jacobi_of_basis g hr hdim bE hdom p hJ hV hunit hperp ht₀

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem fderiv_chart_comp_slice {F : ℝ × ℝ → M} {z : ℝ × ℝ} {x₀ : M}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F z) (hz : F z ∈ (chartAt H x₀).source) :
    fderiv ℝ (fun w => extChartAt I x₀ (F w)) z ((1 : ℝ), (0 : ℝ)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (F z)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (s, z.2)) z.1 1) ∧
    fderiv ℝ (fun w => extChartAt I x₀ (F w)) z ((0 : ℝ), (1 : ℝ)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (F z)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (z.1, s)) z.2 1) := by
  have hslice := mfderiv_apply_eq_slice (I := I) hF
  have hcomp1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E)
      (fun w => extChartAt I x₀ (F w)) z ((1 : ℝ), (0 : ℝ)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (F z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I F z ((1 : ℝ), (0 : ℝ))) :=
    mfderiv_comp_apply z (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
      (f := F) (g := fun y => extChartAt I x₀ y)
      (mdifferentiableAt_extChartAt (I := I) hz) hF _
  have hcomp2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E)
      (fun w => extChartAt I x₀ (F w)) z ((0 : ℝ), (1 : ℝ)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (F z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I F z ((0 : ℝ), (1 : ℝ))) :=
    mfderiv_comp_apply z (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
      (f := F) (g := fun y => extChartAt I x₀ y)
      (mdifferentiableAt_extChartAt (I := I) hz) hF _
  constructor
  · have hf : fderiv ℝ (fun w => extChartAt I x₀ (F w)) z ((1 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun w => extChartAt I x₀ (F w)) z
          ((1 : ℝ), (0 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hf, hcomp1, hslice.1]
  · have hf : fderiv ℝ (fun w => extChartAt I x₀ (F w)) z ((0 : ℝ), (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun w => extChartAt I x₀ (F w)) z
          ((0 : ℝ), (1 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hf, hcomp2, hslice.2]

variable {r : ℕ∞}
  (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))

omit [T2Space M] in
theorem transverseShift_zero (hr : 1 ≤ r) (p : TangentBundle I M) (ξ : ℝ → E) :
    (fun s => transverseShift g p ξ (s, 0)) = fun s => (g.geodesicFlow p s).proj := by
  funext s
  simp only [transverseShift]
  rw [g.geodesicFlow_zero hr]

theorem transverseSpeedSq_zero (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) (hp : g.inner p.proj p.snd p.snd = 1) (ξ : ℝ → E) (t : ℝ) :
    transverseSpeedSq g p ξ (t, 0) = 1 := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  have hm := (g.hasMFDerivAt_geodesicFlow_proj hr (hmem (p, t))).mfderiv
  have hvel : @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s => (g.geodesicFlow p s).proj) t 1)
      (g.geodesicFlow p t).snd := by
    rw [hm]
    change ((1 : ℝ →L[ℝ] ℝ) 1) • (g.geodesicFlow p t).snd = (g.geodesicFlow p t).snd
    rw [one_apply_eq_self, one_smul]
  have hkey : ∀ (f₁ f₂ : ℝ → M), f₁ = f₂ → ∀ (x : M) (s : ℝ),
      g.inner x (mfderiv 𝓘(ℝ, ℝ) I f₁ s 1) (mfderiv 𝓘(ℝ, ℝ) I f₁ s 1) =
        g.inner x (mfderiv 𝓘(ℝ, ℝ) I f₂ s 1) (mfderiv 𝓘(ℝ, ℝ) I f₂ s 1) := by
    rintro f₁ f₂ rfl x s
    rfl
  have hkey2 : ∀ (x x' : M) (u v : E), x = x' → u = v → g.inner x u u = g.inner x' v v := by
    rintro x x' u v rfl rfl
    rfl
  have hpt : transverseShift g p ξ (t, 0) = (g.geodesicFlow p t).proj :=
    congrFun (transverseShift_zero g hr p ξ) t
  calc transverseSpeedSq g p ξ (t, 0)
      = g.inner (transverseShift g p ξ (t, 0))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => (g.geodesicFlow p s).proj) t 1)
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => (g.geodesicFlow p s).proj) t 1) :=
        hkey _ _ (transverseShift_zero g hr p ξ) _ t
    _ = g.inner (g.geodesicFlow p t).proj (g.geodesicFlow p t).snd (g.geodesicFlow p t).snd :=
        hkey2 _ _ _ _ hpt hvel
    _ = 1 := by rw [g.inner_geodesicFlow_eq hr p t (hmem _), hp]

theorem hasDerivAt_transverseSpeedSq_zero (hr : 2 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) {ξ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    HasDerivAt (fun h => transverseSpeedSq g p ξ (t₀, h)) 0 0 := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  let : DifferentialGeometry.ContinuousDualEquiv E :=
    IsCoercive.continuousDualEquivOfFiniteDimensional
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  have hpt : ∀ t, transverseShift g p ξ (t, 0) = (g.geodesicFlow p t).proj := fun t =>
    congrFun (transverseShift_zero g hr1 p ξ) t
  have hαc : ∀ z : ℝ × ℝ, z.1 ∈ J → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I r (transverseShift g p ξ) z :=
    fun z hz => contMDiffAt_transverseShift g hr1 hdom p (hV z.1 hz)
  have hαd : ∀ z : ℝ × ℝ, z.1 ∈ J → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (transverseShift g p ξ) z :=
    fun z hz => (hαc z hz).mdifferentiableAt (by exact_mod_cast (zero_lt_one.trans_le hr1).ne')
  set q := g.geodesicFlow p t₀ with hq
  set x₀ := q.proj with hx₀
  set Y : ℝ × ℝ → E := fun w => extChartAt I x₀ (transverseShift g p ξ w) with hYdef
  set B := g.chartInner x₀ with hBdef
  have hx₀src : transverseShift g p ξ (t₀, 0) ∈ (chartAt H x₀).source := by
    rw [hpt]; exact mem_chart_source H x₀
  have hYc : ContDiffAt ℝ 2 Y (t₀, 0) := by
    have h := (contMDiffAt_extChartAt' (I := I) (n := r) hx₀src).comp ((t₀, 0) : ℝ × ℝ)
      (hαc (t₀, 0) ht₀)
    exact (contMDiffAt_iff_contDiffAt.mp h).of_le (WithTop.coe_le_coe.mpr hr)
  have hγc : ContinuousAt (fun t => (g.geodesicFlow p t).proj) t₀ :=
    (g.hasMFDerivAt_geodesicFlow_proj hr1 (hmem _)).continuousAt
  have hS : ∀ᶠ t in 𝓝 t₀, t ∈ J ∧ (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source :=
    (show ∀ᶠ t in 𝓝 t₀, t ∈ J from hJ.mem_nhds ht₀).and (hγc.preimage_mem_nhds
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)))
  have hDc : ∀ (x x' : M) (u u' : E), x = x' → u = u' →
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x u = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x' u' := by
    rintro x x' u u' rfl rfl
    rfl
  have hvel : ∀ t, @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, 0)) t 1)
      (g.geodesicFlow p t).snd := by
    intro t
    rw [transverseShift_zero g hr1 p ξ, (g.hasMFDerivAt_geodesicFlow_proj hr1 (hmem _)).mfderiv]
    change ((1 : ℝ →L[ℝ] ℝ) 1) • (g.geodesicFlow p t).snd = (g.geodesicFlow p t).snd
    rw [one_apply_eq_self, one_smul]
  have heq : ∀ t, t ∈ J ∧ (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source →
      (Y (t, 0), fderiv ℝ Y (t, 0) ((1 : ℝ), (0 : ℝ))) =
        extChartAt I.tangent q (g.geodesicFlow p t) := by
    intro t ht
    have hsrc : transverseShift g p ξ (t, 0) ∈ (chartAt H x₀).source := by rw [hpt]; exact ht.2
    have hsl := (fderiv_chart_comp_slice (hαd (t, 0) ht.1) hsrc).1
    refine Prod.ext ?_ ?_
    · rw [TangentBundle.extChartAt_tangent_apply_fst q]
      simp only [hYdef]
      rw [hpt]
    · rw [TangentBundle.extChartAt_tangent_apply_snd q ht.2,
        TangentBundle.continuousLinearMapAt_trivializationAt ht.2]
      exact hsl.trans (hDc _ _ _ _ (hpt t) (hvel t))
  have hgeo : HasDerivAt (fun t => (Y (t, 0), fderiv ℝ Y (t, 0) ((1 : ℝ), (0 : ℝ))))
      (DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray.metricSpray B
        (Y (t₀, 0), fderiv ℝ Y (t₀, 0) ((1 : ℝ), (0 : ℝ)))) t₀ := by
    have h := g.hasDerivAt_geodesicFlow_chart hr1 (hmem (p, t₀)) q (mem_chart_source H x₀)
    rw [← heq t₀ hS.self_of_nhds] at h
    exact h.congr_of_eventuallyEq (hS.mono fun t ht => heq t ht)
  have hperp' : ∀ᶠ t in 𝓝 t₀, B (Y (t, 0)) (fderiv ℝ Y (t, 0) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ Y (t, 0) ((0 : ℝ), (1 : ℝ))) = 0 := by
    filter_upwards [hS] with t ht
    have hsrc : transverseShift g p ξ (t, 0) ∈ (chartAt H x₀).source := by rw [hpt]; exact ht.2
    obtain ⟨h1, h2⟩ := fderiv_chart_comp_slice (hαd (t, 0) ht.1) hsrc
    have hξ : @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ ((t, 0).1, s)) (t, 0).2 1)
        (ξ t) := by
      refine (mfderiv_transverseShift_snd g hr1 hdom p ξ (t, 0)).trans ?_
      change (g.geodesicFlow (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M) 0).snd = ξ t
      rw [g.geodesicFlow_zero hr1]
    rw [h1, h2, hDc _ _ _ _ (hpt t) (hvel t), hDc _ _ _ _ (hpt t) hξ]
    have hY0 : Y (t, 0) = extChartAt I x₀ (g.geodesicFlow p t).proj := by
      simp only [hYdef]; rw [hpt]
    rw [hY0]
    exact (g.inner_eq_chartInner ht.2 _ _).symm.trans ((g.symm _ _ _).trans (hperp t ht.1))
  have hy₀ : Y (t₀, 0) ∈ (extChartAt I x₀).target := by
    simp only [hYdef]; rw [hpt]; exact mem_extChartAt_target x₀
  have hB : DifferentiableAt ℝ B (Y (t₀, 0)) :=
    ((g.contDiffOn_chartInner x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy₀)).differentiableAt
      (by exact_mod_cast (zero_lt_one.trans_le hr1).ne')
  have hker := DifferentialGeometry.Geometry.Exponential.FiniteMetric.hasDerivAt_transverse_speed_chart hYc hgeo
    hperp' hB (g.isCoercive_chartInner x₀ hy₀) (fun v w => g.chartInner_symm x₀ _ v w)
  apply hker.congr_of_eventuallyEq
  have hαh : ContinuousAt (fun h : ℝ => transverseShift g p ξ (t₀, h)) 0 :=
    (hαc (t₀, 0) ht₀).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hαh.preimage_mem_nhds ((chartAt H x₀).open_source.mem_nhds hx₀src)] with h hh
  have h1 := (fderiv_chart_comp_slice (hαd (t₀, h) ht₀) hh).1
  change g.inner (transverseShift g p ξ (t₀, h))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, h)) t₀ 1)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => transverseShift g p ξ (s, h)) t₀ 1) = _
  rw [g.inner_eq_chartInner hh, ← h1]

theorem deriv_sqrt_transverseSpeedSq_zero (hr : 2 ≤ r) (hdom : g.geodesicFlowDomain = univ)
    (p : TangentBundle I M) (hp : g.inner p.proj p.snd p.snd = 1) {ξ : ℝ → E} {J : Set ℝ}
    (hJ : IsOpen J)
    (hV : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent r
      (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) t)
    (hperp : ∀ t ∈ J, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    Real.sqrt (transverseSpeedSq g p ξ (t₀, 0)) = 1 ∧
      deriv (fun h => Real.sqrt (transverseSpeedSq g p ξ (t₀, h))) 0 = 0 := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have h0 := transverseSpeedSq_zero g hr1 hdom p hp ξ t₀
  refine ⟨by rw [h0, Real.sqrt_one], ?_⟩
  have hd := (hasDerivAt_transverseSpeedSq_zero g hr hdom p hJ hV hperp ht₀).sqrt
    (by rw [h0]; norm_num)
  rw [hd.deriv]
  simp

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end
