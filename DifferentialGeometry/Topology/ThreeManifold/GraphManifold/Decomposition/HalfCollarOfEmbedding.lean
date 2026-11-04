module

public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Topology.Manifold.BoundaryImmersionOpenMap
public import DifferentialGeometry.Topology.Manifold.OpenImmersionPartialDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.LatticeIntervals
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Topology.HalfCollar

universe u

def iccLeftPartialDiffeomorph (a b : ℝ) [Fact (a < b)] :
    PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc a b) (EuclideanHalfSpace 1) ∞ where
  toPartialEquiv := (IccLeftChart a b).toPartialEquiv
  open_source := (IccLeftChart a b).open_source
  open_target := (IccLeftChart a b).open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (Set.mem_insert _ _))
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (Set.mem_insert _ _))

theorem range_carrierModel (k : CarrierModel) :
    range k.model = univ ∨ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 ∧
      range k.model = {w | 0 ≤ ℓ w} := by
  cases k with
  | closed => exact Or.inl (ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 3))
  | withBoundary =>
    refine Or.inr ⟨EuclideanSpace.proj 0, fun h => ?_, ?_⟩
    · have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        L (EuclideanSpace.single 0 1)) h
      simp at this
    · change range (𝓡∂ 3) = _
      rw [range_modelWithCornersEuclideanHalfSpace]
      rfl

theorem range_halfCollarModel :
    range (torusModel.prod (𝓡∂ 1)) =
      {v | 0 ≤ ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) v} := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  ext v
  simp [torusModel]

theorem halfCollar_of_boundary_embedding_general {E'' : Type u} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ E'' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N]
    (hdim : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ E'')
    (hJ : range J = univ ∨ ∃ ℓ₂ : E'' →L[ℝ] ℝ, ℓ₂ ≠ 0 ∧ range J = {w | 0 ≤ ℓ₂ w})
    (Φ : Torus × Icc (0 : ℝ) 1 → N)
    (hΦ : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) J ∞ Φ)
    (h0 : ∀ t, J.IsBoundaryPoint (Φ (t, iccEnd false))) :
    ∃ d : PartialDiffeomorph halfCollarModel J (Torus × EuclideanHalfSpace 1) N ∞,
      d.source = halfCollarSource ∧ d.target = Φ '' {p | (p.2 : ℝ) < 1 / 2} ∧
      ∀ (t : Torus) (s : EuclideanHalfSpace 1) (z : Icc (0 : ℝ) 1),
        s.val 0 < 1 → (z : ℝ) = s.val 0 / 2 → d (t, s) = Φ (t, z) := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  let R : Diffeomorph (torusModel.prod (𝓡∂ 1)) (torusModel.prod (𝓡∂ 1))
      (Torus × Icc (0 : ℝ) 2) (Torus × Icc (0 : ℝ) 1) ∞ :=
    (Diffeomorph.refl torusModel Torus ∞).prodCongr (affineIntervalDiffeomorph 0 2).symm
  have hR : ∀ p, ((R p).2 : ℝ) = (p.2 : ℝ) / 2 := fun p => by
    change (((affineIntervalDiffeomorph 0 2).symm p.2 : Icc (0 : ℝ) 1) : ℝ) = _
    rw [show (((affineIntervalDiffeomorph 0 2).symm p.2 : Icc (0 : ℝ) 1) : ℝ) =
      (p.2.1 - 0) / (2 - 0) from iccHomeoI_apply_coe 0 2 (Fact.out : (0 : ℝ) < 2) p.2]
    norm_num
  have hR1 : ∀ p, (R p).1 = p.1 := fun p => rfl
  let Ψ : Torus × Icc (0 : ℝ) 2 → N := Φ ∘ R
  have hΨ : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) J ∞ Ψ := hΦ.comp_diffeomorph R
  let S₀ : Set (Torus × Icc (0 : ℝ) 2) := {p | (p.2 : ℝ) < 1}
  have hS₀o : IsOpen S₀ := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hne : Nonempty (Torus × Icc (0 : ℝ) 2) := ⟨((1, 1), ⟨0, le_rfl, two_pos.le⟩)⟩
  have hI : ∃ ℓ₁ : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ, ℓ₁ ≠ 0 ∧
      range (torusModel.prod (𝓡∂ 1)) = {v | 0 ≤ ℓ₁ v} := by
    refine ⟨(EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
      fun h => ?_, range_halfCollarModel⟩
    have := congrArg (fun L : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ => L ((0, 0), EuclideanSpace.single 0 1)) h
    simp at this
  have hbd : ∀ y ∈ S₀, (torusModel.prod (𝓡∂ 1)).IsBoundaryPoint y →
      J.IsBoundaryPoint (Ψ y) := by
    rintro ⟨t, z⟩ hy hb
    have hmem : (t, z) ∈ (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 2) := hb
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hmem
    rcases hmem.2 with hz | hz
    · have hR0 : R (t, z) = (t, iccEnd false) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        rw [hR, hz]
        simp [iccEnd]
      change J.IsBoundaryPoint (Φ (R (t, z)))
      rw [hR0]
      exact h0 t
    · exfalso
      have h1 : (((t, z).2 : Icc (0 : ℝ) 2) : ℝ) < 1 := hy
      rw [Set.mem_singleton_iff.mp hz] at h1
      change (2 : ℝ) < 1 at h1
      linarith
  have hopen : ∀ y ∈ S₀, 𝓝 (Ψ y) ≤ Filter.map Ψ (𝓝 y) := fun y hy =>
    (hΨ.isImmersion.isImmersionAt y).nhds_le_map_of_halfSpace hdim hI
      hJ (hbd y hy)
  obtain ⟨d₀, hd₀s, hd₀t, hd₀f⟩ := exists_partialDiffeomorph_of_open_injOn_immersion
    (I := torusModel.prod (𝓡∂ 1)) (J := J) hS₀o
    (fun y _ => hΨ.isImmersion.isImmersionAt y) hopen hΨ.isEmbedding.injective.injOn
  let Lp := iccLeftPartialDiffeomorph 0 2
  let e₂ : PartialDiffeomorph halfCollarModel halfCollarModel (Torus × EuclideanHalfSpace 1)
      (Torus × Icc (0 : ℝ) 2) ∞ :=
    PartialDiffeomorph.prod (Diffeomorph.refl torusModel Torus ∞).toPartialDiffeomorph Lp.symm
  have hLs : ∀ s : EuclideanHalfSpace 1, ((Lp.symm s : Icc (0 : ℝ) 2) : ℝ) = min (s.val 0 + 0) 2 :=
    fun s => by
      have := IccLeftChart_symm_apply (0 : ℝ) 2 s
      exact congrArg (fun z : Icc (0 : ℝ) 2 => (z : ℝ)) this
  have hLt : ∀ s : EuclideanHalfSpace 1, s ∈ Lp.symm.source ↔ s.val 0 < 2 := fun s => by
    change s ∈ (IccLeftChart (0 : ℝ) 2).target ↔ _
    simp [IccLeftChart]
  have hR2 : ∀ (t : Torus) (s : EuclideanHalfSpace 1) (z : Icc (0 : ℝ) 1), s.val 0 < 1 →
      (z : ℝ) = s.val 0 / 2 → R (e₂ (t, s)) = (t, z) := fun t s z hs hz => by
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [hR]
    change ((Lp.symm s : Icc (0 : ℝ) 2) : ℝ) / 2 = _
    rw [hLs, hz, min_eq_left (by linarith)]
    ring
  have hmemT : ∀ w : Torus × Icc (0 : ℝ) 2, w ∈ S₀ → w ∈ e₂.target := fun w hw => by
    have h1 : (w.2 : ℝ) < 1 := hw
    have h2 : (w.2 : ℝ) < 2 := by linarith
    exact ⟨trivial, h2⟩
  refine ⟨e₂.trans d₀, ?_, ?_, ?_⟩
  · ext ⟨t, s⟩
    rw [PartialDiffeomorph.trans_source]
    change ((t, s) ∈ e₂.source ∧ e₂ (t, s) ∈ d₀.source) ↔ s.val 0 < 1
    rw [hd₀s]
    have he : (t, s) ∈ e₂.source ↔ s.val 0 < 2 := by
      change (t ∈ univ ∧ s ∈ Lp.symm.source) ↔ _
      rw [hLt]
      simp
    have hv : (((e₂ (t, s)).2 : Icc (0 : ℝ) 2) : ℝ) = min (s.val 0 + 0) 2 := hLs s
    change (t, s) ∈ e₂.source ∧ (((e₂ (t, s)).2 : Icc (0 : ℝ) 2) : ℝ) < 1 ↔ _
    rw [he, hv]
    constructor
    · rintro ⟨_, h⟩
      rcases min_lt_iff.mp h with h | h <;> linarith
    · intro h
      exact ⟨by linarith, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  · ext y
    change y ∈ d₀.target ∩ d₀.symm ⁻¹' e₂.target ↔ _
    have hy : y ∈ d₀.target ↔ y ∈ Ψ '' S₀ := by rw [hd₀t]
    constructor
    · rintro ⟨hy1, -⟩
      obtain ⟨p, hp, rfl⟩ := hy.mp hy1
      refine ⟨R p, ?_, rfl⟩
      change ((R p).2 : ℝ) < 1 / 2
      rw [hR]
      have : (p.2 : ℝ) < 1 := hp
      linarith
    · rintro ⟨q, hq, rfl⟩
      have hq' : ((q.2 : Icc (0 : ℝ) 1) : ℝ) < 1 / 2 := hq
      have hp : R.symm q ∈ S₀ := by
        have h1 := hR (R.symm q)
        rw [R.apply_symm_apply] at h1
        change ((R.symm q).2 : ℝ) < 1
        linarith
      have hmem : Φ q ∈ d₀.target := by
        rw [hd₀t]
        exact ⟨R.symm q, hp, by simp [Ψ]⟩
      refine ⟨hmem, ?_⟩
      apply hmemT
      rw [← hd₀s]
      exact d₀.map_target hmem
  · intro t s z hs hz
    change d₀ (e₂ (t, s)) = Φ (t, z)
    rw [congrFun hd₀f (e₂ (t, s))]
    change Φ (R (e₂ (t, s))) = _
    rw [hR2 t s z hs hz]

theorem halfCollar_of_boundary_embedding (W : CompactCarrier.{u})
    (Φ : Torus × Icc (0 : ℝ) 1 → W.Carrier)
    (hΦ : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ)
    (h0 : ∀ t, W.model.IsBoundaryPoint (Φ (t, iccEnd false))) :
    ∃ d : PartialDiffeomorph halfCollarModel W.model (Torus × EuclideanHalfSpace 1) W.Carrier ∞,
      d.source = halfCollarSource ∧ d.target = Φ '' {p | (p.2 : ℝ) < 1 / 2} ∧
      ∀ (t : Torus) (s : EuclideanHalfSpace 1) (z : Icc (0 : ℝ) 1),
        s.val 0 < 1 → (z : ℝ) = s.val 0 / 2 → d (t, s) = Φ (t, z) :=
  halfCollar_of_boundary_embedding_general (J := W.model) (by simp [Module.finrank_prod])
    (range_carrierModel W.kind) Φ hΦ h0

end DifferentialGeometry.Topology.HalfCollar
