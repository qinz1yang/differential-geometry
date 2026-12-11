module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.SlabMatching
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

structure MatchedSlab
    (P : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞) where
  map : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞
  source : univ ×ˢ Icc (0 : ℝ) 1 ⊆ map.source
  image : map '' (univ ×ˢ Icc (0 : ℝ) 1) = P '' (univ ×ˢ Icc (0 : ℝ) 1)
  upperParam : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  upper : ∀ z, map (z, 1) = P (upperParam z, 1)

private theorem MatchedSlab.exists_next
    {P Q : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞}
    (S : MatchedSlab P) (η : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hQ : univ ×ˢ Icc (0 : ℝ) 1 ⊆ Q.source)
    (hseam : ∀ z, Q (z, 0) = P (η z, 1))
    (hmeet : P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ Q '' (univ ×ˢ Icc (0 : ℝ) 1) =
      P '' (univ ×ˢ ({1} : Set ℝ))) :
    ∃ T : MatchedSlab Q,
      ∃ V : Set ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ), IsOpen V ∧ univ ×ˢ ({0} : Set ℝ) ⊆ V ∧
        ∀ z ∈ V, T.map z = S.map (z.1, z.2 + 1) := by
  let μ := S.upperParam.trans η.symm
  let D := μ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let Q' := D.toPartialDiffeomorph.trans Q
  have hD (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) : D z = (μ z.1, z.2) := rfl
  have hband : D '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_univ _, hx.2⟩
    · intro hz
      refine ⟨(μ.symm z.1, z.2), ⟨mem_univ _, hz.2⟩, ?_⟩
      exact Prod.ext (μ.apply_symm_apply _) rfl
  have hQ'source : univ ×ˢ Icc (0 : ℝ) 1 ⊆ Q'.source := by
    intro z hz
    refine ⟨mem_univ _, hQ ?_⟩
    exact ⟨mem_univ _, hz.2⟩
  have hQ'image : Q' '' (univ ×ˢ Icc (0 : ℝ) 1) = Q '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      Q' '' (univ ×ˢ Icc (0 : ℝ) 1) =
          Q '' (D '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
        rw [image_image]
        rfl
      _ = _ := by rw [hband]
  have hQ'zero (z) : Q' (z, 0) = S.map (z, 1) := by
    change Q (η.symm (S.upperParam z), 0) = S.map (z, 1)
    rw [hseam]
    exact (congrArg (fun q => P (q, 1))
      (show η (η.symm (S.upperParam z)) = S.upperParam z from
        η.apply_symm_apply _)).trans (S.upper z).symm
  have hface : S.map '' (univ ×ˢ ({1} : Set ℝ)) = P '' (univ ×ˢ ({1} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hzx⟩
      have : t = 1 := ht
      subst t
      exact ⟨(S.upperParam z, 1), ⟨mem_univ _, rfl⟩, (S.upper z).symm.trans hzx⟩
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hzx⟩
      have : t = 1 := ht
      subst t
      refine ⟨(S.upperParam.symm z, 1), ⟨mem_univ _, rfl⟩, (S.upper _).trans ?_⟩
      exact (congrArg (fun q => P (q, 1))
        (show S.upperParam (S.upperParam.symm z) = z from
          S.upperParam.apply_symm_apply z)).trans hzx
  have hmeet' : S.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ Q' '' (univ ×ˢ Icc (0 : ℝ) 1) =
      S.map '' (univ ×ˢ ({1} : Set ℝ)) := by rw [S.image, hQ'image, hface]; exact hmeet
  obtain ⟨r, hr, F, hF, _, hfix, hFband⟩ :=
    exists_slab_collar_matching S.map Q' S.source hQ'source hQ'zero hmeet'
  let R := F.toPartialDiffeomorph.trans Q'
  have hRsource : univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source := by
    intro z hz
    exact ⟨mem_univ _, hQ'source (hFband ▸ mem_image_of_mem F hz)⟩
  have hRimage : R '' (univ ×ˢ Icc (0 : ℝ) 1) = Q '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      R '' (univ ×ˢ Icc (0 : ℝ) 1) =
          Q' '' (F '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
        rw [image_image]
        rfl
      _ = _ := by rw [hFband, hQ'image]
  have hRupper (z) : R (z, 1) = Q (μ z, 1) := by
    change Q' (F (z, 1)) = _
    rw [hfix (z, 1) (by norm_num)]
    rfl
  let T : MatchedSlab Q := ⟨R, hRsource, hRimage, μ, hRupper⟩
  refine ⟨T, univ ×ˢ Ioo (-r) r, isOpen_univ.prod isOpen_Ioo, ?_, ?_⟩
  · rintro ⟨z, t⟩ ⟨_, ht⟩
    have : t = 0 := ht
    subst t
    exact ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩
  · intro z hz
    have hh := (hF z (abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩)).2
    exact hh.trans (congrArg S.map (Prod.ext rfl (add_comm 1 z.2)))

theorem exists_compatible_slab_parametrizations
    (P : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞)
    (η : ℕ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (hseam : ∀ n z, P (n + 1) (z, 0) = P n (η n z, 1))
    (hmeet : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ ({1} : Set ℝ))) :
    ∃ Q : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) M ∞,
      Q 0 = P 0 ∧
      (∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (Q n).source) ∧
      (∀ n, Q n '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ n, ∃ μ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∀ z, Q n (z, 1) = P n (μ z, 1)) ∧
      ∀ n, ∃ V : Set ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ), IsOpen V ∧ univ ×ˢ ({0} : Set ℝ) ⊆ V ∧
        ∀ z ∈ V, Q (n + 1) z = Q n (z.1, z.2 + 1) := by
  classical
  let S₀ : MatchedSlab (P 0) :=
    ⟨P 0, hsource 0, rfl, Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞, fun _ => rfl⟩
  have hnext (n : ℕ) (S : MatchedSlab (P n)) :=
    S.exists_next (η n) (hsource (n + 1)) (hseam n) (hmeet n)
  let next (n : ℕ) (S : MatchedSlab (P n)) : MatchedSlab (P (n + 1)) :=
    Classical.choose (hnext n S)
  let seq : ∀ n, MatchedSlab (P n) := fun n => Nat.rec S₀ next n
  refine ⟨fun n => (seq n).map, rfl, fun n => (seq n).source,
    fun n => (seq n).image, fun n => ⟨(seq n).upperParam, (seq n).upper⟩, ?_⟩
  intro n
  exact Classical.choose_spec (hnext n (seq n))

end DifferentialGeometry.Topology.Manifold
