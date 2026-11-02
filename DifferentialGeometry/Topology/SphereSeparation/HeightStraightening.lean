import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanSplit
import DifferentialGeometry.Topology.Embedding.LevelFamily
import DifferentialGeometry.Topology.Embedding.LinearEquiv
import DifferentialGeometry.Topology.Morse.CriticalSet
import DifferentialGeometry.Topology.Morse.RegularLevel.Family
import DifferentialGeometry.Topology.SphereSeparation.HeightLevel
import DifferentialGeometry.Topology.Embedding.RegularLevelStraightening

open Set Manifold
open scoped ContDiff
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def heightLift (t : ℝ) (z : EuclideanThree) : EuclideanThree :=
  (EuclideanSpace.equivProdLast 2).symm ((EuclideanSpace.equivProdLast 2 z).1, t)

private theorem heightLift_eq_general (t : ℝ) (z : EuclideanThree) :
    heightLift t z =
      (EuclideanSpace.equivProdLast 2).symm
        (Manifold.heightLift t (EuclideanSpace.equivProdLast 2 z)) := rfl

@[simp] theorem heightLift_height (t : ℝ) (z : EuclideanThree) : heightLift t z 2 = t := by
  exact EuclideanSpace.equivProdLast_symm_last 2 _

theorem preimage_height_section_eq {S : Set EuclideanThree} {D : EuclideanThree → EuclideanThree}
    (hD : Function.Injective D) (hheight : ∀ z, D z 2 = z 2) {a t : ℝ}
    (hlevels : D '' (heightLift t '' (S ∩ {z | z 2 = a})) = S ∩ {z | z 2 = t}) :
    (fun y : EuclideanSpace ℝ (Fin 2) => D ((EuclideanSpace.equivProdLast 2).symm (y, t))) ⁻¹' S =
      (fun y : EuclideanSpace ℝ (Fin 2) => (EuclideanSpace.equivProdLast 2).symm (y, a)) ⁻¹' S := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  ext y
  constructor
  · intro hy
    have hheight : D (L.symm (y, t)) 2 = t :=
      (hheight _).trans (EuclideanSpace.equivProdLast_symm_last 2 _)
    obtain ⟨w, ⟨z, hz, rfl⟩, hze⟩ := hlevels.symm.subset ⟨hy, hheight⟩
    have heq := hD hze
    change L.symm ((L z).1, t) = L.symm (y, t) at heq
    have hxy : (L z).1 = y := congrArg Prod.fst (L.symm.injective heq)
    have hzL : L.symm (y, a) = z := by
      apply L.injective
      rw [L.apply_symm_apply]
      exact Prod.ext hxy.symm hz.2.symm
    change L.symm (y, a) ∈ S
    rw [hzL]
    exact hz.1
  · intro hy
    have hlift : heightLift t (L.symm (y, a)) = L.symm (y, t) := by
      change L.symm ((L (L.symm (y, a))).1, t) = _
      rw [L.apply_symm_apply]
    have h := hlevels.subset
      ⟨L.symm (y, t), ⟨L.symm (y, a),
        ⟨hy, EuclideanSpace.equivProdLast_symm_last 2 _⟩, hlift⟩, rfl⟩
    exact h.1

theorem exists_height_preserving_regular_slab_diffeomorph_at
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a b c : ℝ} (hc : c ∈ Icc a b)
    (hr : ∀ x, e x 2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      (∀ z, D z 2 = z 2) ∧
      (∀ z, z 2 = c → D z = z) ∧
      (∀ t ∈ Icc a b,
        D '' (heightLift t '' (range e ∩ {z | z 2 = c})) = range e ∩ {z | z 2 = t}) ∧
      ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  let A : EuclideanThree ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    EuclideanSpace.equivProdLast 2
  let e' : SphereTwo → EuclideanSpace ℝ (Fin 2) × ℝ := A ∘ e
  have he' : IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞ e' :=
    he.continuousLinearEquiv_comp A
  have hr' : ∀ x, (e' x).2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (e' y).2) x ≠ 0 := by
    intro x hx
    exact hr x (by simpa [e', A] using hx)
  obtain ⟨P, hPheight, hPc, hPlevels, K, hK, hKW, hPfix⟩ :=
    Manifold.exists_height_preserving_regular_slab_diffeomorphism (n := 1)
      (E := EuclideanSpace ℝ (Fin 2)) (M := SphereTwo) he' hc hr' hW habW
  let D := A.toDiffeomorph.trans (P.trans A.symm.toDiffeomorph)
  have hA_range : A '' (range e ∩ {z : EuclideanThree | z 2 = c}) =
      range e' ∩ {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.2 = c} := by
    ext z
    constructor
    · rintro ⟨y, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
      exact ⟨⟨x, rfl⟩, by simpa [e', A] using hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨e x, ⟨mem_range_self x, by simpa [e', A] using hx⟩, rfl⟩
  have hA_range_t (t : ℝ) : A.symm '' (range e' ∩ {z | z.2 = t}) =
      range e ∩ {z : EuclideanThree | z 2 = t} := by
    ext z
    constructor
    · rintro ⟨y, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
      refine ⟨?_, by simpa [e', A] using hx⟩
      simp [e', A]
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨e' x, ⟨⟨x, rfl⟩, by simpa [e', A] using hx⟩, ?_⟩
      simp [e']
  have hA_lift (t : ℝ) (z : EuclideanThree) :
      A (heightLift t z) = Manifold.heightLift t (A z) := by
    ext <;> simp [heightLift, Manifold.heightLift, A]
  have hset (t : ℝ) :
      A '' (heightLift t '' (range e ∩ {z : EuclideanThree | z 2 = c})) =
        Manifold.heightLift t '' (range e' ∩ {z | z.2 = c}) := by
    calc
      A '' (heightLift t '' (range e ∩ {z : EuclideanThree | z 2 = c})) =
          (A ∘ heightLift t) '' (range e ∩ {z : EuclideanThree | z 2 = c}) := by
        rw [image_comp]
      _ = (Manifold.heightLift t ∘ A) '' (range e ∩ {z : EuclideanThree | z 2 = c}) := by
        congr 1
        funext z
        exact hA_lift t z
      _ = Manifold.heightLift t '' (A '' (range e ∩ {z : EuclideanThree | z 2 = c})) := by
        rw [image_comp]
      _ = Manifold.heightLift t '' (range e' ∩ {z | z.2 = c}) := by
        rw [hA_range]
  have hDheight (z : EuclideanThree) : (D z).ofLp 2 = z.ofLp 2 := by
    have h1 : (A.symm (P (A z))).ofLp 2 = (P (A z)).2 := by
      simpa [A] using EuclideanSpace.equivProdLast_symm_last 2 (P (A z))
    change (A.symm (P (A z))).ofLp 2 = z.ofLp 2
    rw [h1, hPheight (A z)]
    exact EuclideanSpace.equivProdLast_snd 2 z
  have hDc (z : EuclideanThree) (hz : z.ofLp 2 = c) : D z = z := by
    change A.symm (P (A z)) = z
    have hAz : A z = ((A z).1, c) := Prod.ext rfl (by simpa [A] using hz)
    have hPz : P (A z) = A z := by
      rw [hAz]
      exact hPc ((A z).1, c) rfl
    rw [hPz, A.symm_apply_apply]
  refine ⟨D, hDheight, hDc, ?_, A.symm '' K, hK.image A.symm.continuous, ?_, ?_⟩
  · intro t ht
    calc
      D '' (heightLift t '' (range e ∩ {z : EuclideanThree | z 2 = c})) =
          A.symm '' (P '' (A '' (heightLift t '' (range e ∩ {z : EuclideanThree | z 2 = c})))) := by
        rw [show D = A.toDiffeomorph.trans (P.trans A.symm.toDiffeomorph) from rfl]
        change (A.symm ∘ P ∘ A) '' _ = _
        rw [image_comp, image_comp]
      _ = A.symm '' (P '' (Manifold.heightLift t '' (range e' ∩ {z | z.2 = c}))) := by
        rw [hset]
      _ = A.symm '' (range e' ∩ {z | z.2 = t}) := by
        rw [hPlevels t ht]
      _ = range e ∩ {z : EuclideanThree | z 2 = t} := hA_range_t t
  · rintro z ⟨y, hy, rfl⟩
    change (A.symm y).ofLp 2 ∈ W
    have hyW := hKW hy
    have h1 : (A.symm y).ofLp 2 = y.2 := by
      simpa [A] using EuclideanSpace.equivProdLast_symm_last 2 y
    rw [h1]
    exact hyW
  · intro z hz
    change A.symm (P (A z)) = z
    have hzK : A z ∉ K := fun h => hz ⟨A z, h, A.symm_apply_apply z⟩
    have hfix := hPfix hzK
    rw [hfix]
    simp

theorem exists_height_preserving_regular_slab_diffeomorph
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ x, e x 2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      (∀ z, D z 2 = z 2) ∧
      (∀ z, z 2 = a → D z = z) ∧
      (∀ t ∈ Icc a b,
        D '' (heightLift t '' (range e ∩ {z | z 2 = a})) = range e ∩ {z | z 2 = t}) ∧
      ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  exact exists_height_preserving_regular_slab_diffeomorph_at he ⟨le_rfl, hab⟩ hr hW habW

theorem exists_height_preserving_regular_level_diffeomorph
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a : ℝ}
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
        (∀ z, D z 2 = z 2) ∧
        (∀ z, z 2 = a → D z = z) ∧
        (∀ t ∈ Icc (a - ε) (a + ε),
          D '' (heightLift t '' (range e ∩ {z | z 2 = a})) = range e ∩ {z | z 2 = t}) ∧
        ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hregular := isOpen_setOf_regular_values (𝓡 2) (hf.of_le (by simp))
    hf.continuous.isClosedMap
  have hnear : IsOpen (W ∩ {t : ℝ | ∀ x, e x 2 = t →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}) := hW.inter hregular
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hnear a ⟨haW, hr⟩
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsub : Icc (a - ε) (a + ε) ⊆
      W ∩ {t : ℝ | ∀ x, e x 2 = t → ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x} := by
    intro t ht
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq]
    have hbound : |t - a| ≤ ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hbound.trans_lt (half_lt_self hδ)
  have hreg (x : SphereTwo) (hx : e x 2 ∈ Icc (a - ε) (a + ε)) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0 := (hsub hx).2 x rfl
  have ha : a ∈ Icc (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨D, hD, hDa, hlevels, K, hK, hKW, hfix⟩ :=
    exists_height_preserving_regular_slab_diffeomorph_at he ha hreg hW
      (fun _ ht => (hsub ht).1)
  exact ⟨ε, hε, fun _ ht => (hsub ht).1, D, hD, hDa, hlevels, K, hK, hKW, hfix⟩

end DifferentialGeometry.Topology.SphereSeparation
