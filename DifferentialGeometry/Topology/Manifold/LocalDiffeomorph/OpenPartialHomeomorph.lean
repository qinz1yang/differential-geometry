module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {r : ℕ∞ω}

def toPartialDiffeomorph (e : OpenPartialHomeomorph M N)
    (he : IsLocalDiffeomorphOn I J r e e.source) : PartialDiffeomorph I J M N r where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := he.contMDiffOn
  contMDiffOn_invFun := by
    by_cases hne : e.source.Nonempty
    · obtain ⟨Φ, hs, ht, hf⟩ :=
        DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
          he e.open_source hne e.injOn
      have htarget : Φ.target = e.target := ht.trans e.image_source_eq_target
      rw [← htarget]
      apply Φ.contMDiffOn_invFun.congr
      intro y hy
      apply e.injOn
      · exact e.map_target (htarget ▸ hy)
      · exact hs ▸ Φ.map_target hy
      · change e (e.symm y) = e (Φ.symm y)
        rw [e.right_inv (htarget ▸ hy)]
        have h := Φ.right_inv hy
        rw [show (Φ : M → N) = e from hf] at h
        exact h.symm
    · have hs : e.source = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have ht : e.target = ∅ := by rw [← e.image_source_eq_target, hs, Set.image_empty]
      rw [ht]
      exact contMDiffOn_empty

@[simp] theorem toPartialDiffeomorph_toOpenPartialHomeomorph (e : OpenPartialHomeomorph M N)
    (he : IsLocalDiffeomorphOn I J r e e.source) :
    (e.toPartialDiffeomorph he).toOpenPartialHomeomorph = e := rfl

@[simp] theorem toPartialDiffeomorph_apply (e : OpenPartialHomeomorph M N)
    (he : IsLocalDiffeomorphOn I J r e e.source) (x : M) :
    e.toPartialDiffeomorph he x = e x := rfl

@[simp] theorem toPartialDiffeomorph_symm_apply (e : OpenPartialHomeomorph M N)
    (he : IsLocalDiffeomorphOn I J r e e.source) (y : N) :
    (e.toPartialDiffeomorph he).symm y = e.symm y := rfl

section TransSmooth

variable {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

theorem contMDiffOn_trans
    {e : OpenPartialHomeomorph M₁ M₂} {e' : OpenPartialHomeomorph M₂ M₃}
    (he : ContMDiffOn I₁ I₂ ∞ e e.source) (he' : ContMDiffOn I₂ I₃ ∞ e' e'.source) :
    ContMDiffOn I₁ I₃ ∞ (e.trans e') (e.trans e').source :=
  he'.comp (he.mono Set.inter_subset_left) (fun _ hy => hy.2)

theorem contMDiffOn_trans_symm
    {e : OpenPartialHomeomorph M₁ M₂} {e' : OpenPartialHomeomorph M₂ M₃}
    (he : ContMDiffOn I₂ I₁ ∞ e.symm e.target) (he' : ContMDiffOn I₃ I₂ ∞ e'.symm e'.target) :
    ContMDiffOn I₃ I₁ ∞ (e.trans e').symm (e.trans e').target :=
  he.comp (he'.mono Set.inter_subset_left) (fun _ hy => hy.2)

end TransSmooth

def localInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (hι : Continuous ι) (hinj : Function.Injective ι) {U : Set Y}
    (hU : IsOpen U) {g : Y → X} (hg : ContinuousOn g U) (hιg : ∀ y ∈ U, ι (g y) = y) :
    OpenPartialHomeomorph X Y where
  toFun := ι
  invFun := g
  source := ι ⁻¹' U
  target := U
  map_source' _ hz := hz
  map_target' y hy := by
    change ι (g y) ∈ U
    rw [hιg y hy]
    exact hy
  left_inv' z hz := hinj (hιg (ι z) hz)
  right_inv' y hy := hιg y hy
  open_source := hU.preimage hι
  open_target := hU
  continuousOn_toFun := hι.continuousOn
  continuousOn_invFun := hg

end OpenPartialHomeomorph
