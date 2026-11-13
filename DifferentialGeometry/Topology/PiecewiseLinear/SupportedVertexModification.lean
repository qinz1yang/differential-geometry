module

public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSupportedModification
public import DifferentialGeometry.Topology.PiecewiseLinear.Frame

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def vertexModification {V X Y : Type*}
    (G : V → X → Y) (w₀ : V) (φ : Y → Y) : V → X → Y := by
  classical
  exact Function.update G w₀ (φ ∘ G w₀)

@[simp] theorem vertexModification_self {V X Y : Type*}
    (G : V → X → Y) (w₀ : V) (φ : Y → Y) :
    vertexModification G w₀ φ w₀ = φ ∘ G w₀ := by
  classical
  exact Function.update_self _ _ _

@[simp] theorem vertexModification_of_ne {V X Y : Type*}
    (G : V → X → Y) (w₀ : V) (φ : Y → Y) {w : V} (hw : w ≠ w₀) :
    vertexModification G w₀ φ w = G w := by
  classical
  exact Function.update_of_ne hw _ _

theorem vertexModification_eqOn {V X Y : Type*}
    (G : V → X → Y) (w₀ : V) (φ : Y → Y) {S : Set Y} (hfix : EqOn φ id Sᶜ) (w : V) :
    EqOn (vertexModification G w₀ φ w) (G w) {x | G w x ∉ S} := by
  by_cases hw : w = w₀
  · subst w
    intro x hx
    rw [vertexModification_self]
    exact hfix hx
  · rw [vertexModification_of_ne G w₀ φ hw]
    exact fun _ _ => rfl

theorem vertexModification_mem_iff {V X Y : Type*} [TopologicalSpace Y]
    (G : V → X → Y) (w₀ : V) (φ : Y ≃ₜ Y) {S : Set Y} (hfix : EqOn φ id Sᶜ)
    (w : V) (x : X) :
    vertexModification G w₀ φ w x ∈ S ↔ G w x ∈ S := by
  by_cases hw : w = w₀
  · subst w
    rw [vertexModification_self, Function.comp_apply]
    have himage := image_eq_of_homeomorph_eqOn_compl_of_subset φ hfix (Subset.refl S)
    constructor
    · intro hx
      obtain ⟨y, hy, heq⟩ := himage.symm.subset hx
      exact φ.injective heq ▸ hy
    · intro hx
      exact himage.subset (mem_image_of_mem φ hx)
  · rw [vertexModification_of_ne G w₀ φ hw]

theorem vertexModification_image_self {V X Y : Type*} [TopologicalSpace Y]
    (G : V → X → Y) (w₀ : V) (φ : Y ≃ₜ Y) {S : Set Y} {A : Set X}
    (hfix : EqOn φ id Sᶜ) (hSA : S ⊆ G w₀ '' A) :
    vertexModification G w₀ φ w₀ '' A = G w₀ '' A := by
  rw [vertexModification_self, image_comp]
  exact image_eq_of_homeomorph_eqOn_compl_of_subset φ hfix hSA

theorem vertexModification_isPLHomeomorphInto {V X Y : Type*} {n : ℕ}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {G : V → X → Y} {Cc : V → Set X} (hG : ∀ w, IsPLHomeomorphInto n (G w) (Cc w))
    (w₀ : V) (φ : Y → Y) (hφ : IsPLHomeomorphInto n φ (G w₀ '' Cc w₀)) :
    ∀ w, IsPLHomeomorphInto n (vertexModification G w₀ φ w) (Cc w) := by
  intro w
  by_cases hw : w = w₀
  · subst w
    rw [vertexModification_self]
    exact (hG w₀).comp_of_image_eq hφ
  · rw [vertexModification_of_ne G w₀ φ hw]
    exact hG w

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : VertexIndex 𝒦 𝒦' → ℝ}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem vertexModification_eqOn_other_tubes
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e₀ : EdgeIndex 𝒦 𝒦') (φ : M₂ → M₂)
    (hfix : EqOn φ id (interior (Sp e₀))ᶜ)
    (e : EdgeIndex 𝒦 𝒦') (he : e ≠ e₀) :
    EqOn (vertexModification G (ends e₀).1 φ (ends e).1) (G (ends e).1) (Sn e) ∧
      EqOn (vertexModification G (ends e₀).1 φ (ends e).2) (G (ends e).2) (Sn e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSnCc, hdisj, -⟩ := hprep
  obtain ⟨hG, -, -, hSp, -⟩ := hpack
  have hfixw : ∀ w, w = (ends e).1 ∨ w = (ends e).2 →
      EqOn (vertexModification G (ends e₀).1 φ w) (G w) (Sn e) := by
    intro w hw x hx
    by_cases hw₀ : w = (ends e₀).1
    · subst w
      apply vertexModification_eqOn G (ends e₀).1 φ hfix (ends e₀).1
      intro hin
      obtain ⟨y, hy, hxy⟩ : G (ends e₀).1 x ∈ G (ends e₀).1 '' Sn e₀ :=
        (hSp e₀).1 ▸ interior_subset hin
      have hyx := (hG (ends e₀).1).injOn (hSnCc e₀ _ (Or.inl rfl) hy) (hSnCc e _ hw hx) hxy
      exact disjoint_left.mp (hdisj e e₀ he) hx (hyx ▸ hy)
    · rw [vertexModification_of_ne G (ends e₀).1 φ hw₀]
  exact ⟨hfixw _ (Or.inl rfl), hfixw _ (Or.inr rfl)⟩

theorem vertexModification_carrier
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e₀ : EdgeIndex 𝒦 𝒦') (φ : M₂ ≃ₜ M₂)
    (hfix : EqOn φ id (interior (Sp e₀))ᶜ) :
    ∀ w, vertexModification G (ends e₀).1 φ w '' Cc w ⊆ Q w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSnCc, -⟩ := hprep
  obtain ⟨-, hQ, -, hSp, -⟩ := hpack
  intro w y hy
  by_cases hw : w = (ends e₀).1
  · subst w
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hin : G (ends e₀).1 x ∈ interior (Sp e₀)
    · have hy := (vertexModification_mem_iff G (ends e₀).1 φ hfix _ x).mpr hin
      have hSpQ : Sp e₀ ⊆ Q (ends e₀).1 := by
        rw [(hSp e₀).1]
        exact (image_mono (hSnCc e₀ _ (Or.inl rfl))).trans (hQ _)
      exact hSpQ (interior_subset hy)
    · rw [vertexModification_eqOn G (ends e₀).1 φ hfix _ hin]
      exact hQ _ ⟨x, hx, rfl⟩
  · rw [vertexModification_of_ne G (ends e₀).1 φ hw] at hy
    exact hQ w hy

theorem vertexModification_cross_carriers
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e₀ : EdgeIndex 𝒦 𝒦') (φ : M₂ ≃ₜ M₂)
    (hfix : EqOn φ id (interior (Sp e₀))ᶜ) :
    ∀ e, vertexModification G (ends e₀).1 φ (ends e).2 '' Sn e ⊆ Q (ends e).1 ∧
      vertexModification G (ends e₀).1 φ (ends e).1 '' Sn e ⊆ Q (ends e).2 := by
  have hforeign := vertexModification_eqOn_other_tubes hprep hpack e₀ φ hfix
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := hprep
  obtain ⟨-, -, hQ, hSp, -⟩ := hpack
  intro e
  by_cases he : e = e₀
  · subst e
    rw [vertexModification_of_ne G (ends e₀).1 φ (hends e₀).1.symm,
      vertexModification_image_self G (ends e₀).1 φ hfix
        ((hSp e₀).1 ▸ interior_subset)]
    exact hQ e₀
  · rw [(hforeign e he).1.image_eq, (hforeign e he).2.image_eq]
    exact hQ e

theorem vertexModification_tube_images_of_image_eq
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e₀ : EdgeIndex 𝒦 𝒦') (φ : M₂ ≃ₜ M₂)
    (hfix : EqOn φ id (interior (Sp e₀))ᶜ) (hinner : φ '' Tp e₀ = Tp e₀) :
    ∀ e, Sp e = vertexModification G (ends e₀).1 φ (ends e).1 '' Sn e ∧
      Tp e = vertexModification G (ends e₀).1 φ (ends e).1 '' Tn e := by
  have hother := vertexModification_eqOn_other_tubes hprep hpack e₀ φ hfix
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hTnSn, -⟩ := hprep
  obtain ⟨-, -, -, hSp, -⟩ := hpack
  intro e
  by_cases he : e = e₀
  · subst e
    constructor
    · rw [vertexModification_image_self G (ends e₀).1 φ hfix
        ((hSp e₀).1 ▸ interior_subset)]
      exact (hSp e₀).1
    · rw [vertexModification_self, image_comp, ← (hSp e₀).2, hinner]
  · have hforeign := (hother e he).1
    rw [hforeign.image_eq, (hforeign.mono ((hTnSn e).1.trans interior_subset)).image_eq]
    exact hSp e

theorem vertexModification_tube_images
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G)
    (e₀ : EdgeIndex 𝒦 𝒦') (φ : M₂ ≃ₜ M₂)
    (hfix : EqOn φ id (interior (Tp e₀))ᶜ) :
    ∀ e, Sp e = vertexModification G (ends e₀).1 φ (ends e).1 '' Sn e ∧
      Tp e = vertexModification G (ends e₀).1 φ (ends e).1 '' Tn e := by
  have htubes := vertexModification_tube_images_of_image_eq hprep hpack e₀ φ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hTnSn, -⟩ := hprep
  obtain ⟨-, -, -, hSp, -⟩ := hpack
  have hTpSp : Tp e₀ ⊆ Sp e₀ := by
    rw [(hSp e₀).1, (hSp e₀).2]
    exact image_mono ((hTnSn e₀).1.trans interior_subset)
  have hfixSp : EqOn φ id (interior (Sp e₀))ᶜ :=
    hfix.mono (compl_subset_compl.mpr (interior_mono hTpSp))
  exact htubes hfixSp (image_eq_of_homeomorph_eqOn_compl_of_subset φ hfix interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
