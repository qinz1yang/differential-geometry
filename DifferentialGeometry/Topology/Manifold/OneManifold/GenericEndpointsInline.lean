import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoiceBCF

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace DifferentialGeometry.Topology.GraphAtlas1_BCF

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem genericEndpoints_iff_inline_SCL {At : GraphAtlas1_BCF ι Bs} {n : ℕ} {c : Fin n → ι}
    {a b : Fin n → ℝ} :
    At.GenericEndpoints_BCF c a b ↔
      (∀ r, At.param (c r) (a r) ≠ At.param (c r) (b r)) ∧
        ∀ r s, r ≠ s → ∀ p ∈ ({At.param (c r) (a r), At.param (c r) (b r)} : Set H),
          p ∉ ({At.param (c s) (a s), At.param (c s) (b s)} : Set H) :=
  Iff.rfl

variable (At : GraphAtlas1_BCF ι Bs)

theorem exists_halfChart_of_cover_inline_SCL {n : ℕ} {c : Fin n → ι} {a b : Fin n → ℝ}
    (hab : ∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r))
    (hdist : ∀ r, At.param (c r) (a r) ≠ At.param (c r) (b r))
    (hdisj : ∀ r s, r ≠ s → ∀ p ∈ ({At.param (c r) (a r), At.param (c r) (b r)} : Set H),
      p ∉ ({At.param (c s) (a s), At.param (c s) (b s)} : Set H))
    {y : H} (hy : y ∈ ⋃ r, At.param (c r) '' Icc (a r) (b r)) :
    ∃ d : HalfChart_BCF Bs (⋃ r, At.param (c r) '' Icc (a r) (b r)), y ∈ d.O :=
  At.exists_halfChart_of_cover_BCF hab ⟨hdist, hdisj⟩ hy

theorem exists_enlarge_family_inline_SCL {G : Set H} (hG : G.Finite) (n : ℕ) (c : Fin n → ι)
    (a b : Fin n → ℝ) (hab : ∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r)) :
    ∃ a' b' : Fin n → ℝ, (∀ r, a' r < a r ∧ b r < b' r ∧ Icc (a' r) (b' r) ⊆ At.dom (c r)) ∧
      (∀ r, At.param (c r) (a' r) ∉ G ∧ At.param (c r) (b' r) ∉ G) ∧
      (∀ r, At.param (c r) (a' r) ≠ At.param (c r) (b' r)) ∧
      ∀ r s, r ≠ s → ∀ p ∈ ({At.param (c r) (a' r), At.param (c r) (b' r)} : Set H),
        p ∉ ({At.param (c s) (a' s), At.param (c s) (b' s)} : Set H) := by
  obtain ⟨a', b', h1, h2, h3, h4⟩ := At.exists_enlarge_family_BCF hG n c a b hab
  exact ⟨a', b', h1, h2, h3, h4⟩

theorem exists_cover_union_generic_inline_SCL {Kset Fset Dset : Set H} (hK : IsCompact Kset)
    (hKB : Kset ⊆ Bs) (hF : Fset.Finite)
    (hDreg : Dset ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs)))
    (hKfront : Dset \ Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs) ⊆ Kset) :
    ∃ (n : ℕ) (c : Fin n → ι) (a b : Fin n → ℝ),
      (∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r) ∧ At.param (c r) (a r) ∉ Fset ∧
        At.param (c r) (b r) ∉ Fset) ∧
      (∀ r, At.param (c r) (a r) ≠ At.param (c r) (b r)) ∧
      (∀ r s, r ≠ s → ∀ p ∈ ({At.param (c r) (a r), At.param (c r) (b r)} : Set H),
        p ∉ ({At.param (c s) (a s), At.param (c s) (b s)} : Set H)) ∧
      IsCompact (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ⊆ Bs ∧
      Kset ⊆ Subtype.val '' interior
        (Subtype.val ⁻¹' (⋃ r, At.param (c r) '' Icc (a r) (b r)) : Set Bs) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' ((⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset) : Set Bs)) := by
  obtain ⟨n, c, a, b, hab, ⟨hdist, hdisj⟩, h3, h4, h5, h6⟩ :=
    At.exists_cover_union_generic_BCF hK hKB hF hDreg hKfront
  exact ⟨n, c, a, b, hab, hdist, hdisj, h3, h4, h5, h6⟩

end DifferentialGeometry.Topology.GraphAtlas1_BCF
