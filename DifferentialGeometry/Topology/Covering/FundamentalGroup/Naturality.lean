module

public import Mathlib.Topology.Covering.Quotient
public import DifferentialGeometry.Topology.Covering.DeckMonodromy

@[expose] public section

namespace DifferentialGeometry.Topology

theorem fundamentalGroupToMulOpposite_map {P S T W H G : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace W]
    [Group H] [Group G] [MulAction H P] [MulAction G S] {r : P → T} {p : S → W}
    (hr : IsQuotientCoveringMap r H) (hp : IsQuotientCoveringMap p G)
    (f : C(T, W)) (L : C(P, S)) (φ : H →* G)
    (hL : ∀ z, p (L z) = f (r z)) (hLφ : ∀ (h : H) z, L (h • z) = φ h • L z) {t : T}
    (z : r ⁻¹' {t}) (γ : FundamentalGroup T t) :
    hp.fundamentalGroupToMulOpposite ⟨L z, (hL z).trans (congrArg f z.2)⟩
        (FundamentalGroup.map f t γ) =
      MulOpposite.op (φ (hr.fundamentalGroupToMulOpposite z γ).unop) := by
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op,
    ← hLφ, IsQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul]
  exact (congrArg Subtype.val
    (IsCoveringMap.monodromy_naturality hr.isCoveringMap hp.isCoveringMap f L hL γ z)).symm

end DifferentialGeometry.Topology
