module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedCellPredicate

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

structure BoundarySurgeryCellData (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) (Gd : SingularTwoCell M) where
  A : Set (EuclideanSpace ℝ (Fin 2))
  C : Set (EuclideanSpace ℝ (Fin 2))
  U : Set (EuclideanSpace ℝ (Fin 2))
  V : Set (EuclideanSpace ℝ (Fin 2))
  p : EuclideanSpace ℝ (Fin 2)
  q : EuclideanSpace ℝ (Fin 2)
  r : EuclideanSpace ℝ (Fin 2)
  s : EuclideanSpace ℝ (Fin 2)
  g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  pullback : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)

namespace BoundarySurgeryCellData

variable {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
  {Gd : SingularTwoCell M}

abbrev arcsS (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsClosed U₁ ∧
    IsClosed U₂ ∧
    IsClosed U₃ ∧
    U₁ ∪ U₂ ∪ U₃ = D.domain ∧
    U₁ ∩ U₂ = S.A ∧
    U₂ ∩ U₃ = S.C ∧
    D.domain \ U₂ ⊆ S.pullback '' Gd.domain ∧
    Disjoint (S.pullback '' Gd.domain) (U₂ \ S.A)

abbrev arcsR (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') : Prop :=
  frontier Gd.domain = R ∪ T ∧
    Gd '' R = D '' S.U ∧
    Gd '' T = D '' S.V ∧
    Function.Injective ρ ∧
    Function.Injective κ ∧
    Set.range (fun t => ((ρ t : frontier Gd.domain) : EuclideanSpace ℝ (Fin 2))) = R ∧
    Set.range (fun t => ((κ t : frontier Gd.domain) : EuclideanSpace ℝ (Fin 2))) = T ∧
    (∀ θ, e θ = pathToCircle (ρ.trans κ) θ) ∧
    ∃ U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)), arcsS S U₁ U₂ U₃

abbrev arcsQ (S : BoundarySurgeryCellData hD c Gd)
    (x : M) (y : M) (σ : Path x y) (ω : Path y x)
    (e : loopCircle ≃ₜ frontier Gd.domain) : Prop :=
  Set.range σ = D '' S.U ∧
    Set.range ω = D '' S.V ∧
    (∀ θ, Gd (e θ) = pathToCircle (σ.trans ω) θ) ∧
    ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ (a' b' : frontier Gd.domain) (ρ : Path a' b') (κ : Path b' a'),
      arcsR S e R T a' b' ρ κ

abbrev properties (S : BoundarySurgeryCellData hD c Gd) : Prop :=
  IsPLBall 1 S.A ∧
    IsPLBall 1 S.C ∧
    Disjoint S.A S.C ∧
    hD.branchPreimage c = S.A ∪ S.C ∧
    IsPLBall 1 S.U ∧
    IsPLBall 1 S.V ∧
    Disjoint S.U S.V ∧
    IsPLHomeomorphOn S.g S.A S.C ∧
    S.p ∈ S.A ∧
    S.q ∈ S.A ∧
    S.r ∈ S.C ∧
    S.s ∈ S.C ∧
    EqOn D (D ∘ S.g) S.A ∧
    ((S.g S.p = S.r ∧ S.g S.q = S.s) ∨ (S.g S.p = S.s ∧ S.g S.q = S.r)) ∧
    MapsTo S.pullback Gd.domain D.domain ∧
    InjOn S.pullback Gd.domain ∧
    EqOn (D ∘ S.pullback) Gd Gd.domain ∧
    Disjoint (S.pullback '' Gd.domain) S.C ∧
    Gd '' Gd.domain ⊆ D '' D.domain ∧
    Set.range Gd.boundary = D '' (S.U ∪ S.V) ∧
    Gd '' Gd.domain ∩ BdM = Set.range Gd.boundary ∧
    Set.range Gd.boundary ⊆ B ∧
    Gd '' Gd.domain ∩ BdM ⊆ B ∧
    (∀ x ∈ Gd.domain, ∃ W ∈ 𝓝[Gd.domain] x, Set.InjOn Gd W) ∧
    (∀ y, (Gd.domain ∩ Gd ⁻¹' {y}).encard ≤ 2) ∧
    doublePointSet Gd Gd.domain ⊆ doublePointSet D D.domain ∧
    Disjoint (doublePointSet Gd Gd.domain) (hD.singularSet.branchCarrier c) ∧
    Nonempty (NormalSingularSetTriangulation Gd BdM) ∧
    Nonempty (NormalSingularCellData Gd BdM B) ∧
    ∃ (x y : M) (σ : Path x y) (ω : Path y x)
        (e : loopCircle ≃ₜ frontier Gd.domain),
      arcsQ S x y σ ω e

theorem exists_arcs (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    ∃ (x y : M) (σ : Path x y) (ω : Path y x)
        (e : loopCircle ≃ₜ frontier Gd.domain), arcsQ S x y σ ω e :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem exists_arcsR (S : BoundarySurgeryCellData hD c Gd)
    (x : M) (y : M) (σ : Path x y) (ω : Path y x)
    (e : loopCircle ≃ₜ frontier Gd.domain) (h : arcsQ S x y σ ω e) :
    ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ (a' b' : frontier Gd.domain) (ρ : Path a' b') (κ : Path b' a'),
      arcsR S e R T a' b' ρ κ :=
  h.2.2.2

theorem exists_arcsS (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    ∃ U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)), arcsS S U₁ U₂ U₃ :=
  h.2.2.2.2.2.2.2.2

theorem branchPreimage_eq (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    hD.branchPreimage c = S.A ∪ S.C :=
  h.2.2.2.1

theorem mapsTo_pullback (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    MapsTo S.pullback Gd.domain D.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem injOn_pullback (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    InjOn S.pullback Gd.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem eqOn_D_comp_pullback (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    EqOn (D ∘ S.pullback) Gd Gd.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem image_subset (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    Gd '' Gd.domain ⊆ D '' D.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem doublePointSet_subset (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    doublePointSet Gd Gd.domain ⊆ doublePointSet D D.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem disjoint_doublePointSet_branchCarrier (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    Disjoint (doublePointSet Gd Gd.domain) (hD.singularSet.branchCarrier c) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem nonempty_normalSingularCellData (S : BoundarySurgeryCellData hD c Gd) (h : S.properties) :
    Nonempty (NormalSingularCellData Gd BdM B) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem range_sigma (S : BoundarySurgeryCellData hD c Gd)
    (x : M) (y : M) (σ : Path x y) (ω : Path y x)
    (e : loopCircle ≃ₜ frontier Gd.domain) (h : arcsQ S x y σ ω e) :
    Set.range σ = D '' S.U :=
  h.1

theorem range_omega (S : BoundarySurgeryCellData hD c Gd)
    (x : M) (y : M) (σ : Path x y) (ω : Path y x)
    (e : loopCircle ≃ₜ frontier Gd.domain) (h : arcsQ S x y σ ω e) :
    Set.range ω = D '' S.V :=
  h.2.1

theorem param_e (S : BoundarySurgeryCellData hD c Gd)
    (x : M) (y : M) (σ : Path x y) (ω : Path y x)
    (e : loopCircle ≃ₜ frontier Gd.domain) (h : arcsQ S x y σ ω e) :
    (∀ θ, Gd (e θ) = pathToCircle (σ.trans ω) θ) :=
  h.2.2.1

theorem frontier_eq (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    frontier Gd.domain = R ∪ T :=
  h.1

theorem image_R (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Gd '' R = D '' S.U :=
  h.2.1

theorem image_T (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Gd '' T = D '' S.V :=
  h.2.2.1

theorem injective_rho (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Function.Injective ρ :=
  h.2.2.2.1

theorem injective_kappa (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Function.Injective κ :=
  h.2.2.2.2.1

theorem range_rho (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Set.range (fun t => ((ρ t : frontier Gd.domain) : EuclideanSpace ℝ (Fin 2))) = R :=
  h.2.2.2.2.2.1

theorem range_kappa (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    Set.range (fun t => ((κ t : frontier Gd.domain) : EuclideanSpace ℝ (Fin 2))) = T :=
  h.2.2.2.2.2.2.1

theorem param_e_arcs (S : BoundarySurgeryCellData hD c Gd)
    (e : loopCircle ≃ₜ frontier Gd.domain)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (T : Set (EuclideanSpace ℝ (Fin 2)))
    (a' : frontier Gd.domain) (b' : frontier Gd.domain)
    (ρ : Path a' b') (κ : Path b' a') (h : arcsR S e R T a' b' ρ κ) :
    (∀ θ, e θ = pathToCircle (ρ.trans κ) θ) :=
  h.2.2.2.2.2.2.2.1

theorem isClosed_U₁ (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    IsClosed U₁ :=
  h.1

theorem isClosed_U₂ (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    IsClosed U₂ :=
  h.2.1

theorem isClosed_U₃ (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    IsClosed U₃ :=
  h.2.2.1

theorem union_domains (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    U₁ ∪ U₂ ∪ U₃ = D.domain :=
  h.2.2.2.1

theorem inter_U₁_U₂ (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    U₁ ∩ U₂ = S.A :=
  h.2.2.2.2.1

theorem inter_U₂_U₃ (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    U₂ ∩ U₃ = S.C :=
  h.2.2.2.2.2.1

theorem domain_sdiff_subset (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    D.domain \ U₂ ⊆ S.pullback '' Gd.domain :=
  h.2.2.2.2.2.2.1

theorem disjoint_pullback_sdiff (S : BoundarySurgeryCellData hD c Gd)
    (U₁ : Set (EuclideanSpace ℝ (Fin 2))) (U₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (U₃ : Set (EuclideanSpace ℝ (Fin 2))) (h : arcsS S U₁ U₂ U₃) :
    Disjoint (S.pullback '' Gd.domain) (U₂ \ S.A) :=
  h.2.2.2.2.2.2.2

end BoundarySurgeryCellData

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
