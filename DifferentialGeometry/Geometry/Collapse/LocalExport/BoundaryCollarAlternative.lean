module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapUnitInterval
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarSplittingContract
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

universe u

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem exists_of_level_le_add (P : BoundaryCollar W g K A w₀ ε) (i : Fin P.cusp.count)
    {y : W.Carrier} (hy : P.level i y ≤ 90) :
    ∃ p ∈ cuspDomain, (P.cusp.collar i).toFun p = y ∧ p.2.val 0 ≤ 90 + ε := by
  have hy' : y ∈ {y | P.level i y ≤ 90} := hy
  rw [P.level_sublevel_eq i] at hy'
  obtain ⟨p, ⟨hp, h⟩, rfl⟩ := hy'
  refine ⟨p, hp, rfl, ?_⟩
  rcases h with h2 | ⟨h98, hη⟩
  · linarith [P.tolerance_pos]
  · rcases le_or_gt (p.2.val 0) 2 with h2 | h2
    · linarith [P.tolerance_pos]
    · have h := abs_lt.mp (P.height_contract i p hp h2.le h98).1
      linarith

theorem product_or_retained_disjoint [ConnectedSpace W.Carrier]
    (P : BoundaryCollar W g K A w₀ ε) (hK : 1 ≤ K) (hε : ε ≤ 1 / 2) :
    (∃ (i j : Fin P.cusp.count), i ≠ j ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
        (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
          ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
    ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
      ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
        ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  have hw₀ : 0 ≤ w₀ := (P.cusp.collar ⟨0, P.cusp.count_pos⟩).delta_nonneg
  rcases P.cusp.product_unit_or_separated_collars hK hw₀ (by linarith [P.threshold]) with hprod | hdisj
  · exact Or.inl hprod
  · refine Or.inr fun i j hij => ⟨(hdisj i j hij).1, ?_⟩
    have hsub : ∀ k : Fin P.cusp.count, ∀ y, P.level k y ≤ 90 →
        y ∈ (P.cusp.collar k).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2} := by
      intro k y hy
      obtain ⟨p, -, rfl, hp⟩ := P.exists_of_level_le_add k hy
      exact ⟨p, show p.2.val 0 ≤ 181 / 2 by linarith, rfl⟩
    exact P.cusp.disjoint_sublevels_and_one_le_edist_of_disjoint_collar_images (by linarith [P.threshold]) (hdisj i j hij).1 (hsub i) (hsub j)

theorem adapted_coordinate [ConnectedSpace W.Carrier] (P : BoundaryCollar W g K A w₀ ε)
    (hK : 1 ≤ K) (hε : ε ≤ 1 / 1000) (i : Fin P.cusp.count) :
    ∀ (β γ L r : ℝ) (q₀ : CuspHalfSpace) (hr : 0 < r), 0 < β → β < γ → γ < 1 → 0 ≤ L →
      w₀ ≤ β ^ 2 / 1000 → ε ≤ β ^ 2 / 1000 → r ≤ β ^ 3 / (2000 * (1 + L)) →
      2 ≤ q₀.2.val 0 → q₀.2.val 0 ≤ 98 → 5 ≤ P.height i ((P.cusp.collar i).toFun q₀) →
          P.height i ((P.cusp.collar i).toFun q₀) ≤ 95 →
      @HasEuclideanSplitting.{u, 0} W.Carrier
          ((inducedMetricSpace g).rescale r⁻¹ (inv_pos.mpr hr)) ((P.cusp.collar i).toFun q₀) 1 β ∧
      (∀ x x' : W.Carrier,
        r⁻¹ * (riemannianEDistOf g x ((P.cusp.collar i).toFun q₀)).toReal ≤ β⁻¹ + β + L →
        r⁻¹ * (riemannianEDistOf g x' ((P.cusp.collar i).toFun q₀)).toReal ≤ β⁻¹ + β + L →
        (1 - β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal) ≤
            Real.sqrt (((P.height i x - P.height i ((P.cusp.collar i).toFun q₀)) / r -
                (P.height i x' - P.height i ((P.cusp.collar i).toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) *
                  (riemannianEDistOf (P.cusp.collar i).cusp.torusMetric
                (invFunOn (P.cusp.collar i).toFun cuspDomain x).1
                (invFunOn (P.cusp.collar i).toFun cuspDomain x').1).toReal) ^ 2) ∧
          Real.sqrt (((P.height i x - P.height i ((P.cusp.collar i).toFun q₀)) / r -
              (P.height i x' - P.height i ((P.cusp.collar i).toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) *
                  (riemannianEDistOf (P.cusp.collar i).cusp.torusMetric
                (invFunOn (P.cusp.collar i).toFun cuspDomain x).1
                (invFunOn (P.cusp.collar i).toFun cuspDomain x').1).toReal) ^ 2) ≤
            (1 + β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ x x' : W.Carrier, r⁻¹ * (riemannianEDistOf g x ((P.cusp.collar i).toFun q₀)).toReal < 1 →
        r⁻¹ * (riemannianEDistOf g x' ((P.cusp.collar i).toFun q₀)).toReal < 1 →
        |(P.height i x - P.height i ((P.cusp.collar i).toFun q₀)) / r - (P.height i x' - P.height i
            ((P.cusp.collar i).toFun q₀)) / r| ≤
          (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ (c : ℝ → W.Carrier) (x₀ ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 + γ⁻¹ →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ p ∈ cuspDomain, 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 98 ∧
          (P.cusp.collar i).toFun p = c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ r ^ 2) →
        |deriv (fun t => (P.height i (c t) - P.height i ((P.cusp.collar i).toFun q₀)) / r) x₀ -
          ((P.height i (c (x₀ +
              ℓ)) - P.height i ((P.cusp.collar i).toFun q₀)) / r - (P.height i (c x₀) - P.height i
                  ((P.cusp.collar i).toFun q₀)) / r) / ℓ| <
          γ) ∧
      (∃ xp xm : W.Carrier, r⁻¹ * (riemannianEDistOf g xp ((P.cusp.collar i).toFun q₀)).toReal < 1 ∧
        r⁻¹ * (riemannianEDistOf g xm ((P.cusp.collar i).toFun q₀)).toReal < 1 ∧
        |(P.height i xp - P.height i ((P.cusp.collar i).toFun q₀)) / r - 1| < γ ∧
            |(P.height i xm - P.height i ((P.cusp.collar i).toFun q₀)) / r + 1| < γ) ∧
      ∀ x : W.Carrier, r⁻¹ * (riemannianEDistOf g x ((P.cusp.collar i).toFun q₀)).toReal < 1 →
        |(P.height i x - P.height i ((P.cusp.collar i).toFun q₀)) / r| < 1 + γ :=
  (P.cusp.collar i).of_contract hK (P.cusp.collar i).delta_nonneg
    (by linarith [P.threshold]) P.tolerance_pos hε (P.contMDiff_height i) (P.height_contract i)

end BoundaryCollar

structure BoundaryCollarWithProductOrSeparation (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (w₀ ε : ℝ)
    extends BoundaryCollar W g K A w₀ ε where
  alternative : (∃ (i j : Fin cusp.count), i ≠ j ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
        (∀ p, D p ∈ cusp.component i ↔ p.2.1 = 0) ∧ ∀ p, D p ∈ cusp.component j ↔ p.2.1 = 1) ∨
    ∀ i j : Fin cusp.count, i ≠ j →
      Disjoint ((cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      Disjoint {x | level i x ≤ 90} {y | level j y ≤ 90} ∧
      ∀ x y, level i x ≤ 90 → level j y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y
  adapted : ∀ i : Fin cusp.count,
    ∀ (β γ L r : ℝ) (q₀ : CuspHalfSpace) (hr : 0 < r), 0 < β → β < γ → γ < 1 → 0 ≤ L →
      w₀ ≤ β ^ 2 / 1000 → ε ≤ β ^ 2 / 1000 → r ≤ β ^ 3 / (2000 * (1 + L)) →
      2 ≤ q₀.2.val 0 → q₀.2.val 0 ≤ 98 → 5 ≤ height i ((cusp.collar i).toFun q₀) →
          height i ((cusp.collar i).toFun q₀) ≤ 95 →
      @HasEuclideanSplitting.{u, 0} W.Carrier
          ((inducedMetricSpace g).rescale r⁻¹ (inv_pos.mpr hr)) ((cusp.collar i).toFun q₀) 1 β ∧
      (∀ x x' : W.Carrier,
        r⁻¹ * (riemannianEDistOf g x ((cusp.collar i).toFun q₀)).toReal ≤ β⁻¹ + β + L →
        r⁻¹ * (riemannianEDistOf g x' ((cusp.collar i).toFun q₀)).toReal ≤ β⁻¹ + β + L →
        (1 - β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal) ≤
            Real.sqrt (((height i x - height i ((cusp.collar i).toFun q₀)) / r -
                (height i x' - height i ((cusp.collar i).toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) *
                  (riemannianEDistOf (cusp.collar i).cusp.torusMetric
                (invFunOn (cusp.collar i).toFun cuspDomain x).1
                (invFunOn (cusp.collar i).toFun cuspDomain x').1).toReal) ^ 2) ∧
          Real.sqrt (((height i x - height i ((cusp.collar i).toFun q₀)) / r -
              (height i x' - height i ((cusp.collar i).toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) *
                  (riemannianEDistOf (cusp.collar i).cusp.torusMetric
                (invFunOn (cusp.collar i).toFun cuspDomain x).1
                (invFunOn (cusp.collar i).toFun cuspDomain x').1).toReal) ^ 2) ≤
            (1 + β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ x x' : W.Carrier, r⁻¹ * (riemannianEDistOf g x ((cusp.collar i).toFun q₀)).toReal < 1 →
        r⁻¹ * (riemannianEDistOf g x' ((cusp.collar i).toFun q₀)).toReal < 1 →
        |(height i x - height i ((cusp.collar i).toFun q₀)) / r - (height i x' - height i
            ((cusp.collar i).toFun q₀)) / r| ≤
          (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ (c : ℝ → W.Carrier) (x₀ ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 + γ⁻¹ →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ p ∈ cuspDomain, 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 98 ∧
          (cusp.collar i).toFun p = c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ r ^ 2) →
        |deriv (fun t => (height i (c t) - height i ((cusp.collar i).toFun q₀)) / r) x₀ -
          ((height i (c (x₀ +
              ℓ)) - height i ((cusp.collar i).toFun q₀)) / r - (height i (c x₀) - height i
                  ((cusp.collar i).toFun q₀)) / r) / ℓ| <
          γ) ∧
      (∃ xp xm : W.Carrier, r⁻¹ * (riemannianEDistOf g xp ((cusp.collar i).toFun q₀)).toReal < 1 ∧
        r⁻¹ * (riemannianEDistOf g xm ((cusp.collar i).toFun q₀)).toReal < 1 ∧
        |(height i xp - height i ((cusp.collar i).toFun q₀)) / r - 1| < γ ∧
            |(height i xm - height i ((cusp.collar i).toFun q₀)) / r + 1| < γ) ∧
      ∀ x : W.Carrier, r⁻¹ * (riemannianEDistOf g x ((cusp.collar i).toFun q₀)).toReal < 1 →
        |(height i x - height i ((cusp.collar i).toFun q₀)) / r| < 1 + γ

namespace BoundaryCollarWithProductOrSeparation

variable {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

def ofCollar (P : BoundaryCollar W g K A w₀ ε) (hK : 1 ≤ K) (hε : ε ≤ 1 / 1000) :
    BoundaryCollarWithProductOrSeparation W g K A w₀ ε where
  toBoundaryCollar := P
  alternative := P.product_or_retained_disjoint hK (by linarith)
  adapted := P.adapted_coordinate hK hε

theorem nonempty_of_premises (P : BoundaryCollapsePremises W g K A w₀) (hK : 2 ≤ K)
    (hw : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    Nonempty (BoundaryCollarWithProductOrSeparation W g K A w₀ ε) :=
  ⟨ofCollar (BoundaryCollar.ofPremises P hK hw hε (by linarith)) (by omega) hε1⟩

end BoundaryCollarWithProductOrSeparation

end DifferentialGeometry.Geometry.Collapse
