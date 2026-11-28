module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.ChartC1Approximation

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

omit [CompleteSpace E] in
theorem exists_c1_of_flat_const_nhds_endpoints
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop ∧
      (∀ n, alpha n =ᶠ[𝓝 a] fun _ ↦ gamma a) ∧
      (∀ n, alpha n =ᶠ[𝓝 b] fun _ ↦ gamma b) := by
  exact exists_contMDiff_approximation_of_chart_partition a b t htmono ht0 htlast p gamma
    (fun i => (uLim i).toFun) hsrcLim hrepLim K hKc hKtar v hvC1 hvleft hvright hvzero hvlast hvK huLimK hvlim

omit [CompleteSpace E] in
theorem exists_c1_of_flat
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop := by
  obtain ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform, _, _⟩ :=
    exists_c1_of_flat_const_nhds_endpoints a b t htmono ht0 htlast p gamma uLim
      hsrcLim hrepLim K hKc hKtar v hvC1 hvleft hvright hvzero hvlast hvK huLimK hvlim
  exact ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform⟩

end DifferentialGeometry.Analysis.Parabolic

end
