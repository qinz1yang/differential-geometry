module

public import DifferentialGeometry.External.DeGiorgi.WeakHarnack

@[expose] public section

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean

export DeGiorgi (NormalizedEllipticCoeff IsSupersolution)

export DeGiorgi (cCrossover' CCrossover' crossover_estimate
  crossover_estimate_unaveraged)

export DeGiorgi (weakHarnackP0 p₀_pos p₀_lt_one weakHarnackDecayExp
  CWeakHarnack weak_harnack)

end DifferentialGeometry.Analysis.Elliptic.Euclidean
