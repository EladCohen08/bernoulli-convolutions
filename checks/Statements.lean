import Audit

/- Queries only. No proof module imports this file. -/

-- Entropy tests for densities of algebraic random series
#check Astra.RandomSeries.absolute_continuity
#print axioms Astra.RandomSeries.absolute_continuity
#check Astra.RandomSeries.singularity
#print axioms Astra.RandomSeries.singularity
#check Astra.RandomSeries.square_integrability
#print axioms Astra.RandomSeries.square_integrability
#check Astra.RandomSeries.beyond_two
#print axioms Astra.RandomSeries.beyond_two
#check Astra.Overlap.classification
#print axioms Astra.Overlap.classification
#check Astra.RandomSeries.improve
#print axioms Astra.RandomSeries.improve
#check Astra.RandomSeries.moment_necessary
#print axioms Astra.RandomSeries.moment_necessary
#check Astra.Regularity.higher_of_entropy
#print axioms Astra.Regularity.higher_of_entropy
#check Astra.Regularity.continuous_of_entropy
#print axioms Astra.Regularity.continuous_of_entropy
#print Astra.Renyi.HasDensityIn
#check Astra.Spacing.entropy_drop
#print axioms Astra.Spacing.entropy_drop
#check Astra.Spacing.close_apart
#print axioms Astra.Spacing.close_apart
#check Astra.Square.square_and_log
#print axioms Astra.Square.square_and_log
#check Astra.Regularity.fourier_moments
#print axioms Astra.Regularity.fourier_moments
#check Astra.Orders.full_dimension_rough
#print axioms Astra.Orders.full_dimension_rough
#check Astra.Orders.square_boundary
#print axioms Astra.Orders.square_boundary
#check Astra.Renyi.binary_141
#print axioms Astra.Renyi.binary_141
#check Astra.Regularity.sixth_two_thirds
#print axioms Astra.Regularity.sixth_two_thirds
#check Astra.Regularity.third_three_fifths
#print axioms Astra.Regularity.third_three_fifths
#print Astra.Overlap.distribution
#print Astra.Overlap.h

-- Fourier decay of algebraic Bernoulli convolutions
#check Astra.sahlsten
#print axioms Astra.sahlsten
#check Astra.non_salem_classification
#print axioms Astra.non_salem_classification
#print Astra.FastDecay
#print Astra.NonSalemClassification
#print Astra.IsPisot
#print Astra.IsSalem
#check Astra.Fourier.AlgBase.many
#print axioms Astra.Fourier.AlgBase.many
#print Astra.Fourier.ManyDeviations
#check Astra.Sparse.sparse_curve
#print axioms Astra.Sparse.sparse_curve
#print Astra.Fourier.SparseCurve
#check Astra.pisot_nondecay
#print axioms Astra.pisot_nondecay
#check Astra.rapid_dyadic
#print axioms Astra.rapid_dyadic
#check Astra.mahler_gap
#print axioms Astra.mahler_gap
#check Astra.Fourier.fast_of_many
#print axioms Astra.Fourier.fast_of_many
#check Astra.Fourier.common_factor
#print axioms Astra.Fourier.common_factor
#check Astra.Fourier.liftGoal
#print axioms Astra.Fourier.liftGoal
#check Astra.Fourier.sparseCore_of_goals
#print axioms Astra.Fourier.sparseCore_of_goals

-- Exact sums and the dimension spectrum of a random series
#check Astra.RandomSeries.spectrum
#print axioms Astra.RandomSeries.spectrum
#check Astra.RandomSeries.uniform_estimate
#print axioms Astra.RandomSeries.uniform_estimate
#check Astra.RandomSeries.concentration
#print axioms Astra.RandomSeries.concentration
#check Astra.RandomSeries.exact_dimension
#print axioms Astra.RandomSeries.exact_dimension
#print Astra.RandomSeries.distribution
#print Astra.RandomSeries.profile
#print Astra.RandomSeries.harmonic
#print Astra.RandomSeries.transform
#print Astra.RandomSeries.SpectrumFormula
#print Astra.RandomSeries.AtOrder
#check Astra.Orders.Slope.young
#print axioms Astra.Orders.Slope.young
#check Astra.Free.Test.check
#print axioms Astra.Free.Test.check
#check Astra.Free.exact_rate
#print axioms Astra.Free.exact_rate
#check Astra.Low.exact_rate
#print axioms Astra.Low.exact_rate
#check Astra.RandomSeries.low_strict
#print axioms Astra.RandomSeries.low_strict
#check Astra.RandomSeries.axis_spectrum
#print axioms Astra.RandomSeries.axis_spectrum
#print Astra.RandomSeries.AxisFormula
#check Astra.RandomSeries.axis_exact
#print axioms Astra.RandomSeries.axis_exact
#check Astra.RandomSeries.axis_concentration
#print axioms Astra.RandomSeries.axis_concentration
#print Astra.RandomSeries.entropy
#print Astra.RandomSeries.Concentrates
#print Astra.RandomSeries.complexLaw

-- Continuous densities at two thirds
#check Astra.Translate.two_thirds_power
#print axioms Astra.Translate.two_thirds_power
#check Astra.Translate.bias_interval
#print axioms Astra.Translate.bias_interval
#check Astra.Dyad.Family.no_concentration
#print axioms Astra.Dyad.Family.no_concentration
#check Astra.Dyad.Family.uniform
#print axioms Astra.Dyad.Family.uniform
#check Astra.Dyad.Cert.certificate
#print axioms Astra.Dyad.Cert.certificate
#check Astra.Dyad.Cert.check
#print axioms Astra.Dyad.Cert.check
#check Astra.Dyad.Cert.cert_transfer
#print axioms Astra.Dyad.Cert.cert_transfer
#check Astra.Dyad.Cert.explicit_translated
#print axioms Astra.Dyad.Cert.explicit_translated
#check Astra.Translate.cutoff_of_vertical
#print axioms Astra.Translate.cutoff_of_vertical
#check Astra.Translate.shells
#print axioms Astra.Translate.shells
#print Astra.Translate.Strong
#print Astra.Regularity.RapidDensity
#print Astra.Regularity.RapidModulus
#print Astra.Regularity.RapidFourier

-- Counting prefixes of expansions with exact overlaps
#check Astra.Fibres.beta_counts
#print axioms Astra.Fibres.beta_counts
#check Astra.Fibres.beta_gain
#print axioms Astra.Fibres.beta_gain
#check Astra.Fibres.beta_distinct
#print axioms Astra.Fibres.beta_distinct
#check Astra.Fibres.pressures
#print axioms Astra.Fibres.pressures
#check Astra.Fibres.signed_pressures
#print axioms Astra.Fibres.signed_pressures
#check Astra.RandomSeries.length_dimension
#print axioms Astra.RandomSeries.length_dimension
#check Astra.Fibres.growth_one
#print axioms Astra.Fibres.growth_one
#check Astra.Fibres.boundary
#print axioms Astra.Fibres.boundary
#check Astra.Fibres.count_full
#print axioms Astra.Fibres.count_full
#print Astra.Fibres.prefixes
#print Astra.Fibres.words
#check Astra.Fibres.word_iff
#print axioms Astra.Fibres.word_iff
#print Astra.Fibres.Z
#print Astra.Fibres.wordZ
#print Astra.Fibres.growth
#check Astra.Fibres.miss
#print axioms Astra.Fibres.miss
#check Astra.Fibres.many
#print axioms Astra.Fibres.many
#check Astra.Fibres.heavy_lower
#print axioms Astra.Fibres.heavy_lower
#check Astra.Fibres.multiplicity_bound
#print axioms Astra.Fibres.multiplicity_bound
#check Astra.Many.persistent
#print axioms Astra.Many.persistent
#check Astra.Fibres.interval_surplus
#print axioms Astra.Fibres.interval_surplus
#check Astra.Fibres.signed_surplus
#print axioms Astra.Fibres.signed_surplus
#check Astra.Fibres.three_halves
#print axioms Astra.Fibres.three_halves
#check Astra.Fibres.TestCase.two_rates
#print axioms Astra.Fibres.TestCase.two_rates
#check Astra.Scenery.biased_length
#print axioms Astra.Scenery.biased_length
#check Astra.Scenery.five_sixths
#print axioms Astra.Scenery.five_sixths
#check Astra.Scenery.strict_window
#print axioms Astra.Scenery.strict_window
#print Astra.Fibres.optimum
#print Astra.Fibres.wordGrowth
#print Astra.Multifractal.freeEnergy
#print Astra.Fibres.betaWords
#print Astra.Fibres.betaSums
#print Astra.Scenery.StrictWindow
#print Astra.Scenery.Access

-- Local dimensions and level sets of homogeneous random series
#check Astra.RandomSeries.subcritical_spectrum
#print axioms Astra.RandomSeries.subcritical_spectrum
#check Astra.RandomSeries.spectrum_or_interior
#print axioms Astra.RandomSeries.spectrum_or_interior
#check Astra.RandomSeries.at_most_one_exception
#print axioms Astra.RandomSeries.at_most_one_exception
#check Astra.RandomSeries.empty_below_minimum
#print axioms Astra.RandomSeries.empty_below_minimum
#check Astra.RandomSeries.minimum_level
#print axioms Astra.RandomSeries.minimum_level
#check Astra.RandomSeries.support_level
#print axioms Astra.RandomSeries.support_level
#check Astra.RandomSeries.full_size_level
#print axioms Astra.RandomSeries.full_size_level
#check Astra.RandomSeries.support_dimension
#print axioms Astra.RandomSeries.support_dimension
#print Astra.Multifractal.level
#print Astra.RandomSeries.pressure
#print Astra.Multifractal.spectrumValue
#print Astra.RandomSeries.realizes
#check Astra.RandomSeries.level_witness
#print axioms Astra.RandomSeries.level_witness
#check Astra.RandomSeries.level_upper
#print axioms Astra.RandomSeries.level_upper
#print Astra.RandomSeries.minExponent
#print Astra.RandomSeries.supportExponent
#print Astra.Multifractal.metricPressure

-- Exact sums and local dimension for dependent random series on the line
#check Astra.Stationary.pointwise
#print axioms Astra.Stationary.pointwise
#check Astra.Stationary.mean
#print axioms Astra.Stationary.mean
#check Astra.Stationary.ergodic
#print axioms Astra.Stationary.ergodic
#check Astra.Stationary.rate_infimum
#print axioms Astra.Stationary.rate_infimum
#check Astra.Stationary.moments
#print axioms Astra.Stationary.moments
#check Astra.Stationary.peaks
#print axioms Astra.Stationary.peaks
#check Astra.Stationary.finite_estimate
#print axioms Astra.Stationary.finite_estimate
#print Astra.Stationary.information
#print Astra.Stationary.PointwiseFormula
#print Astra.Stationary.MeanFormula
#print Astra.Stationary.ErgodicFormula
#print Astra.Stationary.CutBound
#print Astra.Stationary.LightCuts
#print Astra.Stationary.DimensionFormula
#print Astra.Stationary.PeakFormula
#check Astra.Stationary.Code.information_limit
#print axioms Astra.Stationary.Code.information_limit
#print Astra.Stationary.LocalDimension

