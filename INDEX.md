# Theorem and definition index

Follow a file link to the proof or definition, or **Type** to the output printed by Lean. The letter labels refer to the individual manuscripts. An entry with a helper lemma identifies a proof step, and the surrounding argument may use additional lemmas.

The [Lean transcript](reports/signatures.log) prints signatures with implicit hypotheses and unfolds the selected definitions. The [complete source map](reports/source-map.tsv) lists the 778 project modules in build order. See the [review notes](REVIEW.md) for differences between the papers and the checked statements.

<a id="criteria"></a>

## [Entropy criteria for biased Bernoulli convolutions and random series with algebraic contraction](pdf/criteria.pdf)

[Article source](sources/criteria/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. Absolute continuity | `Astra.RandomSeries.absolute_continuity` | [YPublic · 41](lean/Renyi/YPublic.lean#L41) · [Type](reports/signatures.log#L1)
A. Singularity including equality | `Astra.RandomSeries.singularity` | [YPublic · 45](lean/Renyi/YPublic.lean#L45) · [Type](reports/signatures.log#L7)
A. Square integrability | `Astra.RandomSeries.square_integrability` | [YPublic · 49](lean/Renyi/YPublic.lean#L49) · [Type](reports/signatures.log#L13)
A. Improvement above order two | `Astra.RandomSeries.beyond_two` | [YPublic · 57](lean/Renyi/YPublic.lean#L57) · [Type](reports/signatures.log#L18)
A. Positive binary non-Salem case | `Astra.Overlap.classification` | [Statements · 24](lean/Overlap/Statements.lean#L24) · [Type](reports/signatures.log#L24)
B. Openness at every finite exponent | `Astra.RandomSeries.improve` | [YPublic · 28](lean/Renyi/YPublic.lean#L28) · [Type](reports/signatures.log#L31)
B. Strict necessary condition | `Astra.RandomSeries.moment_necessary` | [YPublic · 53](lean/Renyi/YPublic.lean#L53) · [Type](reports/signatures.log#L36)
B. Sufficient condition above two | `Astra.Regularity.higher_of_entropy` | [CHigher · 57](lean/Renyi/CHigher.lean#L57) · [Type](reports/signatures.log#L42)
B. Sufficient condition for continuity | `Astra.Regularity.continuous_of_entropy` | [CWhole · 49](lean/Renyi/CWhole.lean#L49) · [Type](reports/signatures.log#L47)
Definition of an Lᵠ density | `Astra.Renyi.HasDensityIn` | [Density · 18](lean/Renyi/Density.lean#L18) · [Type](reports/signatures.log#L52)
Spacing forces a strict deficit | `Astra.Spacing.entropy_drop` | [WDrop · 45](lean/Renyi/WDrop.lean#L45) · [Type](reports/signatures.log#L56)
Arbitrarily close nonmergeable sums | `Astra.Spacing.close_apart` | [WNever · 46](lean/Renyi/WNever.lean#L46) · [Type](reports/signatures.log#L59)
Square test with logarithmic weights | `Astra.Square.square_and_log` | [SqReal · 32](lean/Renyi/SqReal.lean#L32) · [Type](reports/signatures.log#L65)
Weighted Fourier moments | `Astra.Regularity.fourier_moments` | [CWeights · 69](lean/Renyi/CWeights.lean#L69) · [Type](reports/signatures.log#L70)
Boundary examples at every finite order above one | `Astra.Orders.full_dimension_rough` | [OExamples · 53](lean/Renyi/OExamples.lean#L53) · [Type](reports/signatures.log#L76)
Square boundary at two thirds | `Astra.Orders.square_boundary` | [OExamples · 58](lean/Renyi/OExamples.lean#L58) · [Type](reports/signatures.log#L83)
Bias 141/1000 at two thirds | `Astra.Renyi.binary_141` | [Witness · 44](lean/Renyi/Witness.lean#L44) · [Type](reports/signatures.log#L87)
Sixth power at two thirds | `Astra.Regularity.sixth_two_thirds` | [CExamples · 52](lean/Renyi/CExamples.lean#L52) · [Type](reports/signatures.log#L89)
Third power at three fifths | `Astra.Regularity.third_three_fifths` | [CExamples · 58](lean/Renyi/CExamples.lean#L58) · [Type](reports/signatures.log#L91)
Distribution of the binary sum | `Astra.Overlap.distribution` | [Statements · 12](lean/Overlap/Statements.lean#L12) · [Type](reports/signatures.log#L93)
Binary Shannon rate | `Astra.Overlap.h` | [Statements · 22](lean/Overlap/Statements.lean#L22) · [Type](reports/signatures.log#L97)

<a id="fourier"></a>

## [Fourier decay of algebraic Bernoulli convolutions](pdf/fourier.pdf)

[Article source](sources/fourier/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. Rapid logarithmic decay classification | `Astra.sahlsten` | [Sahlsten · 52](lean/Astra/Sahlsten.lean#L52) · [Type](reports/signatures.log#L99)
A. Bundled classification | `Astra.non_salem_classification` | [Sahlsten · 34](lean/Astra/Sahlsten.lean#L34) · [Type](reports/signatures.log#L106)
Definition of rapid decay | `Astra.FastDecay` | [Question · 18](lean/Astra/Question.lean#L18) · [Type](reports/signatures.log#L108)
Definition of the classification | `Astra.NonSalemClassification` | [Question · 57](lean/Astra/Question.lean#L57) · [Type](reports/signatures.log#L110)
Definition of a Pisot number | `Astra.IsPisot` | [RootTests · 12](lean/Astra/RootTests.lean#L12) · [Type](reports/signatures.log#L114)
Definition of a Salem number | `Astra.IsSalem` | [RootTests · 15](lean/Astra/RootTests.lean#L15) · [Type](reports/signatures.log#L116)
B. Many deviations | `Astra.Fourier.AlgBase.many` | [Sahlsten · 22](lean/Astra/Sahlsten.lean#L22) · [Type](reports/signatures.log#L118)
Quantifiers for the deviation count | `Astra.Fourier.ManyDeviations` | [SparseGoal · 21](lean/Astra/SparseGoal.lean#L21) · [Type](reports/signatures.log#L120)
C. Sparse approximations | `Astra.Sparse.sparse_curve` | [SparseCurve · 57](lean/Astra/SparseCurve.lean#L57) · [Type](reports/signatures.log#L125)
Quantifiers for the sparse estimate | `Astra.Fourier.SparseCurve` | [SparseGoal · 25](lean/Astra/SparseGoal.lean#L25) · [Type](reports/signatures.log#L127)
Pisot obstruction | `Astra.pisot_nondecay` | [Pisot · 135](lean/Astra/Pisot.lean#L135) · [Type](reports/signatures.log#L138)
Dyadic exception | `Astra.rapid_dyadic` | [Dyadic · 39](lean/Astra/Dyadic.lean#L39) · [Type](reports/signatures.log#L141)
Mahler measure input | `Astra.mahler_gap` | [Classification · 24](lean/Astra/Classification.lean#L24) · [Type](reports/signatures.log#L143)
From deviations to the Fourier estimate | `Astra.Fourier.fast_of_many` | [ManyToFast · 11](lean/Astra/ManyToFast.lean#L11) · [Type](reports/signatures.log#L146)
Irreducible common factor | `Astra.Fourier.common_factor` | [CommonFactor · 45](lean/Astra/CommonFactor.lean#L45) · [Type](reports/signatures.log#L149)
Polynomial congruence | `Astra.Fourier.liftGoal` | [Lifting · 195](lean/Astra/Lifting.lean#L195) · [Type](reports/signatures.log#L151)
Arithmetic estimates assembled | `Astra.Fourier.sparseCore_of_goals` | [CombineAuxA · 48](lean/Astra/CombineAuxA.lean#L48) · [Type](reports/signatures.log#L153)

<a id="spectrum"></a>

## [Exact sums and Rényi dimensions of homogeneous self-similar measures](pdf/spectrum.pdf)

[Article source](sources/spectrum/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. All orders | `Astra.RandomSeries.spectrum` | [FullSpectrum · 19](lean/Renyi/FullSpectrum.lean#L19) · [Type](reports/signatures.log#L159)
B. Uniform finite-block approximation | `Astra.RandomSeries.uniform_estimate` | [FiniteSpectrum · 75](lean/Renyi/FiniteSpectrum.lean#L75) · [Type](reports/signatures.log#L163)
C. Concentration | `Astra.RandomSeries.concentration` | [FullSpectrum · 25](lean/Renyi/FullSpectrum.lean#L25) · [Type](reports/signatures.log#L167)
C. Exact dimensionality | `Astra.RandomSeries.exact_dimension` | [FullSpectrum · 33](lean/Renyi/FullSpectrum.lean#L33) · [Type](reports/signatures.log#L172)
Random series law | `Astra.RandomSeries.distribution` | [Statement · 18](lean/Renyi/Statement.lean#L18) · [Type](reports/signatures.log#L177)
Exact entropy profile | `Astra.RandomSeries.profile` | [SpectrumStatement · 37](lean/Renyi/SpectrumStatement.lean#L37) · [Type](reports/signatures.log#L182)
Harmonic interpolation | `Astra.RandomSeries.harmonic` | [SpectrumStatement · 16](lean/Renyi/SpectrumStatement.lean#L16) · [Type](reports/signatures.log#L185)
Transformation of the entropy profile | `Astra.RandomSeries.transform` | [SpectrumStatement · 23](lean/Renyi/SpectrumStatement.lean#L23) · [Type](reports/signatures.log#L191)
All-orders statement | `Astra.RandomSeries.SpectrumFormula` | [SpectrumStatement · 60](lean/Renyi/SpectrumStatement.lean#L60) · [Type](reports/signatures.log#L193)
Dimension by order | `Astra.RandomSeries.AtOrder` | [SpectrumStatement · 47](lean/Renyi/SpectrumStatement.lean#L47) · [Type](reports/signatures.log#L202)
Quantitative convolution step | `Astra.Orders.Slope.young` | [OYoung · 76](lean/Renyi/OYoung.lean#L76) · [Type](reports/signatures.log#L207)
Information at later scales | `Astra.Free.Test.check` | [FTest · 51](lean/Renyi/FTest.lean#L51) · [Type](reports/signatures.log#L211)
High orders without separation | `Astra.Free.exact_rate` | [FRate · 68](lean/Renyi/FRate.lean#L68) · [Type](reports/signatures.log#L218)
Low orders | `Astra.Low.exact_rate` | [LRate · 36](lean/Renyi/LRate.lean#L36) · [Type](reports/signatures.log#L222)
Strict low-order comparison | `Astra.RandomSeries.low_strict` | [RVStrict · 30](lean/Renyi/RVStrict.lean#L30) · [Type](reports/signatures.log#L226)
Purely imaginary contraction | `Astra.RandomSeries.axis_spectrum` | [PlaneFull · 42](lean/Renyi/PlaneFull.lean#L42) · [Type](reports/signatures.log#L232)
Scope of the planar formula | `Astra.RandomSeries.AxisFormula` | [PlaneStatement · 20](lean/Renyi/PlaneStatement.lean#L20) · [Type](reports/signatures.log#L236)
Planar exact dimensionality | `Astra.RandomSeries.axis_exact` | [PlaneFull · 53](lean/Renyi/PlaneFull.lean#L53) · [Type](reports/signatures.log#L242)
Planar concentration | `Astra.RandomSeries.axis_concentration` | [PlaneFull · 45](lean/Renyi/PlaneFull.lean#L45) · [Type](reports/signatures.log#L248)
Finite-block entropy at each order | `Astra.RandomSeries.entropy` | [SpectrumStatement · 33](lean/Renyi/SpectrumStatement.lean#L33) · [Type](reports/signatures.log#L254)
Definition of concentration | `Astra.RandomSeries.Concentrates` | [SpectrumStatement · 55](lean/Renyi/SpectrumStatement.lean#L55) · [Type](reports/signatures.log#L259)
Law on the complex plane | `Astra.RandomSeries.complexLaw` | [PlaneStatement · 13](lean/Renyi/PlaneStatement.lean#L13) · [Type](reports/signatures.log#L268)

<a id="thirds"></a>

## [Continuous densities for Bernoulli convolutions at two thirds](pdf/thirds.pdf)

[Article source](sources/thirds/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. Fourier powers at two thirds | `Astra.Translate.two_thirds_power` | [XInterval · 34](lean/Renyi/XInterval.lean#L34) · [Type](reports/signatures.log#L272)
A. Bias interval | `Astra.Translate.bias_interval` | [XInterval · 52](lean/Renyi/XInterval.lean#L52) · [Type](reports/signatures.log#L275)
B. Nonconcentration for a family of functions | `Astra.Dyad.Family.no_concentration` | [DPeak · 31](lean/Renyi/DPeak.lean#L31) · [Type](reports/signatures.log#L287)
B. Uniform version | `Astra.Dyad.Family.uniform` | [DPeak · 39](lean/Renyi/DPeak.lean#L39) · [Type](reports/signatures.log#L290)
Polynomial identity | `Astra.Dyad.Cert.certificate` | [XCheck · 74](lean/Renyi/XCheck.lean#L74) · [Type](reports/signatures.log#L293)
Polynomial positivity | `Astra.Dyad.Cert.check` | [XCheck · 80](lean/Renyi/XCheck.lean#L80) · [Type](reports/signatures.log#L297)
Transfer estimate | `Astra.Dyad.Cert.cert_transfer` | [XConcrete · 34](lean/Renyi/XConcrete.lean#L34) · [Type](reports/signatures.log#L300)
Arbitrary translates | `Astra.Dyad.Cert.explicit_translated` | [XConcrete · 45](lean/Renyi/XConcrete.lean#L45) · [Type](reports/signatures.log#L305)
Early cut | `Astra.Translate.cutoff_of_vertical` | [RCutoff · 57](lean/Renyi/RCutoff.lean#L57) · [Type](reports/signatures.log#L307)
Geometric shells | `Astra.Translate.shells` | [RUniform · 79](lean/Renyi/RUniform.lean#L79) · [Type](reports/signatures.log#L311)
Precise Fourier and density conclusion | `Astra.Translate.Strong` | [RTwoThirds · 28](lean/Renyi/RTwoThirds.lean#L28) · [Type](reports/signatures.log#L317)
Bounded continuous density | `Astra.Regularity.RapidDensity` | [RegularStatement · 17](lean/Renyi/RegularStatement.lean#L17) · [Type](reports/signatures.log#L325)
Continuity estimate | `Astra.Regularity.RapidModulus` | [RegularStatement · 10](lean/Renyi/RegularStatement.lean#L10) · [Type](reports/signatures.log#L327)
Weighted transform | `Astra.Regularity.RapidFourier` | [RegularStatement · 21](lean/Renyi/RegularStatement.lean#L21) · [Type](reports/signatures.log#L329)

<a id="prefixes"></a>

## [Counting prefixes of expansions with exact overlaps](pdf/prefixes.pdf)

[Article source](sources/prefixes/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. Two binary growth rates | `Astra.Fibres.beta_counts` | [FiBeta · 37](lean/Renyi/FiBeta.lean#L37) · [Type](reports/signatures.log#L333)
A. Exact condition for a strict gap | `Astra.Fibres.beta_gain` | [FiCollision · 57](lean/Renyi/FiCollision.lean#L57) · [Type](reports/signatures.log#L345)
A. No finite collisions | `Astra.Fibres.beta_distinct` | [FiBeta · 56](lean/Renyi/FiBeta.lean#L56) · [Type](reports/signatures.log#L349)
B. Both weighted limits | `Astra.Fibres.pressures` | [FiNames · 73](lean/Renyi/FiNames.lean#L73) · [Type](reports/signatures.log#L353)
B. Binary range for either sign | `Astra.Fibres.signed_pressures` | [FiExamples · 34](lean/Renyi/FiExamples.lean#L34) · [Type](reports/signatures.log#L366)
C. Local dimension under length sampling | `Astra.RandomSeries.length_dimension` | [RVLength · 52](lean/Renyi/RVLength.lean#L52) · [Type](reports/signatures.log#L379)
C. Order-one growth | `Astra.Fibres.growth_one` | [FiOne · 16](lean/Renyi/FiOne.lean#L16) · [Type](reports/signatures.log#L387)
D. Zero growth and separation | `Astra.Fibres.boundary` | [FiBorder · 57](lean/Renyi/FiBorder.lean#L57) · [Type](reports/signatures.log#L392)
D. Full range for distinct counts | `Astra.Fibres.count_full` | [FiBorder · 82](lean/Renyi/FiBorder.lean#L82) · [Type](reports/signatures.log#L398)
Compatible values | `Astra.Fibres.prefixes` | [FiSelect · 25](lean/Renyi/FiSelect.lean#L25) · [Type](reports/signatures.log#L405)
Compatible words | `Astra.Fibres.words` | [FiWords · 61](lean/Renyi/FiWords.lean#L61) · [Type](reports/signatures.log#L409)
Existence of an infinite continuation | `Astra.Fibres.word_iff` | [FiNames · 22](lean/Renyi/FiNames.lean#L22) · [Type](reports/signatures.log#L413)
Value partition sum | `Astra.Fibres.Z` | [FiPartition · 21](lean/Renyi/FiPartition.lean#L21) · [Type](reports/signatures.log#L417)
Word partition sum | `Astra.Fibres.wordZ` | [FiWords · 64](lean/Renyi/FiWords.lean#L64) · [Type](reports/signatures.log#L420)
Growth function | `Astra.Fibres.growth` | [FiOptimum · 15](lean/Renyi/FiOptimum.lean#L15) · [Type](reports/signatures.log#L423)
Bound on short lists | `Astra.Fibres.miss` | [FiRank · 30](lean/Renyi/FiRank.lean#L30) · [Type](reports/signatures.log#L425)
Many typical values | `Astra.Fibres.many` | [FiMany · 30](lean/Renyi/FiMany.lean#L30) · [Type](reports/signatures.log#L433)
Many large masses | `Astra.Fibres.heavy_lower` | [FiAll · 60](lean/Renyi/FiAll.lean#L60) · [Type](reports/signatures.log#L442)
Quantitative gain | `Astra.Fibres.multiplicity_bound` | [FiGain · 33](lean/Renyi/FiGain.lean#L33) · [Type](reports/signatures.log#L449)
Permanent separation of two nodes | `Astra.Many.persistent` | [Classification · 58](lean/Many/Classification.lean#L58) · [Type](reports/signatures.log#L455)
Strict surplus for positive ratios | `Astra.Fibres.interval_surplus` | [FiMeet · 58](lean/Renyi/FiMeet.lean#L58) · [Type](reports/signatures.log#L458)
Strict surplus for either sign | `Astra.Fibres.signed_surplus` | [FiSigned · 48](lean/Renyi/FiSigned.lean#L48) · [Type](reports/signatures.log#L461)
Base three halves | `Astra.Fibres.three_halves` | [FiExamples · 22](lean/Renyi/FiExamples.lean#L22) · [Type](reports/signatures.log#L465)
Square root of the golden ratio | `Astra.Fibres.TestCase.two_rates` | [FiGoldenCount · 54](lean/Renyi/FiGoldenCount.lean#L54) · [Type](reports/signatures.log#L470)
Biased binary length sampling | `Astra.Scenery.biased_length` | [RVBinaryLength · 37](lean/Renyi/RVBinaryLength.lean#L37) · [Type](reports/signatures.log#L480)
Counterexample at five sixths | `Astra.Scenery.five_sixths` | [RVWindow · 56](lean/Renyi/RVWindow.lean#L56) · [Type](reports/signatures.log#L486)
Range for that counterexample | `Astra.Scenery.strict_window` | [RVWindow · 29](lean/Renyi/RVWindow.lean#L29) · [Type](reports/signatures.log#L488)
Optimized pressure | `Astra.Fibres.optimum` | [FiDual · 15](lean/Renyi/FiDual.lean#L15) · [Type](reports/signatures.log#L491)
Word growth function | `Astra.Fibres.wordGrowth` | [FiWordLimit · 25](lean/Renyi/FiWordLimit.lean#L25) · [Type](reports/signatures.log#L493)
Free energy of exact sums | `Astra.Multifractal.freeEnergy` | [MFBlocks · 16](lean/Renyi/MFBlocks.lean#L16) · [Type](reports/signatures.log#L498)
Expandable words in the binary convention | `Astra.Fibres.betaWords` | [FiDigits · 19](lean/Renyi/FiDigits.lean#L19) · [Type](reports/signatures.log#L500)
Expandable values in the binary convention | `Astra.Fibres.betaSums` | [FiDigits · 27](lean/Renyi/FiDigits.lean#L27) · [Type](reports/signatures.log#L502)
Precise counterexample statement | `Astra.Scenery.StrictWindow` | [RVWindow · 22](lean/Renyi/RVWindow.lean#L22) · [Type](reports/signatures.log#L504)
Length-sampling convention | `Astra.Scenery.Access` | [RVPoint · 16](lean/Renyi/RVPoint.lean#L16) · [Type](reports/signatures.log#L513)

<a id="geometry"></a>

## [Local dimensions and level sets of homogeneous self-similar measures](pdf/geometry.pdf)

[Article source](sources/geometry/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. All levels in the subcritical range | `Astra.RandomSeries.subcritical_spectrum` | [MFEndpoints · 59](lean/Renyi/MFEndpoints.lean#L59) · [Type](reports/signatures.log#L515)
B. Possible missing interval | `Astra.RandomSeries.spectrum_or_interior` | [MFEndpoints · 41](lean/Renyi/MFEndpoints.lean#L41) · [Type](reports/signatures.log#L522)
B. At most one exceptional order | `Astra.RandomSeries.at_most_one_exception` | [MFUniqueOrder · 34](lean/Renyi/MFUniqueOrder.lean#L34) · [Type](reports/signatures.log#L538)
B. Below the minimum | `Astra.RandomSeries.empty_below_minimum` | [MFEndpoints · 33](lean/Renyi/MFEndpoints.lean#L33) · [Type](reports/signatures.log#L542)
B. Minimum attained | `Astra.RandomSeries.minimum_level` | [MFEndpoints · 66](lean/Renyi/MFEndpoints.lean#L66) · [Type](reports/signatures.log#L547)
B. Endpoint at order zero | `Astra.RandomSeries.support_level` | [MFEndpoints · 76](lean/Renyi/MFEndpoints.lean#L76) · [Type](reports/signatures.log#L556)
B. Full-size level | `Astra.RandomSeries.full_size_level` | [RVSupportLevel · 54](lean/Renyi/RVSupportLevel.lean#L54) · [Type](reports/signatures.log#L561)
B. Support dimension | `Astra.RandomSeries.support_dimension` | [RVSupportLevel · 41](lean/Renyi/RVSupportLevel.lean#L41) · [Type](reports/signatures.log#L566)
Local dimension level | `Astra.Multifractal.level` | [MFMass · 13](lean/Renyi/MFMass.lean#L13) · [Type](reports/signatures.log#L571)
Metric pressure | `Astra.RandomSeries.pressure` | [Multifractal · 16](lean/Renyi/Multifractal.lean#L16) · [Type](reports/signatures.log#L577)
Transform of the pressure | `Astra.Multifractal.spectrumValue` | [MFRange · 18](lean/Renyi/MFRange.lean#L18) · [Type](reports/signatures.log#L581)
Nonempty level of given dimension | `Astra.RandomSeries.realizes` | [MFBoundary · 16](lean/Renyi/MFBoundary.lean#L16) · [Type](reports/signatures.log#L583)
Measure witnessing the lower bound | `Astra.RandomSeries.level_witness` | [MFPublic · 35](lean/Renyi/MFPublic.lean#L35) · [Type](reports/signatures.log#L585)
Upper bound via moments | `Astra.RandomSeries.level_upper` | [MFPublic · 53](lean/Renyi/MFPublic.lean#L53) · [Type](reports/signatures.log#L590)
Minimum exponent | `Astra.RandomSeries.minExponent` | [MFEndpoints · 16](lean/Renyi/MFEndpoints.lean#L16) · [Type](reports/signatures.log#L598)
Right endpoint | `Astra.RandomSeries.supportExponent` | [MFEndpoints · 20](lean/Renyi/MFEndpoints.lean#L20) · [Type](reports/signatures.log#L602)
Metric pressure formula | `Astra.Multifractal.metricPressure` | [MFShape · 20](lean/Renyi/MFShape.lean#L20) · [Type](reports/signatures.log#L605)

<a id="process"></a>

## [Local dimension and entropy of random series with dependent digits](pdf/process.pdf)

[Article source](sources/process/main.tex) · [All papers](README.md) · [Verification](VERIFICATION.md)

Result or definition | Lean name | Source and statement
---|---|---
A. Pointwise entropy and dimension | `Astra.Stationary.pointwise` | [MSigned · 52](lean/Renyi/MSigned.lean#L52) · [Type](reports/signatures.log#L607)
A. Convergence in mean | `Astra.Stationary.mean` | [MMean · 84](lean/Renyi/MMean.lean#L84) · [Type](reports/signatures.log#L611)
A. Ergodic case | `Astra.Stationary.ergodic` | [MErgodic · 69](lean/Renyi/MErgodic.lean#L69) · [Type](reports/signatures.log#L615)
A. Infimum of finite entropies | `Astra.Stationary.rate_infimum` | [MCertificate · 61](lean/Renyi/MCertificate.lean#L61) · [Type](reports/signatures.log#L619)
B. Finite moments above one | `Astra.Stationary.moments` | [NSigned · 72](lean/Renyi/NSigned.lean#L72) · [Type](reports/signatures.log#L624)
B. Maximum mass | `Astra.Stationary.peaks` | [NPeak · 79](lean/Renyi/NPeak.lean#L79) · [Type](reports/signatures.log#L629)
C. Two-sided finite estimate | `Astra.Stationary.finite_estimate` | [MEstimates · 62](lean/Renyi/MEstimates.lean#L62) · [Type](reports/signatures.log#L633)
Information of the exact sums | `Astra.Stationary.information` | [StationaryStatement · 23](lean/Renyi/StationaryStatement.lean#L23) · [Type](reports/signatures.log#L647)
Almost sure statement | `Astra.Stationary.PointwiseFormula` | [StationaryStatement · 38](lean/Renyi/StationaryStatement.lean#L38) · [Type](reports/signatures.log#L651)
Convergence in mean statement | `Astra.Stationary.MeanFormula` | [StationaryStatement · 44](lean/Renyi/StationaryStatement.lean#L44) · [Type](reports/signatures.log#L659)
Ergodic statement | `Astra.Stationary.ErgodicFormula` | [StationaryStatement · 49](lean/Renyi/StationaryStatement.lean#L49) · [Type](reports/signatures.log#L667)
Dependence bound at a cut | `Astra.Stationary.CutBound` | [CutStatement · 11](lean/Renyi/CutStatement.lean#L11) · [Type](reports/signatures.log#L676)
Subexponential cost | `Astra.Stationary.LightCuts` | [CutStatement · 18](lean/Renyi/CutStatement.lean#L18) · [Type](reports/signatures.log#L684)
Moment statement | `Astra.Stationary.DimensionFormula` | [CutStatement · 28](lean/Renyi/CutStatement.lean#L28) · [Type](reports/signatures.log#L691)
Endpoint statement | `Astra.Stationary.PeakFormula` | [PeakStatement · 12](lean/Renyi/PeakStatement.lean#L12) · [Type](reports/signatures.log#L704)
Information convergence | `Astra.Stationary.Code.information_limit` | [MShannon · 41](lean/Renyi/MShannon.lean#L41) · [Type](reports/signatures.log#L713)
Local dimension convention | `Astra.Stationary.LocalDimension` | [StationaryStatement · 33](lean/Renyi/StationaryStatement.lean#L33) · [Type](reports/signatures.log#L717)

