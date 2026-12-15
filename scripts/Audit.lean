module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of the libraries
-- this repository requires (`Phylogenetics`, `PhyloNetwork`, `Allman2011`, `Banos2019`), every
-- module of `Snaq/` and the Solution, but not the Challenges, which hold copies of the papers'
-- definitions under the libraries' names. Generate the lines with
--   { (cd .lake/packages/Phylogenetics && echo Phylogenetics.lean && find Phylogenetics -name '*.lean');
--     (cd .lake/packages/PhyloNetwork && echo PhyloNetwork.lean && find PhyloNetwork -name '*.lean');
--     (cd .lake/packages/Allman2011 && find Allman2011 -name '*.lean');
--     (cd .lake/packages/Banos2019 && find Banos2019 -name '*.lean');
--     find Snaq -name '*.lean'; echo Snaq/Solution.lean; } |
--     sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Allman2011.AppendixA
import all Allman2011.AppendixC.Ac1Classes
import all Allman2011.AppendixC.FiveTaxa
import all Allman2011.AppendixC.Shapes
import all Allman2011.AppendixC.StarOneSplit
import all Allman2011.AppendixC.Tables
import all Allman2011.AppendixC.TwoSplits
import all Allman2011.Basic.Algebra.BigOperators.Group.List
import all Allman2011.Basic.Analysis.SpecialFunctions.Exp
import all Allman2011.Basic.Data.Fin.Basic
import all Allman2011.Basic.Data.Finset.Basic
import all Allman2011.Basic.Data.Fintype.Sigma
import all Allman2011.Basic.Data.Nat.Bitwise
import all Allman2011.Basic.Order.Interval.Finset.Nat
import all Allman2011.Bridge
import all Allman2011.Defs
import all Allman2011.Discussion
import all Allman2011.External.Cayley1857.Shapes
import all Allman2011.External.Steel1992.Quartets
import all Allman2011.External.Tavare1984.Formula
import all Allman2011.FiveTaxa.Balanced
import all Allman2011.FiveTaxa.Basic
import all Allman2011.FiveTaxa.Caterpillar
import all Allman2011.FiveTaxa.Explanations
import all Allman2011.FiveTaxa.Lemma4
import all Allman2011.FiveTaxa.Pseudocaterpillar
import all Allman2011.FourTaxa.Analysis
import all Allman2011.FourTaxa.Formulas
import all Allman2011.FourTaxa.Proposition3
import all Allman2011.Identifiability.Corollary10
import all Allman2011.Identifiability.Corollary6
import all Allman2011.Identifiability.FiveTaxa.Binary
import all Allman2011.Identifiability.FiveTaxa.Classes
import all Allman2011.Identifiability.FiveTaxa.Common
import all Allman2011.Identifiability.Lemma5
import all Allman2011.Identifiability.Proposition8
import all Allman2011.Identifiability.Quartets
import all Allman2011.Identifiability.Theorem9
import all Allman2011.Introduction.Equation1
import all Allman2011.Introduction.Proposition1
import all Allman2011.Model
import all Allman2011.Nonbinary.FourTaxa
import all Allman2011.Nonbinary.Limits
import all Allman2011.Nonbinary.Proposition11
import all Allman2011.Nonbinary.Theorem9
import all Allman2011.Nonbinary.Triples
import all Allman2011.Nonbinary.Unrooted
import all Allman2011.Rootings.Proofs
import all Allman2011.Rootings.Statements
import all Allman2011.Rootings.Support
import all Banos2019.Basic.Algebra.BigOperators.Finprod
import all Banos2019.Basic.Data.Finset.Card
import all Banos2019.Basic.Data.Finset.Image
import all Banos2019.Basic.Data.Set.Card
import all Banos2019.Basic.Logic.EquivOfInjective
import all Banos2019.Basic.Logic.RelationAvoid
import all Banos2019.Basic.Logic.RelationSymm
import all Banos2019.Basic.MeasureTheory.SumCoordsNull
import all Banos2019.Basic.Order.FiniteTotal
import all Banos2019.Bridge.Examples
import all Banos2019.Bridge.Figures
import all Banos2019.Bridge.Generic
import all Banos2019.Bridge.Invariance
import all Banos2019.Bridge.Model
import all Banos2019.Bridge.Quartet
import all Banos2019.Bridge.Statements
import all Banos2019.Bridge.Suppress
import all Banos2019.Bridge.Unrooted
import all Banos2019.Coalescent
import all Banos2019.CycleProperty
import all Banos2019.Defs
import all Banos2019.External.AllmanDegnanRhodes2011.Basic
import all Banos2019.External.AllmanDegnanRhodes2011.Quartets
import all Banos2019.External.SempleSteel2003.Quartets
import all Banos2019.Identifiability
import all Banos2019.Identify.Blocks
import all Banos2019.Identify.BlocksFromS
import all Banos2019.Identify.Counterexample
import all Banos2019.Identify.CycleOrder
import all Banos2019.Identify.Generic
import all Banos2019.Identify.Glue
import all Banos2019.Identify.HybridBlock
import all Banos2019.Identify.InducedCycles
import all Banos2019.Identify.NonDegenerate
import all Banos2019.Identify.QuartetCycles
import all Banos2019.Identify.SameData
import all Banos2019.Identify.TildeBase
import all Banos2019.Identify.TildeCycle
import all Banos2019.Identify.TildeDefs
import all Banos2019.Identify.TildeInduction
import all Banos2019.Identify.TreeIso
import all Banos2019.Identify.TreeOfCycles
import all Banos2019.Identify.UnrootedCycles
import all Banos2019.Network.AncestralSuppress
import all Banos2019.Network.Contraction
import all Banos2019.Network.Cycle
import all Banos2019.Network.CycleFacts
import all Banos2019.Network.CycleMap
import all Banos2019.Network.DirectedPath
import all Banos2019.Network.Induced
import all Banos2019.Network.Path
import all Banos2019.Network.Proposition1
import all Banos2019.Network.Rooted
import all Banos2019.Network.SDPath
import all Banos2019.Network.Semidirected
import all Banos2019.Network.SemidirectedDesc
import all Banos2019.Network.Suppress
import all Banos2019.Network.SuppressIso
import all Banos2019.Network.SuppressMetric
import all Banos2019.Network.TrekArc
import all Banos2019.Network.TrekEdges
import all Banos2019.Quartet.CherryArc
import all Banos2019.Quartet.Concrete
import all Banos2019.Quartet.Conditioning
import all Banos2019.Quartet.Contract
import all Banos2019.Quartet.ContractCompose
import all Banos2019.Quartet.ContractComposeChain
import all Banos2019.Quartet.ContractCyclesUnrooted
import all Banos2019.Quartet.ContractSet
import all Banos2019.Quartet.Correspondence
import all Banos2019.Quartet.CutSplits
import all Banos2019.Quartet.CycleBlocks
import all Banos2019.Quartet.Defs
import all Banos2019.Quartet.DeleteArcReduce
import all Banos2019.Quartet.DeleteHybridUnrooted
import all Banos2019.Quartet.DisjointNet
import all Banos2019.Quartet.DisjointTree
import all Banos2019.Quartet.DisjointUnrooted
import all Banos2019.Quartet.Examples
import all Banos2019.Quartet.Fig15
import all Banos2019.Quartet.Fig16
import all Banos2019.Quartet.Fig17
import all Banos2019.Quartet.Fig18
import all Banos2019.Quartet.FourCycleNet
import all Banos2019.Quartet.Generic
import all Banos2019.Quartet.GenericChain
import all Banos2019.Quartet.GraphMaps
import all Banos2019.Quartet.HybridGlue
import all Banos2019.Quartet.LSARoot
import all Banos2019.Quartet.Normal
import all Banos2019.Quartet.QuartetLSA
import all Banos2019.Quartet.Reduce
import all Banos2019.Quartet.ReduceSpec
import all Banos2019.Quartet.ReduceUnrooted
import all Banos2019.Quartet.ReduceUnrootedIso
import all Banos2019.Quartet.ReduceUnrootedKeep
import all Banos2019.Quartet.Reduction
import all Banos2019.Quartet.Remove
import all Banos2019.Quartet.RootContract
import all Banos2019.Quartet.RootPlacement
import all Banos2019.Quartet.RootedIso
import all Banos2019.Quartet.RootedIsoUnrooted
import all Banos2019.Quartet.SemidirectedCycles
import all Banos2019.Quartet.SingleCycle
import all Banos2019.Quartet.SingleFourCycle
import all Banos2019.Quartet.SuppressCycles
import all Banos2019.Quartet.ThreeTwoCherry
import all Banos2019.Quartet.Transfer
import all Banos2019.Quartet.TreeContract
import all Banos2019.Quartet.TreeUnrooted
import all Banos2019.Quartet.Trees
import all Banos2019.Quartet.UnrootedIso
import all Banos2019.Structure
import all PhyloNetwork
import all PhyloNetwork.External.HuberEtAl2025.Theorem51
import all PhyloNetwork.External.MitchellAllmanRhodes2019.CutModel
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T1Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Density
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Test
import all PhyloNetwork.External.Rhodes2020.Theorem2
import all PhyloNetwork.External.SolisLemus2016.Network
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.EntropyExcess
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.Erf
import all PhyloNetwork.ForMathlib.Probability.GaussianPlane
import all PhyloNetwork.ForMathlib.Probability.GaussianStrip
import all PhyloNetwork.ForMathlib.Probability.GaussianTail
import all PhyloNetwork.ForMathlib.Probability.Transfer
import all PhyloNetwork.InducedSplits
import all PhyloNetwork.Level1Blobs
import all PhyloNetwork.Level1Blocks
import all PhyloNetwork.Level1CF
import all PhyloNetwork.NMSCChain
import all PhyloNetwork.NMSCChain.AtRoot
import all PhyloNetwork.Testing.Combining
import all PhyloNetwork.Testing.Defs
import all PhyloNetwork.Testing.IID
import all PhyloNetwork.Testing.Limits
import all PhyloNetwork.Testing.MissingTaxa
import all PhyloNetwork.Testing.Tails
import all PhyloNetwork.Testing.Trinomial.Bridge
import all PhyloNetwork.Testing.Trinomial.CLT
import all PhyloNetwork.Testing.Trinomial.Gaussian
import all PhyloNetwork.Testing.Trinomial.Statistics
import all PhyloNetwork.Testing.Trinomial.Tests
import all PhyloNetwork.Testing.Trinomial.Whiten
import all PhyloNetwork.Wedge
import all Phylogenetics
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree
import all Snaq.Bridge.Calibration
import all Snaq.Bridge.Cycles
import all Snaq.Bridge.Identifiability
import all Snaq.Bridge.Statements
import all Snaq.Components.Arms
import all Snaq.Components.Context
import all Snaq.Components.Cover
import all Snaq.Components.Defs
import all Snaq.Components.PairEval
import all Snaq.Components.Pairs
import all Snaq.Components.Pendants
import all Snaq.Components.Reparam
import all Snaq.Components.ReparamCF
import all Snaq.Components.Root
import all Snaq.Components.Swap
import all Snaq.Components.Top
import all Snaq.Components.Transformed
import all Snaq.Components.TypeOne
import all Snaq.Defs
import all Snaq.Discussion.Independence
import all Snaq.Discussion.Independence.Bounds
import all Snaq.Discussion.Independence.Counterexample
import all Snaq.Discussion.Independence.Defs
import all Snaq.Discussion.Independence.Graph
import all Snaq.Discussion.Independence.Process
import all Snaq.Discussion.Independence.Quarnet
import all Snaq.External.AllmanDegnanRhodes2011.Compute
import all Snaq.External.AllmanDegnanRhodes2011.QuartetTrees
import all Snaq.External.AllmanDegnanRhodes2011.Score
import all Snaq.External.AllmanDegnanRhodes2011.Symmetry
import all Snaq.Figures.ExtractedQuartet
import all Snaq.Figures.Fig1
import all Snaq.Figures.Semidirected
import all Snaq.Figures.SimulatedNetworks
import all Snaq.FiveTaxa.BadDiamond5
import all Snaq.FiveTaxa.FiveTaxonTree
import all Snaq.FiveTaxa.GoodDiamond5
import all Snaq.FiveTaxa.ThreeCycle5
import all Snaq.Identifiability.BadDiamondReduction
import all Snaq.Identifiability.Closed
import all Snaq.Identifiability.Defs
import all Snaq.Identifiability.Detection
import all Snaq.Identifiability.FiveTaxa
import all Snaq.Identifiability.FourTaxa
import all Snaq.Identifiability.GoodTriangle
import all Snaq.Identifiability.Inversion
import all Snaq.Identifiability.Parameters
import all Snaq.Identifiability.Positivity
import all Snaq.Identifiability.Reduction
import all Snaq.Identifiability.Reparametrization
import all Snaq.Identifiability.RootInvariance
import all Snaq.Identifiability.Separation
import all Snaq.Identifiability.Witness
import all Snaq.Identifiability.WitnessAlgebra
import all Snaq.Identifiability.WitnessConcrete
import all Snaq.Identifiability.WitnessDetection
import all Snaq.Identifiability.WitnessDiamond
import all Snaq.Identifiability.WitnessDiamondAlgebra
import all Snaq.Identifiability.WitnessInfinite
import all Snaq.Identifiability.WitnessIrrelevant
import all Snaq.Identifiability.WitnessParameters
import all Snaq.Identifiability.WitnessThree
import all Snaq.Model
import all Snaq.Pseudolikelihood
import all Snaq.Quartets.Count
import all Snaq.Quartets.Displayed
import all Snaq.Quartets.Induced
import all Snaq.Quartets.MainText
import all Snaq.Quartets.Network1
import all Snaq.Quartets.Network2
import all Snaq.Quartets.Network3
import all Snaq.Quartets.Network4
import all Snaq.Quartets.Network5
import all Snaq.Quartets.QuartetTree
import all Snaq.Quartets.Relabel
import all Snaq.Quartets.Subnetworks
import all Snaq.Search
import all Snaq.Solution
import all Snaq.TriplesQuartets
import all Snaq.TriplesQuartetsNumerics

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

The libraries are `Snaq` (but its Challenge) and the libraries this repository requires,
`Phylogenetics`, `PhyloNetwork`, `Allman2011` and `Banos2019` (but their Challenges): the audit reads
their proofs as well as this project's, so that one run covers every axiom that a result depends on.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Allman, Degnan, Rhodes 2011, Section 4.1: quartet CFs of species trees",
    ``External.AllmanDegnanRhodes2011.section4_1)]

/-- The numbered results of the paper, in the order of the paper, after the cited result that its
proofs use (so that the route check sees where the tree CFs come from). -/
meta def paperResults : List (String × Name) :=
  [("adr11:4taxa: Allman, Degnan, Rhodes 2011, Section 4.1",
    ``External.AllmanDegnanRhodes2011.section4_1),
   ("snaq:multinomial: the probability of the quartets of independent gene trees", ``Snaq.prob_quartets_eq),
   ("snaq:treeCF: quartet CFs of a species tree", ``Snaq.quartetTree_quartetCF),
   ("snaq:treeCF, for all real lengths", ``Snaq.quartetTree_quartetCF_all),
   ("snaq:fig2CF: Fig. 2", ``Snaq.figure2_quartetCF),
   ("snaq:fig3CF: Fig. 3", ``Snaq.figure3_quartetCF),
   ("snaq:fig2tree: Fig. 2 and the tree", ``Snaq.figure2_eq_quartetTree),
   ("snaq:fig1: the taxa that can be outgroups", ``Snaq.fig1_canBeOutgroup_iff),
   ("snaq:five4: the 4-taxon networks with one hybridization", ``Snaq.fourTaxon_cycleTypes),
   ("snaq:reduce4: 4-taxon networks with more hybridizations", ``Snaq.reduce4),
   ("snaq:rootinv: quartet CFs do not depend on the root", ``Snaq.quartetCF_root_invariant),
   ("snaq:undetect4: Network 2 is tree-like", ``Snaq.network2_treelike),
   ("snaq:undetect4: Network 4 is tree-like", ``Snaq.network4_treelike),
   ("snaq:undetect4: Network 5 is tree-like", ``Snaq.network5_treelike),
   ("snaq:undetect4: Network 1, exactly when", ``Snaq.network1_treelike_iff),
   ("snaq:undetect4: Network 1, a counterexample", ``Snaq.network1_not_treelike),
   ("snaq:detect4: the 4-cycle is detectable", ``Snaq.network3_detectable),
   ("snaq:diamond4: the CFs of the diamonds", ``Snaq.diamond4_cf),
   ("snaq:diamond4: indistinguishable", ``Snaq.diamond4_indistinguishable),
   ("snaq:diamond4: x identifiable", ``Snaq.diamond4_x_identifiable),
   ("snaq:diamond4: (γ, t₁, t₂) not identifiable", ``Snaq.diamond4_not_identifiable),
   ("snaq:detectN: 2-cycles", ``Snaq.twoCycle_not_detectable),
   ("snaq:detectN: 3-cycles with one taxon below the hybrid node", ``Snaq.threeCycle_hybridSingle_not_detectable),
   ("snaq:detectN: 3-cycles with large hybrid component, detectable", ``Snaq.threeCycle_hybridLarge_detectable),
   ("snaq:detectN: 3-cycles with large hybrid component, undetectable", ``Snaq.threeCycle_hybridLarge_not_detectable),
   ("snaq:detectN: cycles of size 4 or more", ``Snaq.cycle_detectable),
   ("snaq:detectN: taxon sampling", ``Snaq.taxonSampling_detects),
   ("snaq:detectN: a zero branch length", ``Snaq.detect_zero_branch),
   ("snaq:detectN: an infinite branch length", ``Snaq.detect_infinite_branch),
   ("snaq:parK: cycles of size 5 or more", ``Snaq.cycle_identifiable),
   ("snaq:parK: the good diamond", ``Snaq.fourCycle_identifiable),
   ("snaq:parK: the good diamond, opposite components", ``Snaq.fourCycle_identifiable_of_opposite),
   ("snaq:parK: the zero set of diamondD is null", ``Snaq.diamondD_null),
   ("snaq:parK: the good diamond on the zero set of diamondD", ``Snaq.fourCycle_not_identifiable_of_diamondD),
   ("snaq:parK: bad diamond I", ``Snaq.badDiamond1_not_identifiable),
   ("snaq:parK: bad diamond II", ``Snaq.badDiamond2_not_identifiable),
   ("snaq:paramsN: 2-cycles", ``Snaq.twoCycle_not_identifiable),
   ("snaq:parK: 3-cycles", ``Snaq.threeCycle_not_identifiable),
   ("snaq:practical: the good triangle with t₁₂ = 0 is not identifiable", ``Snaq.goodTriangle_not_identifiable),
   ("snaq:practical: the good triangle with t₁₂ = 0 is at most 2-to-1", ``Snaq.goodTriangle_two_to_one),
   ("snaq:practical: the good triangle with t₁₂ = 0 and γ known", ``Snaq.goodTriangle_eq_of_gamma),
   ("snaq:practical: bad diamond I, identifiable", ``Snaq.badDiamond1_identifiable),
   ("snaq:practical: bad diamond II with t₁₃ = 0", ``Snaq.badDiamond2_identifiable),
   ("snaq:simnets: Fig. S5 (a)", ``Snaq.simNet6a_spec),
   ("snaq:simnets: Fig. S5 (b)", ``Snaq.simNet6b_spec),
   ("snaq:simnets: the network of 10 taxa", ``Snaq.simNet10_spec),
   ("snaq:simnets: the network of 15 taxa", ``Snaq.simNet15_spec),
   ("snaq:direction: the good diamond on five taxa", ``Snaq.goodDiamond5_quartetCF),
   ("snaq:direction: the direction is identifiable", ``Snaq.goodDiamond5_ne_badDiamond5),
   ("snaq:init: the starting length", ``Snaq.initialLength),
   ("snaq:init: the printed formula", ``Snaq.initialLength_printed),
   ("snaq:hmono: more hybridizations", ``Snaq.maxPseudolikelihood_mono),
   ("snaq:bucky: BUCKy's prior", ``Snaq.bucky_prior_one),
   ("snaq:count4: C(n,4) ~ n⁴/24", ``Snaq.choose_four_tendsto),
   ("snaq:indep: quartets of two sets sharing at most one taxon, rooted networks", ``Snaq.quartets_independent),
   ("snaq:indep: quartets of two sets sharing at most one taxon", ``Snaq.net_quartets_independent),
   ("snaq:indep: the reading with the 4-taxon networks' internal edges fails", ``Snaq.quarnet_reading_fails),
   ("snaq:net1: Network 1", ``Snaq.network1_quartetCF),
   ("snaq:net2: Network 2", ``Snaq.network2_quartetCF),
   ("snaq:net3: Network 3", ``Snaq.network3_quartetCF),
   ("snaq:net4: Network 4", ``Snaq.network4_quartetCF),
   ("snaq:net5: Network 5", ``Snaq.network5_quartetCF),
   ("snaq:sub1: Subnetwork 1", ``Snaq.subnetwork1),
   ("snaq:sub2: Subnetwork 2", ``Snaq.subnetwork2),
   ("snaq:sub3: Subnetwork 3", ``Snaq.subnetwork3),
   ("snaq:sub4: Subnetwork 4", ``Snaq.subnetwork4),
   ("snaq:sub1: Subnetwork 1 in a larger network, the pair below the hybrid node", ``Snaq.pairCycleCF_hybridPair),
   ("snaq:sub1: Subnetwork 1 in a larger network, as a quartet tree", ``Snaq.net1_treeCFs),
   ("snaq:sub2: Subnetwork 2 in a larger network", ``Snaq.pairSep_hybridLeaf),
   ("snaq:sub2: Subnetwork 2 on a cycle of any size", ``Snaq.pairCycleCF_hybridSingle),
   ("snaq:sub2: Subnetwork 2 on a cycle of any size, the other side", ``Snaq.pairCycleCF_hybridSingle'),
   ("snaq:sub4: Subnetwork 4 in a larger network", ``Snaq.pairSep_twoCycle),
   ("snaq:sub4: Subnetwork 4 on a cycle of any size", ``Snaq.pairCycleCF_twoPairs_hybrid),
   ("snaq:sub4: Subnetwork 4 on a cycle of any size, the other side", ``Snaq.pairCycleCF_twoPairs_hybrid'),
   ("snaq:morehyb: Fig. S1 (left) is tree-like", ``Snaq.figureS1Left_treelike),
   ("snaq:morehyb: Fig. S1 (left), not tree-like for some lengths", ``Snaq.figureS1Left_not_treelike),
   ("snaq:morehyb: Fig. S1 (right) is tree-like", ``Snaq.figureS1Right_treelike),
   ("snaq:morehyb: Fig. S1 (right), not tree-like for some lengths", ``Snaq.figureS1Right_not_treelike),
   ("snaq:morehyb: a quartet of the network of 15 taxa", ``Snaq.simNet15_quartetCF),
   ("snaq:net5taxa: Table S1", ``Snaq.badDiamond5_quartetCF),
   ("snaq:net5taxa: Table S2", ``Snaq.fiveTaxonTree_quartetCF),
   ("snaq:id5: the network is identifiable from the tree", ``Snaq.badDiamond5_ne_fiveTaxonTree),
   ("snaq:id5all: the CFs of a 3-cycle on five taxa", ``Snaq.threeCycle5_quartetCF),
   ("snaq:id5all: a 3-cycle with the CFs of a tree", ``Snaq.threeCycle5_eq_fiveTaxonTree),
   ("snaq:id5all: a 3-cycle not identifiable from the tree", ``Snaq.threeCycle5_not_identifiable),
   ("snaq:inv: invariants of the tree", ``Snaq.fiveTaxonTree_invariants),
   ("snaq:inv: invariants of the network", ``Snaq.badDiamond5_invariants),
   ("snaq:par5: the reparametrization", ``Snaq.badDiamond5_reparam),
   ("snaq:par5: (x, y, t₁₁) identifiable", ``Snaq.badDiamond5_reparam_identifiable),
   ("snaq:par5: (γ, t₀, t₁, t₁₁) not identifiable", ``Snaq.badDiamond5_not_identifiable),
   ("snaq:idnReduce: the CFs through the pair separations", ``Snaq.quartetCF_eq_pairCycleCF),
   ("snaq:idnReduce: the CFs through the subnetworks", ``Snaq.quartetCF_eq_sum_subnet),
   ("snaq:idnReduce: one taxon of a subnetwork", ``Snaq.quartetCF_eq_punch_leaf),
   ("snaq:idnReduce: the separation is positive", ``Snaq.pairSep_pos),
   ("snaq:idnReduce: the separation is at most the stem's", ``Snaq.pairSep_le_exp),
   ("snaq:idnReduce: the separation of the root's component can exceed 1", ``Snaq.rootPairSep_gt_one),
   ("snaq:idnK: k = 3", ``Snaq.threeCycle_detectable),
   ("snaq:idnK: k = 3, the printed conditions", ``Snaq.threeCycle_detectable_printed_false),
   ("snaq:idnK: k = 3, the conditions hold almost everywhere", ``Snaq.threeCycle_conditions_null),
   ("snaq:idnK: k = 4", ``Snaq.fourCycle_detectable),
   ("snaq:idnK: k = 5", ``Snaq.fiveCycle_detectable),
   ("snaq:parK: 3-cycles, six quantities", ``Snaq.threeCycle_reparam),
   ("snaq:parK: bad diamond II, five quantities", ``Snaq.badDiamond2_reparam),
   ("snaq:parK: bad diamond I, three quantities", ``Snaq.badDiamond1_reparam),
   ("snaq:parLevel1: the separation across a tree node", ``Snaq.pairSep_tree),
   ("snaq:parLevel1: the stem of a subnetwork", ``Snaq.stem_eq_of_cyclePairSep),
   ("snaq:parLevel1: the results apply to the untransformed length", ``Snaq.cycle_stem_identifiable),
   ("snaq:irrelevant: the lengths next to single taxa", ``Snaq.irrelevant_lengths),
   ("snaq:irrelevant: bad diamond I", ``Snaq.badDiamond1_irrelevant),
   ("snaq:search: the limit for N = 8", ``Snaq.couponThreshold_eight),
   ("snaq:search: n - 3 internal edges", ``Snaq.card_internal_sides),
   ("snaq:yu: Ψ₁", ``Snaq.psiAlpha_quartetCF),
   ("snaq:yu: Ψ₂", ``Snaq.psiBeta_quartetCF),
   ("snaq:yu: the values", ``Snaq.psiAlpha_psiBeta_values)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Snaq/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``SnaqChallenge.quartetTree_quartetCF_all,
   ``SnaqChallenge.network1_quartetCF,
   ``SnaqChallenge.network3_quartetCF,
   ``SnaqChallenge.network1_treelike_iff,
   ``SnaqChallenge.network1_not_treelike,
   ``SnaqChallenge.twoCycle_not_detectable,
   ``SnaqChallenge.threeCycle_hybridSingle_not_detectable,
   ``SnaqChallenge.threeCycle_hybridLarge_detectable,
   ``SnaqChallenge.threeCycle_hybridLarge_instance,
   ``SnaqChallenge.threeCycle_detectable,
   ``SnaqChallenge.cycle_detectable,
   ``SnaqChallenge.cycle_identifiable,
   ``SnaqChallenge.fourCycle_identifiable,
   ``SnaqChallenge.fourCycle_identifiable_of_opposite,
   ``SnaqChallenge.diamondD_null,
   ``SnaqChallenge.fourCycle_not_identifiable_of_diamondD,
   ``SnaqChallenge.threeCycle_not_identifiable,
   ``SnaqChallenge.badDiamond1_identifiable,
   ``SnaqChallenge.badDiamond1_not_identifiable,
   ``SnaqChallenge.badDiamond2_not_identifiable,
   ``SnaqChallenge.goodTriangle_not_identifiable,
   ``SnaqChallenge.network1_cycle,
   ``SnaqChallenge.network3_cycle,
   ``SnaqChallenge.goodTriangle6_cycle,
   ``SnaqChallenge.network3_A1_iff,
   ``SnaqChallenge.pairSep_tree,
   ``SnaqChallenge.rootPairSep_cherry]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Snaq` (`External/`, the paper's
library and the Solution), but not the Challenge, or a module of `Phylogenetics` or
`PhyloNetwork`. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Snaq).isPrefixOf m && m != `Snaq.Challenge) ||
    (`Phylogenetics).isPrefixOf m || (`PhyloNetwork).isPrefixOf m ||
    ((`Allman2011).isPrefixOf m && m != `Allman2011.Challenge) ||
    ((`Banos2019).isPrefixOf m && m != `Banos2019.Challenge)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
