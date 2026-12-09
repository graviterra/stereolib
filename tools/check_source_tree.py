#!/usr/bin/env python3
"""Static source-distribution checks. Does not invoke Lean or Lake."""
from __future__ import annotations

import ast
from collections import Counter
import json
import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess

from lean_source import imports

ROOT_FILES = {
    '.gitignore', 'README.md', 'BUILDING.md', 'CONTRIBUTING.md', 'CODE_OF_CONDUCT.md',
    'SECURITY.md', 'RING_STATUS.md', 'LICENSE', 'CITATION.cff', 'TetraStereo.lean',
    'lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'source-modules.json',
}
TOOLS = {'build_lean_project_bounded.py', 'lean_source.py', 'check_source_tree.py'}
ASSET_FILES = {'assets/stereolib-banner.svg', 'assets/two-reference-fixture.svg'}
# Only the reviewed byte-for-byte coordinate and replay deposit is admitted.
REPRODUCTION_ARCHIVE = 'docs/papers/data/alkene-link-types/reproduction.zip'
REPRODUCTION_SHA256 = 'e7a27b794d05a0ed54d9b63aa6761def6640c1edcb0f74d275de0ca2c95a912e'
AUXILIARY_FILES = {
    REPRODUCTION_ARCHIVE,
    'docs/papers/alkene-link-ecd.md',
    'docs/papers/alkene-oriented-ring-linking.md',
    'docs/papers/alkene-whitehead-stereochemistry.md',
    'docs/papers/data/alkene-link-ecd/README.md',
    'docs/papers/data/alkene-link-ecd/SHA256SUMS',
    'docs/papers/data/alkene-link-ecd/path-spectrum.svg',
    'docs/papers/data/alkene-link-ecd/software.sha256',
    'docs/papers/data/alkene-link-types/README.md',
    'docs/papers/data/alkene-link-types/SHA256SUMS',
    'docs/papers/data/alkene-link-types/carbon-rings.svg',
    'docs/papers/data/alkene-linked-rings/README.md',
    'docs/papers/data/alkene-linked-rings/SHA256SUMS',
    'docs/papers/data/alkene-linked-rings/ring-linking.svg',
    'docs/papers/linked-ring-mirror-isotopies.md',
    'tools/alkene_braid_family.py',
    'tools/alkene_link_ecd.py',
    'tools/alkene_link_polynomial.py',
    'tools/alkene_ring_linking.py',
    'tools/linked_diol_stereo.py',
    'tools/ring_link_diagram.py',
    'validation/ring-chronology/AlkeneBraidFamily.lean',
    'validation/ring-chronology/AlkeneLinkPolynomial.lean',
    'validation/ring-chronology/AlkeneOrientedLink.lean',
    'validation/ring-chronology/alkene_link_mirror_path.py',
    'validation/ring-chronology/check_32_carbon_braid.py',
    'validation/ring-chronology/check_alkene_braid_family.py',
    'validation/ring-chronology/check_alkene_link_ecd.py',
    'validation/ring-chronology/check_alkene_link_types.py',
    'validation/ring-chronology/check_alkene_ring_linking.py',
    'validation/ring-chronology/check_link_type_cip_collisions.py',
    'validation/ring-chronology/check_linked_diol_stereo.py',
    'validation/ring-chronology/check_positive_link_type_cip_collisions.py',
    'validation/ring-chronology/check_ring_link_diagram.py',
    'validation/ring-chronology/check_whitehead_cleavage_embedding.py',
    'docs/papers/partial-ring-stereochemistry.md',
    'docs/papers/cyclic-directional-smiles.md',
    'docs/papers/data/alkene-theta/partial-exchange.tsv',
    'tools/ring_alkene_exchange.py',
    'tools/cyclic_polyene_smiles.py',
    'validation/ring-chronology/CyclicDirectionalSmiles.lean',
    'validation/ring-chronology/check_partial_cage_exchange.py',
    'validation/ring-chronology/check_ring_alkene_exchange.py',
    'validation/ring-chronology/check_cyclic_polyene_smiles.py',
    'docs/papers/alkene-network-switching.md',
    'docs/papers/data/alkene-theta/000.sdf',
    'docs/papers/data/alkene-theta/000.vibspectrum',
    'docs/papers/data/alkene-theta/000.wbo',
    'docs/papers/data/alkene-theta/000.xyz',
    'docs/papers/data/alkene-theta/001.sdf',
    'docs/papers/data/alkene-theta/001.vibspectrum',
    'docs/papers/data/alkene-theta/001.wbo',
    'docs/papers/data/alkene-theta/001.xyz',
    'docs/papers/data/alkene-theta/010.sdf',
    'docs/papers/data/alkene-theta/010.vibspectrum',
    'docs/papers/data/alkene-theta/010.wbo',
    'docs/papers/data/alkene-theta/010.xyz',
    'docs/papers/data/alkene-theta/011.sdf',
    'docs/papers/data/alkene-theta/011.vibspectrum',
    'docs/papers/data/alkene-theta/011.wbo',
    'docs/papers/data/alkene-theta/011.xyz',
    'docs/papers/data/alkene-theta/SHA256SUMS',
    'docs/papers/data/alkene-theta/xtb-run-excerpts.txt',
    'docs/papers/data/alkene-theta/paired-hubs.svg',
    'tools/theta_alkene_stereo.py',
    'validation/ring-chronology/AlkeneNetworkSwitching.lean',
    'validation/ring-chronology/check_alkene_network_switching.py',
    'docs/papers/data/alkene-circuits/SHA256SUMS',
    'docs/papers/data/alkene-circuits/xtb-run-excerpts.txt',
    'docs/papers/alkene-circuit-parity.md',
    'docs/papers/data/alkene-circuits/4-5-6-7-one.sdf',
    'docs/papers/data/alkene-circuits/4-5-6-7-one.vibspectrum',
    'docs/papers/data/alkene-circuits/4-5-6-7-one.xyz',
    'docs/papers/data/alkene-circuits/4-5-6-7-two.sdf',
    'docs/papers/data/alkene-circuits/4-5-6-7-two.vibspectrum',
    'docs/papers/data/alkene-circuits/4-5-6-7-two.xyz',
    'docs/papers/data/alkene-circuits/5-6-7-one.sdf',
    'docs/papers/data/alkene-circuits/5-6-7-one.vibspectrum',
    'docs/papers/data/alkene-circuits/5-6-7-one.xyz',
    'docs/papers/data/alkene-circuits/5-6-7-two.sdf',
    'docs/papers/data/alkene-circuits/5-6-7-two.vibspectrum',
    'docs/papers/data/alkene-circuits/5-6-7-two.xyz',
    'docs/papers/data/alkene-circuits/path-trace.svg',
    'tools/alkene_circuit_stereo.py',
    'tools/balanced_cage_stereo.py',
    'validation/ring-chronology/AlkeneCircuitParity.lean',
    'validation/ring-chronology/check_alkene_circuit_parity.py',
    'docs/papers/betweenanene-bridge-stereochemistry.md',
    'docs/papers/betweenanene-isotope-patterns.md',
    'docs/papers/crosslinked-alkene-equal-arrivals.md',
    'docs/papers/crosslinked-alkene-single-isotope.md',
    'docs/papers/data/crosslinked-alkene/a4-conformer.sdf',
    'docs/papers/data/crosslinked-alkene/balanced-sites.svg',
    'docs/papers/data/crosslinked-alkene/balanced.sdf',
    'docs/papers/data/crosslinked-alkene/exterior-graph.svg',
    'docs/papers/octylcyclooctene-root-assignment.md',
    'docs/ring-evaluator.md',
    'tools/centres10/Centres10.java',
    'tools/centres10/analyze.lean',
    'tools/centres10/release-1.0.json',
    'tools/centres10/run_pinned.py',
    'tools/centres10/setup.sh',
    'validation/ring-chronology/AcyclicDonorAnchor.lean',
    'validation/ring-chronology/AcyclicReturn.lean',
    'validation/ring-chronology/AdjacentRingDonors.lean',
    'validation/ring-chronology/AlkeneAuxiliary.lean',
    'validation/ring-chronology/AlkeneAuxiliarySeries.lean',
    'validation/ring-chronology/AlkeneDonors.lean',
    'validation/ring-chronology/AlkeneEdgeReversal.lean',
    'validation/ring-chronology/AlkeneIsotopeConsensus.lean',
    'validation/ring-chronology/AlkeneLocalityConflict.lean',
    'validation/ring-chronology/AlkenePartnerVisibility.lean',
    'validation/ring-chronology/AlkeneRefinementReplay.lean',
    'validation/ring-chronology/AlkeneValenceReplay.lean',
    'validation/ring-chronology/AlkeneValenceSweep.lean',
    'validation/ring-chronology/Alkoxyaziridine.lean',
    'validation/ring-chronology/AlkylCutLength.lean',
    'validation/ring-chronology/AlkylCutRecognition.lean',
    'validation/ring-chronology/AlkylGraphPath.lean',
    'validation/ring-chronology/AntipodalCyclohexanes.lean',
    'validation/ring-chronology/ArmPathDomain.lean',
    'validation/ring-chronology/AtomicMetricStore.lean',
    'validation/ring-chronology/AtomicNeighborClass.lean',
    'validation/ring-chronology/AuditReport.lean',
    'validation/ring-chronology/AutomaticRefusal.lean',
    'validation/ring-chronology/AzolideBoronReplay.lean',
    'validation/ring-chronology/BetweenaneneReplay.lean',
    'validation/ring-chronology/BlueBookAlkeneRoot.lean',
    'validation/ring-chronology/BlueBookCyclopentadienide.lean',
    'validation/ring-chronology/BlueBookMancudePositions.lean',
    'validation/ring-chronology/BondOrientation.lean',
    'validation/ring-chronology/BridgeheadTopology.lean',
    'validation/ring-chronology/CappedBondInventory.lean',
    'validation/ring-chronology/CappedDicationGraph.lean',
    'validation/ring-chronology/CappedDicationHorizon.lean',
    'validation/ring-chronology/CappedDicationOrder.lean',
    'validation/ring-chronology/CappedDicationPlan.lean',
    'validation/ring-chronology/CappedDicationTree.lean',
    'validation/ring-chronology/CappedDonorPaths.lean',
    'validation/ring-chronology/CappedForkRows.lean',
    'validation/ring-chronology/CappedMethylObservation.lean',
    'validation/ring-chronology/Carbon13Decalin.lean',
    'validation/ring-chronology/CentresAlcoholRootward.java',
    'validation/ring-chronology/CentresAlkeneRefinement.java',
    'validation/ring-chronology/CentresAlkeneValence.java',
    'validation/ring-chronology/CentresAuxiliaryDistance.java',
    'validation/ring-chronology/CentresEtherReturn.java',
    'validation/ring-chronology/CentresEvaluation.lean',
    'validation/ring-chronology/CentresFixedAuxiliary.java',
    'validation/ring-chronology/CentresFusedLigands.java',
    'validation/ring-chronology/CentresIsotopeCalibration.java',
    'validation/ring-chronology/CentresOriginMetricSpiro.java',
    'validation/ring-chronology/CentresOxaziridineRoot.java',
    'validation/ring-chronology/CentresProbe.java',
    'validation/ring-chronology/CentresPublishedMetric.java',
    'validation/ring-chronology/CentresRule1bReroot.java',
    'validation/ring-chronology/CentresSiteMetrics.java',
    'validation/ring-chronology/CentresSpiroCasing.lean',
    'validation/ring-chronology/CentresSpiroSource.lean',
    'validation/ring-chronology/ChemicalRules.lean',
    'validation/ring-chronology/ConstitutionalAxisScreen.lean',
    'validation/ring-chronology/ConstitutionalBoundary.lean',
    'validation/ring-chronology/ConstitutionalRoutes.lean',
    'validation/ring-chronology/ConstitutionalSpheres.lean',
    'validation/ring-chronology/CoreCopies.lean',
    'validation/ring-chronology/CoreCopyCentres.java',
    'validation/ring-chronology/CoreCopyControl.lean',
    'validation/ring-chronology/CoreCopyReroot.lean',
    'validation/ring-chronology/CoreDistance.lean',
    'validation/ring-chronology/CorePrefix.lean',
    'validation/ring-chronology/CrossParentAllHands.spt',
    'validation/ring-chronology/CrosslinkedBridgeIsotope.lean',
    'validation/ring-chronology/CrosslinkedSpanWidth.lean',
    'validation/ring-chronology/CumuleneInterior.lean',
    'validation/ring-chronology/CumuleneInteriorCentres.java',
    'validation/ring-chronology/CumuleneInteriorInteractions.lean',
    'validation/ring-chronology/CumuleneRingEndCertificates.lean',
    'validation/ring-chronology/CumuleneRingEndRank.lean',
    'validation/ring-chronology/CumuleneRingFamily.lean',
    'validation/ring-chronology/CumuleneRingTrees.lean',
    'validation/ring-chronology/CyclicAlkeneConfiguration.lean',
    'validation/ring-chronology/CyclicOximeAtomOrder.lean',
    'validation/ring-chronology/CyclicOximeAtomOrderReplay.lean',
    'validation/ring-chronology/CyclicOximeAuxiliaryRanks.lean',
    'validation/ring-chronology/CyclicOximeBondPrediction.lean',
    'validation/ring-chronology/CyclicOximeBondReturn.lean',
    'validation/ring-chronology/CyclicOximeCircuitBonds.lean',
    'validation/ring-chronology/CyclicOximeCircuitPriority.lean',
    'validation/ring-chronology/CyclicOximeCircuitReader.lean',
    'validation/ring-chronology/CyclicOximeCircuitReplay.lean',
    'validation/ring-chronology/CyclicOximeClassCensus.lean',
    'validation/ring-chronology/CyclicOximeClassReports.lean',
    'validation/ring-chronology/CyclicOximeClosureCensus.lean',
    'validation/ring-chronology/CyclicOximeClosureConflict.lean',
    'validation/ring-chronology/CyclicOximeClosureOrbits.lean',
    'validation/ring-chronology/CyclicOximeCompiledPanel.lean',
    'validation/ring-chronology/CyclicOximeCorrelation.lean',
    'validation/ring-chronology/CyclicOximeCouplingReplay.lean',
    'validation/ring-chronology/CyclicOximeCycloalkylGeometry.lean',
    'validation/ring-chronology/CyclicOximeFaceExchange.lean',
    'validation/ring-chronology/CyclicOximeFinalBlock.lean',
    'validation/ring-chronology/CyclicOximeFiveClass.lean',
    'validation/ring-chronology/CyclicOximeFourSides.lean',
    'validation/ring-chronology/CyclicOximeFrontierReplay.lean',
    'validation/ring-chronology/CyclicOximeImineProjection.lean',
    'validation/ring-chronology/CyclicOximeJunctionFamily.lean',
    'validation/ring-chronology/CyclicOximeKeyTotal.lean',
    'validation/ring-chronology/CyclicOximeLaw.lean',
    'validation/ring-chronology/CyclicOximeMethylJunctions.lean',
    'validation/ring-chronology/CyclicOximeMethylPositions.lean',
    'validation/ring-chronology/CyclicOximeOccurrenceStem.lean',
    'validation/ring-chronology/CyclicOximeOffCenter.lean',
    'validation/ring-chronology/CyclicOximeOrdinaryProof.lean',
    'validation/ring-chronology/CyclicOximeOriginBisectors.lean',
    'validation/ring-chronology/CyclicOximePair.lean',
    'validation/ring-chronology/CyclicOximePendantConformers.lean',
    'validation/ring-chronology/CyclicOximePendantOccurrences.lean',
    'validation/ring-chronology/CyclicOximePendantParity.lean',
    'validation/ring-chronology/CyclicOximePendantPublic.lean',
    'validation/ring-chronology/CyclicOximePendantTransport.lean',
    'validation/ring-chronology/CyclicOximePreparedPoses.lean',
    'validation/ring-chronology/CyclicOximeRawAuxiliary.lean',
    'validation/ring-chronology/CyclicOximeRawAuxiliaryReader.lean',
    'validation/ring-chronology/CyclicOximeRawAuxiliaryReplay.lean',
    'validation/ring-chronology/CyclicOximeReflectionCoupling.lean',
    'validation/ring-chronology/CyclicOximeReflectionLaw.lean',
    'validation/ring-chronology/CyclicOximeReflectionReplay.lean',
    'validation/ring-chronology/CyclicOximeRelabeling.lean',
    'validation/ring-chronology/CyclicOximeReturnOrientation.lean',
    'validation/ring-chronology/CyclicOximeReturnTopologyReplay.lean',
    'validation/ring-chronology/CyclicOximeReturnTotal.lean',
    'validation/ring-chronology/CyclicOximeSecondRingWitness.lean',
    'validation/ring-chronology/CyclicOximeSparseStem.lean',
    'validation/ring-chronology/CyclicOximeStemPrediction.lean',
    'validation/ring-chronology/CyclicOximeStemReplay.lean',
    'validation/ring-chronology/CyclicOximeTerminalInventory.lean',
    'validation/ring-chronology/CyclicOximeTopologyCoupling.lean',
    'validation/ring-chronology/CyclicOximeTopologyOrder.lean',
    'validation/ring-chronology/CyclicOximeTopologyReplay.lean',
    'validation/ring-chronology/CycloalkylRelativeControl.lean',
    'validation/ring-chronology/CyclopropeneNavigation.lean',
    'validation/ring-chronology/DecalinJunctions.lean',
    'validation/ring-chronology/DeepMarkedSource.lean',
    'validation/ring-chronology/DetachedPolycycles.lean',
    'validation/ring-chronology/DiaziridineCarbon.lean',
    'validation/ring-chronology/DicationMotifPlan.lean',
    'validation/ring-chronology/DicationOpening.lean',
    'validation/ring-chronology/DicationOpeningAnchor.lean',
    'validation/ring-chronology/DicationOpeningExport.lean',
    'validation/ring-chronology/DicationOpeningMotif.lean',
    'validation/ring-chronology/DicationPriorityBoundary.lean',
    'validation/ring-chronology/DicationPriorityCertificate.lean',
    'validation/ring-chronology/DimethylChloroaziridine.lean',
    'validation/ring-chronology/DiphosphaneSignedWidths.mol',
    'validation/ring-chronology/DiphosphaneSignedWidths.spt',
    'validation/ring-chronology/DiscoveredReports.lean',
    'validation/ring-chronology/DistortedLigandTie.lean',
    'validation/ring-chronology/DonorCentroid.lean',
    'validation/ring-chronology/DonorGeometry.lean',
    'validation/ring-chronology/DonorRoutes.lean',
    'validation/ring-chronology/EmitReport.lean',
    'validation/ring-chronology/EndocyclicAlkene.lean',
    'validation/ring-chronology/EndocyclicAlkylBranch.lean',
    'validation/ring-chronology/EndocyclicAlkylBranchSweep.lean',
    'validation/ring-chronology/EndocyclicAlkylTree.lean',
    'validation/ring-chronology/EndocyclicClosure.lean',
    'validation/ring-chronology/EndocyclicDialkylFace.lean',
    'validation/ring-chronology/EndocyclicDialkylOrder.lean',
    'validation/ring-chronology/EndocyclicDialkylRandom.lean',
    'validation/ring-chronology/EndocyclicDialkylSweep.lean',
    'validation/ring-chronology/EndocyclicDoubleReturn.lean',
    'validation/ring-chronology/EndocyclicFreshFace.lean',
    'validation/ring-chronology/EndocyclicFreshKeys.lean',
    'validation/ring-chronology/EndocyclicFreshOrder.lean',
    'validation/ring-chronology/EndocyclicMethylMove.lean',
    'validation/ring-chronology/EndocyclicNamedHomologues.lean',
    'validation/ring-chronology/EndocyclicOppositeAlkyl.lean',
    'validation/ring-chronology/EndocyclicSavedAlkylForks.lean',
    'validation/ring-chronology/EndocyclicSavedFaces.lean',
    'validation/ring-chronology/EndocyclicVacancyReplay.lean',
    'validation/ring-chronology/EndocyclicVacancyThreshold.lean',
    'validation/ring-chronology/EndpointRootedAlkylSeries.lean',
    'validation/ring-chronology/EqualDistanceSource.lean',
    'validation/ring-chronology/EquidistantRingDonors.lean',
    'validation/ring-chronology/ExpandedMethylene.lean',
    'validation/ring-chronology/ExportInputs.lean',
    'validation/ring-chronology/Figure14AllOut.mol',
    'validation/ring-chronology/Figure14Frozen.lean',
    'validation/ring-chronology/Figure14Jmol.spt',
    'validation/ring-chronology/Figure14Parity.lean',
    'validation/ring-chronology/FigureEightScores.lean',
    'validation/ring-chronology/FiniteExchange.lean',
    'validation/ring-chronology/FluorenylVacancyReplay.lean',
    'validation/ring-chronology/FluoroalkylCut.lean',
    'validation/ring-chronology/FluoroalkylExchange.lean',
    'validation/ring-chronology/FluoroalkylSweep.lean',
    'validation/ring-chronology/FragmentTransfer.lean',
    'validation/ring-chronology/FullPathReport.lean',
    'validation/ring-chronology/FullPathSpiro.lean',
    'validation/ring-chronology/FusedCarbinol.lean',
    'validation/ring-chronology/FusedDianionMarginals.lean',
    'validation/ring-chronology/FusedMonoanionReplay.lean',
    'validation/ring-chronology/FusedSkeletonRecognition.lean',
    'validation/ring-chronology/FusedVacancyWeights.lean',
    'validation/ring-chronology/GlobalLigandComparison.lean',
    'validation/ring-chronology/GraphDerivationIndependence.lean',
    'validation/ring-chronology/GroupedCentreReport.lean',
    'validation/ring-chronology/GroupedChemicalControls.lean',
    'validation/ring-chronology/GroupedStereo.lean',
    'validation/ring-chronology/HansonFigureEight.lean',
    'validation/ring-chronology/HeterocycleVacancyWeights.lean',
    'validation/ring-chronology/ImplicitBondOrder.lean',
    'validation/ring-chronology/IndenylVacancyReplay.lean',
    'validation/ring-chronology/InteriorRankDomain.lean',
    'validation/ring-chronology/IsotopeAssignment.lean',
    'validation/ring-chronology/IsotopeMixedCalibration.lean',
    'validation/ring-chronology/IsotopicCycloalkylidene.lean',
    'validation/ring-chronology/LayeredPhosphorusBranches.lean',
    'validation/ring-chronology/LayeredPhosphorusBranches.spt',
    'validation/ring-chronology/LigandExchange.lean',
    'validation/ring-chronology/LocalRuleCoverage.lean',
    'validation/ring-chronology/MancudeConstitutionReplay.lean',
    'validation/ring-chronology/MancudePartnerMatching.lean',
    'validation/ring-chronology/MatchedBranchWitness.lean',
    'validation/ring-chronology/MethyleneOpening.lean',
    'validation/ring-chronology/MixedClosureBisector.lean',
    'validation/ring-chronology/MixedPolicyWorlds.lean',
    'validation/ring-chronology/MixedPrecedenceFork.lean',
    'validation/ring-chronology/MultipleBondOrigins.lean',
    'validation/ring-chronology/NestedAlkeneAuxiliary.lean',
    'validation/ring-chronology/NestedRingDemand.lean',
    'validation/ring-chronology/NitrogenAxisGeometry.lean',
    'validation/ring-chronology/NitrogenAxisReturn.lean',
    'validation/ring-chronology/NumericPairReport.lean',
    'validation/ring-chronology/OccurrenceNuclearKey.lean',
    'validation/ring-chronology/OccurrenceStereo.lean',
    'validation/ring-chronology/OddMancudeVacancy.lean',
    'validation/ring-chronology/OpeningMotifCertificate.lean',
    'validation/ring-chronology/OpeningPriorityCertificate.lean',
    'validation/ring-chronology/OriginMetricRaw.lean',
    'validation/ring-chronology/OriginMetricSpiro.lean',
    'validation/ring-chronology/OriginMetricSpiro.mol',
    'validation/ring-chronology/OriginMetricSpiro.spt',
    'validation/ring-chronology/OriginOrderDomain.lean',
    'validation/ring-chronology/OriginPrefixDomain.lean',
    'validation/ring-chronology/OriginTripleStore.lean',
    'validation/ring-chronology/OriginTwinStore.lean',
    'validation/ring-chronology/OriginTwinVS084.lean',
    'validation/ring-chronology/OriginVS279.lean',
    'validation/ring-chronology/OutwardEtherReturn.lean',
    'validation/ring-chronology/OxaziridineAuxiliary.lean',
    'validation/ring-chronology/OxaziridineRootFrames.lean',
    'validation/ring-chronology/PairedCyclopropylDonors.mol',
    'validation/ring-chronology/PartnerArmAddress.lean',
    'validation/ring-chronology/PartnerArmDonorRecords.lean',
    'validation/ring-chronology/PartnerArmExchange.lean',
    'validation/ring-chronology/PartnerArmExchangeReplay.lean',
    'validation/ring-chronology/PartnerArmLayerTie.lean',
    'validation/ring-chronology/PartnerArmRecordReplay.lean',
    'validation/ring-chronology/PartnerAxisAdmission.lean',
    'validation/ring-chronology/PartnerAxisAdmissionReplay.lean',
    'validation/ring-chronology/PartnerBondFrame.lean',
    'validation/ring-chronology/PartnerBondFrameReplay.lean',
    'validation/ring-chronology/PartnerBondReference.lean',
    'validation/ring-chronology/PartnerClosingRay.lean',
    'validation/ring-chronology/PartnerCompiledOrder.lean',
    'validation/ring-chronology/PartnerComponentReplay.lean',
    'validation/ring-chronology/PartnerComponentTotal.lean',
    'validation/ring-chronology/PartnerConstitutionalTie.lean',
    'validation/ring-chronology/PartnerCoordinateWitness.lean',
    'validation/ring-chronology/PartnerCopyCorridor.lean',
    'validation/ring-chronology/PartnerCopyForks.lean',
    'validation/ring-chronology/PartnerCorridorOrders.lean',
    'validation/ring-chronology/PartnerCutSpheres.lean',
    'validation/ring-chronology/PartnerDecidingSphere.lean',
    'validation/ring-chronology/PartnerDepth.lean',
    'validation/ring-chronology/PartnerDescriptorHorizon.lean',
    'validation/ring-chronology/PartnerDescriptorHorizonReplay.lean',
    'validation/ring-chronology/PartnerDicationAdmission.lean',
    'validation/ring-chronology/PartnerDonorBranches.lean',
    'validation/ring-chronology/PartnerDonorCensus.lean',
    'validation/ring-chronology/PartnerDonorHalogens.lean',
    'validation/ring-chronology/PartnerDonorHand.lean',
    'validation/ring-chronology/PartnerDonorHorizon.lean',
    'validation/ring-chronology/PartnerEntryTrace.lean',
    'validation/ring-chronology/PartnerExactDonorDecision.lean',
    'validation/ring-chronology/PartnerExactDonorReplay.lean',
    'validation/ring-chronology/PartnerExposure.lean',
    'validation/ring-chronology/PartnerFarOrder.lean',
    'validation/ring-chronology/PartnerForkAssembly.lean',
    'validation/ring-chronology/PartnerForkLabels.lean',
    'validation/ring-chronology/PartnerForkOrders.lean',
    'validation/ring-chronology/PartnerFourRayOrder.lean',
    'validation/ring-chronology/PartnerHalogenEntries.lean',
    'validation/ring-chronology/PartnerHalogenReplay.lean',
    'validation/ring-chronology/PartnerHalogenSpheres.lean',
    'validation/ring-chronology/PartnerHydrogenChildren.lean',
    'validation/ring-chronology/PartnerHydrogenInventory.lean',
    'validation/ring-chronology/PartnerHydrogenLeaves.lean',
    'validation/ring-chronology/PartnerLocalPrefix.lean',
    'validation/ring-chronology/PartnerMarkerCut.lean',
    'validation/ring-chronology/PartnerMatchedArmReplay.lean',
    'validation/ring-chronology/PartnerMatchedFork.lean',
    'validation/ring-chronology/PartnerMethyleneWalk.lean',
    'validation/ring-chronology/PartnerMolecularForkDecision.lean',
    'validation/ring-chronology/PartnerMolecularForkReplay.lean',
    'validation/ring-chronology/PartnerNearForkKeys.lean',
    'validation/ring-chronology/PartnerNearPlan.lean',
    'validation/ring-chronology/PartnerNoFixedHorizon.lean',
    'validation/ring-chronology/PartnerNuclearCuts.lean',
    'validation/ring-chronology/PartnerNuclearLayers.lean',
    'validation/ring-chronology/PartnerPendantInventory.lean',
    'validation/ring-chronology/PartnerPendantKeys.lean',
    'validation/ring-chronology/PartnerPendantPaths.lean',
    'validation/ring-chronology/PartnerPhysicalArms.lean',
    'validation/ring-chronology/PartnerPhysicalDonorKeys.lean',
    'validation/ring-chronology/PartnerPhysicalFork.lean',
    'validation/ring-chronology/PartnerPolicyCertificate.lean',
    'validation/ring-chronology/PartnerPolicyCertificateReplay.lean',
    'validation/ring-chronology/PartnerPrefixPairing.lean',
    'validation/ring-chronology/PartnerPrefixReplay.lean',
    'validation/ring-chronology/PartnerProjectedForks.lean',
    'validation/ring-chronology/PartnerProjectedPaths.lean',
    'validation/ring-chronology/PartnerPublicHorizon.lean',
    'validation/ring-chronology/PartnerPublicHorizonReplay.lean',
    'validation/ring-chronology/PartnerRingTopology.lean',
    'validation/ring-chronology/PartnerRootTotal.lean',
    'validation/ring-chronology/PartnerSignedCopyDecision.lean',
    'validation/ring-chronology/PartnerSignedCopyReplay.lean',
    'validation/ring-chronology/PartnerSortedContexts.lean',
    'validation/ring-chronology/PartnerSpareArms.lean',
    'validation/ring-chronology/PartnerTargetBranches.lean',
    'validation/ring-chronology/PartnerTargetCopyExport.lean',
    'validation/ring-chronology/PartnerTetherExclusion.lean',
    'validation/ring-chronology/PartnerTetherForks.lean',
    'validation/ring-chronology/PendantBondDescriptor.lean',
    'validation/ring-chronology/PendantDonorTransfer.lean',
    'validation/ring-chronology/PentaleneDiideReplay.lean',
    'validation/ring-chronology/Perhydrotriphenylene.lean',
    'validation/ring-chronology/PhosphaneOxirane.lean',
    'validation/ring-chronology/PlanarOxiraneHydrogen.lean',
    'validation/ring-chronology/PublishedAlkylReturns.lean',
    'validation/ring-chronology/PyramidalPhosphaneOxirane.mol',
    'validation/ring-chronology/PyramidalPhosphaneOxirane.spt',
    'validation/ring-chronology/RandomRingReplay.lean',
    'validation/ring-chronology/RankedReferences.lean',
    'validation/ring-chronology/RationalLeafReplay.lean',
    'validation/ring-chronology/RationalLigandArms.lean',
    'validation/ring-chronology/RawAvoidingComponent.lean',
    'validation/ring-chronology/RawRenumbering.lean',
    'validation/ring-chronology/RawRingClosure.lean',
    'validation/ring-chronology/RecursivePromotions.lean',
    'validation/ring-chronology/RecursiveRingDonors.lean',
    'validation/ring-chronology/ReferenceDerivations.lean',
    'validation/ring-chronology/ReferenceSelectionCut.lean',
    'validation/ring-chronology/ReferenceVoteRing.lean',
    'validation/ring-chronology/RejoiningIsotopeRing.lean',
    'validation/ring-chronology/RelativeDonor.lean',
    'validation/ring-chronology/RelativeOrdered.lean',
    'validation/ring-chronology/RelativeTrees.lean',
    'validation/ring-chronology/ResidualMarkedCage.lean',
    'validation/ring-chronology/ResidualMarkedPairs.lean',
    'validation/ring-chronology/ResidualPhosphorusBranches.lean',
    'validation/ring-chronology/ResidualPhosphorusBranches.mol',
    'validation/ring-chronology/ResidualPhosphorusBranches.spt',
    'validation/ring-chronology/RetainedRingMatchings.lean',
    'validation/ring-chronology/ReturnDuplicateArm.lean',
    'validation/ring-chronology/ReturnDuplicatePriority.lean',
    'validation/ring-chronology/ReturnDuplicateReplay.lean',
    'validation/ring-chronology/RingAtomOrderLaw.lean',
    'validation/ring-chronology/RingClosureConsensus.lean',
    'validation/ring-chronology/RingDuplicateSlotRefusal.lean',
    'validation/ring-chronology/RingGeometryForcing.lean',
    'validation/ring-chronology/RingLigandExchange.lean',
    'validation/ring-chronology/RingLigandReflection.lean',
    'validation/ring-chronology/RingOpeningDonor.lean',
    'validation/ring-chronology/RingPendantInventory.lean',
    'validation/ring-chronology/RingPriorityTransfer.lean',
    'validation/ring-chronology/RingProjectedComponentTotal.lean',
    'validation/ring-chronology/RingRawAuditReplay.lean',
    'validation/ring-chronology/RingRawClosureAudit.lean',
    'validation/ring-chronology/RingRawFirstDifference.lean',
    'validation/ring-chronology/RingReturnItinerary.lean',
    'validation/ring-chronology/RingReturnJunction.lean',
    'validation/ring-chronology/RingReturnPresence.lean',
    'validation/ring-chronology/RingReturnStem.lean',
    'validation/ring-chronology/RingReturnTerminal.lean',
    'validation/ring-chronology/RingReturnWalk.lean',
    'validation/ring-chronology/RootParity.lean',
    'validation/ring-chronology/RootReturns.lean',
    'validation/ring-chronology/RootwardTieSites.lean',
    'validation/ring-chronology/RoutePriorityBounds.lean',
    'validation/ring-chronology/Rule1bDeuteratedConstruction.lean',
    'validation/ring-chronology/Rule1bFocusInference.lean',
    'validation/ring-chronology/Rule1bFocusRegions.lean',
    'validation/ring-chronology/Rule1bLigandConflict.lean',
    'validation/ring-chronology/Rule1bReconstructedRoots.lean',
    'validation/ring-chronology/Rule1bReconstructionWitness.lean',
    'validation/ring-chronology/Rule1bStagedAssignments.lean',
    'validation/ring-chronology/Rule1bStagedIsotopes.lean',
    'validation/ring-chronology/Rule1bStagedReport.lean',
    'validation/ring-chronology/Rule1bStagedTree.lean',
    'validation/ring-chronology/Rule2RealMass.lean',
    'validation/ring-chronology/Rule3Routes.lean',
    'validation/ring-chronology/Rule3TerminalPair.lean',
    'validation/ring-chronology/Rule4aPublicSource.lean',
    'validation/ring-chronology/Rule4bCrossParent.lean',
    'validation/ring-chronology/Rule4bCrossParent.mol',
    'validation/ring-chronology/Rule4bCrossParent.spt',
    'validation/ring-chronology/SaturatedCarbonProfiles.lean',
    'validation/ring-chronology/SaturatedRingAlkylOrder.lean',
    'validation/ring-chronology/SaturatedRingRay.lean',
    'validation/ring-chronology/SaturatedRingSweep.lean',
    'validation/ring-chronology/SaturatedRingTables.lean',
    'validation/ring-chronology/SharedFrameCertificate.lean',
    'validation/ring-chronology/SharedFrameSeparation.lean',
    'validation/ring-chronology/SharedPlanarWitness.lean',
    'validation/ring-chronology/SourceComparisonAgreement.lean',
    'validation/ring-chronology/SparseTwinReport.lean',
    'validation/ring-chronology/SphereQueue.lean',
    'validation/ring-chronology/SpiroClosureOrigins.lean',
    'validation/ring-chronology/SpiroOxaziridine.lean',
    'validation/ring-chronology/SpiroRingSizes.lean',
    'validation/ring-chronology/StereoReferenceSwap.lean',
    'validation/ring-chronology/StibaneInventory.lean',
    'validation/ring-chronology/StrictPathHands.lean',
    'validation/ring-chronology/TargetCopyDirection.lean',
    'validation/ring-chronology/TransitiveEtherPairs.lean',
    'validation/ring-chronology/TransportedRingLigands.lean',
    'validation/ring-chronology/TwoSidedDonors.lean',
    'validation/ring-chronology/UnitClasses.lean',
    'validation/ring-chronology/VS242PublicReport.lean',
    'validation/ring-chronology/VS300SingleAdmission.lean',
    'validation/ring-chronology/centres-rule1b-distance.patch',
    'validation/ring-chronology/centres-target-copy.patch',
    'validation/ring-chronology/check_acyclic_return.py',
    'validation/ring-chronology/check_alkene_auxiliaries.py',
    'validation/ring-chronology/check_alkene_donors.py',
    'validation/ring-chronology/check_alkene_partner_visibility.py',
    'validation/ring-chronology/check_alkene_source_cases.py',
    'validation/ring-chronology/check_betweenanene_identifiers.py',
    'validation/ring-chronology/check_betweenanene_symmetries.py',
    'validation/ring-chronology/check_bond_orientation.py',
    'validation/ring-chronology/check_core_copies.py',
    'validation/ring-chronology/check_core_copy_jmol.py',
    'validation/ring-chronology/check_crosslinked_isotopes.py',
    'validation/ring-chronology/check_crosslinked_span_widths.py',
    'validation/ring-chronology/check_cumulene_interactions.py',
    'validation/ring-chronology/check_cumulene_interior.py',
    'validation/ring-chronology/check_cumulene_ring_family.py',
    'validation/ring-chronology/check_cyclic_alkene.py',
    'validation/ring-chronology/check_decalin_rule5.py',
    'validation/ring-chronology/check_donor_geometry.py',
    'validation/ring-chronology/check_donor_retention.py',
    'validation/ring-chronology/check_endocyclic_closure.py',
    'validation/ring-chronology/check_equal_distance_source.py',
    'validation/ring-chronology/check_figure14_regeneration.py',
    'validation/ring-chronology/check_fixed_auxiliary.py',
    'validation/ring-chronology/check_fused_jmol.py',
    'validation/ring-chronology/check_isotopic_cycloalkylidene.py',
    'validation/ring-chronology/check_nested_ring_demand.py',
    'validation/ring-chronology/check_paired_cyclopropyl_donors.py',
    'validation/ring-chronology/check_promotion_topology.py',
    'validation/ring-chronology/check_recursive_ring_donors.py',
    'validation/ring-chronology/check_rejoining_isotope_ring.py',
    'validation/ring-chronology/check_relative_donor_groups.py',
    'validation/ring-chronology/check_relative_ordered.py',
    'validation/ring-chronology/check_relative_trees.py',
    'validation/ring-chronology/check_root_parity.py',
    'validation/ring-chronology/check_rule3_terminal_pair.py',
    'validation/ring-chronology/check_site_metrics.py',
    'validation/ring-chronology/check_transported_ring_ligands.py',
    'validation/ring-chronology/check_vs242_cross_band.py',
    'validation/ring-chronology/check_vs242_gate_patterns.py',
    'validation/ring-chronology/check_vs265_three_depths.py',
    'validation/ring-chronology/check_vs300_bond_order.py',
    'validation/ring-chronology/enumerate_constitutional_axes.py',
    'validation/ring-chronology/expected.txt',
    'validation/ring-chronology/figure8_geometry.py',
    'validation/ring-chronology/figure8_orbit_replay.py',
    'validation/ring-chronology/figure8_stereoisomers.py',
    'validation/ring-chronology/generate_deep_marked_source.py',
    'validation/ring-chronology/hanson_figure8_sdf.py',
    'validation/ring-chronology/mirror-root.req',
    'validation/ring-chronology/original-root.req',
    'validation/ring-chronology/oxime_compiled_conformers.py',
    'validation/ring-chronology/oxime_methyl_junctions.py',
    'validation/ring-chronology/oxime_multijunction_conformers.py',
    'validation/ring-chronology/oxime_pendant_conformers.py',
    'validation/ring-chronology/published_metric_screen.py',
    'validation/ring-chronology/random-rings/README.md',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/README.md',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/cases.jsonl',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/cumulene-panels.jsonl',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/donor-geometry.md',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/donor-panels.jsonl',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/equidistant-chd.mol',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/interior-interactions.jsonl',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/interior-trienes.jsonl',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/nested-bridge.json',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/nested.json',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/relative-donor.md',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/relative-ordered.md',
    'validation/ring-chronology/random-rings/alkene-auxiliaries/relative-trees.md',
    'validation/ring-chronology/random-rings/axis-priorities/cases.jsonl',
    'validation/ring-chronology/random-rings/axis-priorities/constitutional-counts.tsv',
    'validation/ring-chronology/random-rings/axis-priorities/controls.expected.tsv',
    'validation/ring-chronology/random-rings/axis-priorities/controls.jsonl',
    'validation/ring-chronology/random-rings/axis-priorities/reference.tsv',
    'validation/ring-chronology/random-rings/branched/attachment-ties/cases.jsonl',
    'validation/ring-chronology/random-rings/branched/attachment-ties/holdout.smi',
    'validation/ring-chronology/random-rings/branched/attachment-ties/metadata.json',
    'validation/ring-chronology/random-rings/branched/attachment-ties/reference.tsv',
    'validation/ring-chronology/random-rings/branched/closure-cut.smi',
    'validation/ring-chronology/random-rings/branched/cyclic-sidegroups/cases.jsonl',
    'validation/ring-chronology/random-rings/branched/cyclic-sidegroups/input.smi',
    'validation/ring-chronology/random-rings/branched/cyclic-sidegroups/metadata.json',
    'validation/ring-chronology/random-rings/branched/cyclic-sidegroups/reference.tsv',
    'validation/ring-chronology/random-rings/branched/opposing-controls.smi',
    'validation/ring-chronology/random-rings/branched/opposing-rings.smi',
    'validation/ring-chronology/random-rings/branched/quaternary.smi',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/holdout.smi',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/interventions.jsonl',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/interventions.tsv',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/matrix.smi',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/reference.tsv',
    'validation/ring-chronology/random-rings/branched/ring-size-crossings/witnesses.jsonl',
    'validation/ring-chronology/random-rings/branched/stereogenic.smi',
    'validation/ring-chronology/random-rings/branched/twins/cases.jsonl',
    'validation/ring-chronology/random-rings/branched/twins/metadata.json',
    'validation/ring-chronology/random-rings/branched/twins/reference.tsv',
    'validation/ring-chronology/random-rings/branched/two-marks.smi',
    'validation/ring-chronology/random-rings/coordinate-split/cases.jsonl',
    'validation/ring-chronology/random-rings/coordinate-split/metadata.json',
    'validation/ring-chronology/random-rings/coordinate-split/reference.tsv',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/README.md',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/cases.expected.tsv',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/cases.jsonl',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/holdouts.expected.tsv',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/holdouts.jsonl',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/opsin.tsv',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/pubchem-140927347.json',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/published-endocyclic.tsv',
    'validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/README.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/acyclic-controls.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/azolide-neighbor-weights.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/bond-orientation.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/branched-alkyl-priority.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/cases.jsonl',
    'validation/ring-chronology/random-rings/endocyclic-closure/closure-focus-inference.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/closure-focus-regions.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/closure-origin-bisectors.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/closure-reconstructed-roots.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/closure-staged-reports.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/core-copy-reroot.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/coupled-oxime.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/dialkyl-priority.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/expected.tsv',
    'validation/ring-chronology/random-rings/endocyclic-closure/first-sphere-audit.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/fragment-transfer.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/fused-skeleton-recognition.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/fused-vacancy-weights.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/mancude-positions.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/nitrogen-axis-return.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/odd-mancude-vacancy.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-antipodal-public.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-atom-order.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-circuit-bonds.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-closure-classes.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-closure-exact.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-closure-orbits.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-closure-reflection.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-compiled-conformers.jsonl',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-compiled.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-coupling.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-cycloalkyl.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-deciding-sphere.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-face-exchange.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-junction-choices.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-methyl-junctions.jsonl',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-off-center.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-pendant-conformers.jsonl',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-pendant-decisions.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-raw-auxiliary.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-return-topology.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-stem-prediction.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/oxime-topology-order.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/partner-depth.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/partner-visibility.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/pendant-bond-descriptor.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/pendant-donor-transfer.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/pentalene-diide.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/published-alkyl.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/readers.tsv',
    'validation/ring-chronology/random-rings/endocyclic-closure/retained-ring-systems.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/return-copy-count.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/root-parity.md',
    'validation/ring-chronology/random-rings/endocyclic-closure/vacancy-at-return.md',
    'validation/ring-chronology/random-rings/endocyclic/README.md',
    'validation/ring-chronology/random-rings/endocyclic/cases.jsonl',
    'validation/ring-chronology/random-rings/endocyclic/controls.expected.tsv',
    'validation/ring-chronology/random-rings/endocyclic/controls.jsonl',
    'validation/ring-chronology/random-rings/endocyclic/reference.tsv',
    'validation/ring-chronology/random-rings/mixed-cyclobutanes/cases.jsonl',
    'validation/ring-chronology/random-rings/mixed-cyclobutanes/metadata.json',
    'validation/ring-chronology/random-rings/mixed-cyclobutanes/reference.tsv',
    'validation/ring-chronology/random_ring_rdkit.py',
    'validation/ring-chronology/random_ring_screen.py',
    'validation/ring-chronology/replay-centres.sh',
    'validation/ring-chronology/rule1b_reroot.py',
    'validation/ring-chronology/test_pinned_runner.py',
    'validation/ring-chronology/vs242_branch_words.py',
}

EMBEDDED_INPUTS = {
    'TetraStereo/Engine/CentresRing.lean': (
        'tools/centres10/run_pinned.py', 'tools/centres10/release-1.0.json',
    ),
}
MODULE_NAME = re.compile(r"TetraStereo(?:\.[A-Za-z_][A-Za-z0-9_']*)+")


def allowed(path: str) -> bool:
    parts = PurePosixPath(path).parts
    if not parts or '..' in parts or path.startswith('/'):
        return False
    return (
        path in ROOT_FILES
        or path in AUXILIARY_FILES
        or path in ASSET_FILES
        or (parts[0] == 'TetraStereo' and path.endswith('.lean'))
        or (len(parts) == 2 and parts[0] == 'tools' and parts[1] in TOOLS)
        or (len(parts) == 2 and parts[0] == 'tests' and parts[1].startswith('test_')
            and parts[1].endswith('.py'))
        or (len(parts) == 3 and parts[:2] in
            (('.github', 'workflows'), ('.github', 'ISSUE_TEMPLATE')) and path.endswith('.yml'))
    )


def missing_imports(sources: dict[str, str]) -> list[tuple[str, str]]:
    missing = []
    for module, text in sources.items():
        for dependency in imports(text):
            if (dependency == 'TetraStereo' or dependency.startswith('TetraStereo.')):
                if dependency not in sources:
                    missing.append((module, dependency))
    return missing


def markdown_links(text: str) -> list[str]:
    """Skip matched code spans, whose contents can include SMILES such as [C@H](C)."""
    prose = re.sub(r'(?<!`)(`+)(?!`).*?(?<!`)\1(?!`)', '', text, flags=re.S)
    return re.findall(r'\]\(([^)]+)\)', prose)


def inventory_errors(text: str, source_modules: set[str]) -> list[str]:
    """Check the public module inventory against source modules, excluding the umbrella."""
    try:
        document = json.loads(text)
    except json.JSONDecodeError as error:
        return [f'Invalid source-modules.json: {error}']
    if not isinstance(document, dict) or set(document) != {'version', 'modules'}:
        return ['Invalid source-modules.json: expected only version and modules fields']
    version = document['version']
    if not isinstance(version, int) or isinstance(version, bool) or version != 1:
        return ['Invalid source-modules.json: version must be the integer 1']
    modules = document['modules']
    if not isinstance(modules, list) or not modules:
        return ['Invalid source-modules.json: modules must be a nonempty array']
    if any(not isinstance(module, str) or MODULE_NAME.fullmatch(module) is None
           for module in modules):
        return ['Invalid source-modules.json: modules must contain public TetraStereo.* names']
    duplicates = sorted(module for module, count in Counter(modules).items() if count > 1)
    if duplicates:
        return [f'Duplicate inventory module: {module}' for module in duplicates]
    expected = set(modules)
    actual = source_modules - {'TetraStereo'}
    return (
        [f'Missing inventory module: {module}' for module in sorted(expected - actual)]
        + [f'Unexpected source module: {module}' for module in sorted(actual - expected)]
    )


def embedded_input_errors(root: Path, tracked: set[str]) -> list[str]:
    """Verify the reviewed embedded runtime assets and their build-key fingerprints."""
    errors = []
    for source, assets in EMBEDDED_INPUTS.items():
        if source not in tracked:
            continue
        text = (root / source).read_text(encoding='utf-8')
        for asset in assets:
            target = root / asset
            if asset not in tracked or target.is_symlink() or not target.is_file():
                errors.append(f'Missing tracked embedded input: {source} -> {asset}')
                continue
            relative = '../../' + asset
            if f'include_str "{relative}"' not in text:
                errors.append(f'Missing reviewed include_str binding: {source} -> {asset}')
            digest = hashlib.sha256(target.read_bytes()).hexdigest()
            if f'-- {target.name} SHA-256 {digest}\n' not in text:
                errors.append(f'Stale embedded input fingerprint: {source} -> {asset}')
    return errors


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    entries = subprocess.check_output(['git', '-C', str(root), 'ls-files', '-s', '-z'])
    errors = []
    sources = {}
    auxiliary_sources = {}
    paths = []
    inventory_text = None
    for entry in entries.split(b'\0'):
        if not entry:
            continue
        metadata, raw_path = entry.split(b'\t', 1)
        mode, _, stage = metadata.split()
        path = raw_path.decode('utf-8')
        paths.append(path)
        full = root / path
        if mode not in (b'100644', b'100755') or stage != b'0' or full.is_symlink():
            errors.append(f'Unsupported file mode/stage: {path}')
            continue
        if not allowed(path):
            errors.append(f'Outside source-distribution allowlist: {path}')
            continue
        try:
            if path == REPRODUCTION_ARCHIVE:
                if hashlib.sha256(full.read_bytes()).hexdigest() != REPRODUCTION_SHA256:
                    errors.append(f'Reproduction archive checksum changed: {path}')
                continue
            text = full.read_text(encoding='utf-8')
        except (OSError, UnicodeError) as error:
            errors.append(f'Cannot read tracked file: {path}: {error}')
            continue
        if path == 'source-modules.json':
            inventory_text = text
        elif path.endswith('.lean') and path != 'lakefile.lean':
            if path == 'TetraStereo.lean' or path.startswith('TetraStereo/'):
                sources[path[:-5].replace('/', '.')] = text
            else:
                auxiliary_sources[path] = text
        elif path.endswith('.py'):
            ast.parse(text, filename=path)
        elif path.endswith('.md'):
            for link in markdown_links(text):
                if re.match(r'[a-zA-Z][a-zA-Z0-9+.-]*:', link) or link.startswith('#'):
                    continue
                target = link.split('#', 1)[0]
                if target and not (full.parent / target).exists():
                    errors.append(f'Broken document link: {path} -> {link}')
    if not sources:
        errors.append('No tracked Lean modules')
    if inventory_text is None:
        errors.append('Missing tracked source-modules.json inventory')
    else:
        errors.extend(inventory_errors(inventory_text, set(sources)))
    errors.extend(f'Missing import: {module} -> {dependency}'
                  for module, dependency in missing_imports(sources))
    for path, text in auxiliary_sources.items():
        for dependency in imports(text):
            if (dependency == 'TetraStereo' or dependency.startswith('TetraStereo.')) and dependency not in sources:
                errors.append(f'Missing auxiliary import: {path} -> {dependency}')
    errors.extend(embedded_input_errors(root, set(paths)))
    if errors:
        print('\n'.join(errors))
        return 1
    print(f'Source checks passed: {len(paths)} files, {len(sources)} Lean modules; no Lean build run.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
