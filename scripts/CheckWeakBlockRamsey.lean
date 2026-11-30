import SuccessorTree.Block.CriticalEnvelope
import SuccessorTree.Block.FiniteProfileTests
import SuccessorTree.Block.UnmarkedEndpointRows
import SuccessorTree.Block.RelativeColourDensity
import SuccessorTree.Block.FunctorialInsertionLifts
import SuccessorTree.Block.CoveredWindowReplay
import SuccessorTree.Block.SeededPigeonhole
import SuccessorTree.Block.FiniteWindowPigeonhole
import SuccessorTree.Block.ParityFatObstruction
import SuccessorTree.Block.BranchFirstParityObstruction
import SuccessorTree.Block.MarkedParityExact
import SuccessorTree.Block.MarkedOddWordA4
import SuccessorTree.Block.MarkedCutNonlocality
import SuccessorTree.FatTree.GappedReduction
import SuccessorTree.Block.MarkedCuts
import SuccessorTree.FatTree.GappedBasic

#print axioms SuccessorTree.Block.seededPigeonhole
#print axioms SuccessorTree.Block.seededPigeonhole_pairwise
#print axioms SuccessorTree.Block.finiteProfilePigeonhole
#print axioms SuccessorTree.Block.coveredFrontPigeonhole
#print axioms SuccessorTree.Block.coveredFrontPigeonhole_of_parent
#print axioms SuccessorTree.Block.hasSeededRealisation_of_replay
#print axioms SuccessorTree.Block.singletonRealisation
#print axioms SuccessorTree.Block.fullFront_not_homogeneous
#print axioms SuccessorTree.Block.windowPigeonhole
#print axioms SuccessorTree.Block.finiteWindowProfilePigeonhole
#print axioms SuccessorTree.Block.coveredFrontWindowPigeonhole_of_parent

#print axioms SuccessorTree.Block.ParityFat.weight_evaluate_true
#print axioms SuccessorTree.Block.ParityFat.opposite_head_parity
#print axioms SuccessorTree.Block.ParityFat.oneRowLift_subset_twoStep
#print axioms SuccessorTree.Block.ParityFat.two_first_rows_opposite
#print axioms SuccessorTree.Block.ParityFat.firstRowHomogeneity_false_of_splitting

#print axioms SuccessorTree.Block.ParityFat.equal_residue_among_three_odds
#print axioms SuccessorTree.Block.ParityFat.same_odd_pair_flips
#print axioms SuccessorTree.Block.ParityFat.grouped12_span
#print axioms SuccessorTree.Block.ParityFat.grouped13_span
#print axioms SuccessorTree.Block.ParityFat.grouped23_span
#print axioms SuccessorTree.Block.ParityFat.four_blocks_flip

#print axioms SuccessorTree.Block.MarkedLevelSchedule.between_next
#print axioms SuccessorTree.Block.MarkedIndexReduction.refl
#print axioms SuccessorTree.Block.MarkedIndexReduction.comp
#print axioms SuccessorTree.Block.SeparatedOccurrenceSchedule.toMarked

#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.cut_le_visible
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.visible_lt_next_cut
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.visible_strictMono
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.cut_strictMono
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.toMarkedLevelSchedule

#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.rowExtension_right_cut
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.rowExtension_fixesBelow
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.oneLift_subset_right_cut

#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.ofOld
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.ofOld_cut

#print axioms SuccessorTree.Block.ParityFat.selector12_allowed
#print axioms SuccessorTree.Block.ParityFat.selector13_allowed
#print axioms SuccessorTree.Block.ParityFat.selector23_allowed
#print axioms SuccessorTree.Block.ParityFat.four_marked_blocks_flip

#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.liftTo_split
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.liftTo_subset_level
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.ReductionWitness.index_zero
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.ReductionWitness.trans
#print axioms SuccessorTree.SMTree.FatTree.GappedFatTree.reduces_trans

#print axioms SuccessorTree.Block.ParityFat.firstColour_flip
#print axioms SuccessorTree.Block.ParityFat.no_A4Root_of_fourBlockReduces

#print axioms SuccessorTree.Block.ParityFat.globally_admissible_x11
#print axioms SuccessorTree.Block.ParityFat.split_preserves_global_word
#print axioms SuccessorTree.Block.ParityFat.split_first_not_admissible
#print axioms SuccessorTree.Block.ParityFat.split_next_not_admissible

#print axioms SuccessorTree.Block.coveredWindowReplayPigeonhole
#print axioms SuccessorTree.Block.coveredReplayPigeonhole
#print axioms SuccessorTree.Block.hasCoveredReplay_of_seeded
#print axioms SuccessorTree.Block.constantPadding_no_fullLine
#print axioms SuccessorTree.Block.constantPadding_not_coveredReplay

#print axioms SuccessorTree.Block.leftLift_section
#print axioms SuccessorTree.Block.rightLift_section
#print axioms SuccessorTree.Block.leftLift_comp
#print axioms SuccessorTree.Block.rightLift_comp
#print axioms SuccessorTree.Block.leftLift_id
#print axioms SuccessorTree.Block.rightLift_id

#print axioms SuccessorTree.Block.exists_colourDenseAbove

#print axioms SuccessorTree.Block.endpointFrontier_subset_iff
#print axioms SuccessorTree.Block.exists_cofinalColourDenseAbove
#print axioms SuccessorTree.Block.exists_cofinalVectorDenseAbove

#print axioms SuccessorTree.Block.exists_finiteProfileTests
#print axioms SuccessorTree.Block.chain_profile_hit_unique
#print axioms SuccessorTree.Block.profile_eq_of_tests

#print axioms SuccessorTree.Block.CriticalEnvelope.close_closed
#print axioms SuccessorTree.Block.CriticalEnvelope.close_least
#print axioms SuccessorTree.Block.CriticalEnvelope.close_mono
#print axioms SuccessorTree.Block.CriticalEnvelope.close_idem
#print axioms SuccessorTree.Block.CriticalEnvelope.closed_inter
#print axioms SuccessorTree.Block.CriticalEnvelope.image_close
