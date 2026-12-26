import MplusSpectrum
import X20SymplecticNoGo
import X20PolygonHomology
import X20SymmetryBreak

-- AxiomsV2.lean: axiom audit for the v2 and v3 modules. The frozen Axioms.lean is unchanged.
#print axioms MplusSpectrum.sq_eq_three_sq
#print axioms MplusSpectrum.mul_eq_zero
#print axioms MplusSpectrum.det_P
#print axioms MplusSpectrum.det_Q
#print axioms MplusSpectrum.det_A
#print axioms MplusSpectrum.factor_P
#print axioms MplusSpectrum.factor_Q
#print axioms MplusSpectrum.factor_A
#print axioms MplusSpectrum.charPoly_eq_zero_of_eigen
#print axioms MplusSpectrum.P_eigen_unique
#print axioms MplusSpectrum.Q_eigen_unique
#print axioms MplusSpectrum.A_eigen_unique
#print axioms MplusSpectrum.P_dominance
#print axioms MplusSpectrum.Q_dominance
#print axioms MplusSpectrum.A_dominance
#print axioms MplusSpectrum.P_max_eq_Q_max_sq
#print axioms MplusSpectrum.A_max_eq_Q_max_cube
#print axioms X20.TH_symp
#print axioms X20.TV_symp
#print axioms X20.evalWord_symp
#print axioms X20.evalWord_blockDiag
#print axioms X20.all_words_conj
#print axioms X20.trace_B1_eq_trace_B2
#print axioms X20.det_blocks_one
#print axioms X20.charPoly_B1_eq_B2
#print axioms X20.eigenvalue_sets_agree
#print axioms X20.norm_sandwich
#print axioms X20.norm_sandwich_pow
#print axioms X20Polygon.Omega8_skew
#print axioms X20Polygon.Omega8_unimodular_right
#print axioms X20Polygon.tau8_invol
#print axioms X20Polygon.tau8_symp
#print axioms X20Polygon.tauOp_hol_neg
#print axioms X20Polygon.dehnMultiTwist_symp
#print axioms X20Polygon.dehnPair_comm_tau
#print axioms X20Polygon.Bplus_in_H1plus
#print axioms X20Polygon.OmegaPlus_eq_two_J
#print axioms X20Polygon.TH_op_hol_equiv
#print axioms X20Polygon.TV_op_hol_equiv
#print axioms X20Polygon.TH_geom_from_polygon
#print axioms X20Polygon.TV_geom_from_polygon
#print axioms X20Polygon.TH_geom_symp
#print axioms X20Polygon.TV_geom_symp
#print axioms X20Break.TV_geom_not_blockDiag
#print axioms X20Break.TV_geom_breaks_conjD
#print axioms X20Break.M_geom_symp
#print axioms X20Break.charPoly4_M_geom
#print axioms X20Break.reciprocal_reduction
#print axioms X20Break.M_geom_cayley_hamilton
#print axioms X20Break.qM_roots_Q3
#print axioms X20Break.qM_sign_changes
#print axioms X20Break.pM_sign_changes
#print axioms X20Break.joukowsky_strict_mono
#print axioms X20Break.ratio_gt_3_cert
#print axioms X20Break.ratio_gt_31_10_cert
#print axioms X20Break.x20_symmetry_break_certificate
