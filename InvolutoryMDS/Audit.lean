import InvolutoryMDS.Main

/-!
# Axiom Audit

Run `lake env lean InvolutoryMDS/Audit.lean` to inspect the exact kernel axioms
used by every master theorem across all six certified diffusion circuits.
Expected output: strictly standard axioms (at most `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

#print axioms InvolutoryMDS.all_six_involutory_mds_circuits_verified

#print axioms InvolutoryMDS.Cert32_d4_73.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d4_73.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d4_73.involutive
#print axioms InvolutoryMDS.Cert32_d4_73.full_mds

#print axioms InvolutoryMDS.Cert32_d5_69.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d5_69.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d5_69.involutive
#print axioms InvolutoryMDS.Cert32_d5_69.full_mds

#print axioms InvolutoryMDS.Cert32_d6_68_sxor.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d6_68_sxor.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d6_68_sxor.involutive
#print axioms InvolutoryMDS.Cert32_d6_68_sxor.all_gates_in_place
#print axioms InvolutoryMDS.Cert32_d6_68_sxor.full_mds

#print axioms InvolutoryMDS.Cert32_d3_87.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d3_87.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert32_d3_87.involutive
#print axioms InvolutoryMDS.Cert32_d3_87.full_mds

#print axioms InvolutoryMDS.Cert16_d4_38.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert16_d4_38.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert16_d4_38.involutive
#print axioms InvolutoryMDS.Cert16_d4_38.full_mds

#print axioms InvolutoryMDS.Cert16_d5_37.diff_branch_number_ge_5
#print axioms InvolutoryMDS.Cert16_d5_37.linear_branch_number_ge_5
#print axioms InvolutoryMDS.Cert16_d5_37.involutive
#print axioms InvolutoryMDS.Cert16_d5_37.full_mds
