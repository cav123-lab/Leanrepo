/-
  Post-repair trust boundary.

  Run:  lake env lean VerifyUnsound.lean

  Before the repair this file printed a `False` whose axiom set contained
  `QSVT.qsp_characterization`. It should now print no `False` at all, and the
  QSVT endpoints should rest on exactly the two intended axioms.
-/
import QSVT.Unsound
import QSVT.Theorem
import QSVT.Applications

open QSVT

-- NOW PROVED DIRECTLY. Expect no QSVT axioms at all.
#print axioms QSVT.chebT_achievable
#print axioms QSVT.W_mul_W
#print axioms QSVT.W_pow_entry

-- The axiom's base cases, also proved. Expect no QSVT axioms.
#print axioms QSVT.qsp_characterization_zero
#print axioms QSVT.qsp_characterization_one

-- Expect: the same plus qubitization_lifting.
#print axioms QSVT.qsvt_theorem

-- Expect: the above plus inverse_poly_exists.
#print axioms QSVT.qsvt_matrix_inversion

-- Proved outright — expect no QSVT axioms at all.
#print axioms QSVT.qspSequence_unitary
#print axioms QSVT.qsvtCircuit_unitary
#print axioms QSVT.chebTPoly_natDegree
#print axioms QSVT.qspPoly_singleton_re
