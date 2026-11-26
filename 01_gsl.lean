import QuantumInfo.ResourceTheory.SteinsLemma

structure MState_refik (d : Type*) [Fintype d] [DecidableEq d] where
  M : HermitianMat d ℂ
  zero_le : 0 ≤ M
  tr : M.trace = 1


#print axioms SteinsLemma.GeneralizedQSteinsLemma
#print axioms SteinsLemma.limit_hypotesting_eq_limit_rel_entropy
