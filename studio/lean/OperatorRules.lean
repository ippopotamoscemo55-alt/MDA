import Discovery
namespace MDA.Discovery
universe u
variable {X : Type u} (s : Space X) (A : X → Prop)
def N (x : X) := ¬ A x

theorem nId : N (N A) = A := by
  funext x
  simp [N]

theorem iNeg : I s (N A) = N (K s A) := by
  rw [iDual]
  change N (K s (N (N A))) = _
  rw [nId]

theorem kNeg : K s (N A) = N (I s A) := by
  rw [iDual]
  exact (nId _).symm

theorem iKiK : I s (K s (I s (K s A))) = I s (K s A) := by
  have up := kMono s _ _ (iSub s (K s A))
  rw [kId] at up
  have down := iMono s _ _ (kExt s (I s (K s A)))
  rw [iId] at down
  funext x
  exact propext ⟨iMono s _ _ up x, down x⟩

theorem kIkI : K s (I s (K s (I s A))) = K s (I s A) := by
  have up := kMono s _ _ (iSub s (K s (I s A)))
  rw [kId] at up
  have down := iMono s _ _ (kExt s (I s A))
  rw [iId] at down
  funext x
  exact propext ⟨up x,kMono s _ _ down x⟩

#print axioms iNeg
#print axioms kNeg
#print axioms iKiK
#print axioms kIkI
end MDA.Discovery
