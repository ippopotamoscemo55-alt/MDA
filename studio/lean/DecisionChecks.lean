import Decision
namespace MDA.DecisionChecks
open MDA.Core MDA.Decision

def indiscrete : Core.Space := ⟨2,[0,3]⟩
def sierpinski : Core.Space := ⟨2,[0,1,3]⟩
def empty : Core.Space := ⟨0,[0]⟩
def f : Formula := .univ "A" .S (.atom (.opened (.var "A")))
def claim : Claim := ⟨2,[0,3],"(all A S (open A))",false⟩

example : check indiscrete f claim = true := by decide
example : check empty f ⟨0,[0],claim.source,true⟩ = true := by decide
example : checkResult indiscrete f none = false := by decide
example : check indiscrete f {claim with value := true} = false := by decide
example : check indiscrete f {claim with n := 3} = false := by decide
example : check indiscrete f {claim with source := "(all A S (closed A))"} = false := by decide
-- The formula is false on both spaces. Swapping them must still invalidate the claim.
example : check sierpinski f {claim with opens := [0,1,3]} = true := by decide
example : check sierpinski f claim = false := by decide
example : check ⟨2,[0]⟩ f {claim with opens := [0]} = false := by decide
example : check empty (.atom (.eq "x" "x")) ⟨0,[0],"(eq x x)",true⟩ = false := by decide
#print axioms MDA.Decision.correct
end MDA.DecisionChecks
