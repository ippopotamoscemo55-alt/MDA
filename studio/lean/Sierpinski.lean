-- MDA/1. This file checks one finite witness, not the general translation.
-- Left: (all x X (all y X (ex U O (imp (not (eq x y)) (not (iff (in x U) (in y U)))))))
-- Right: (all x X (closed (sing x)))
namespace MDAWitness
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
def pts : List Nat := List.range 2
def full : Nat := 3
def subs : List Nat := List.range (full + 1)
def opens : List Nat := [0, 1, 3]
def complMask (s : Nat) : Nat := full ^^^ s
def closedSets := opens.map complMask
def inside (s : Nat) := opens.foldl (fun a b => if (b &&& s) == b then a ||| b else a) 0
def closureMask (s : Nat) := complMask (inside (complMask s))
def topology : Bool := opens.contains 0 && opens.contains full &&
  opens.all (fun a => decide (a ≤ full) && opens.all (fun b =>
    opens.contains (a &&& b) && opens.contains (a ||| b)))
def premise : Bool := (pts.all (fun v0 => (pts.all (fun v1 => (opens.any (fun v2 => ((!(!(v0 == v1))) || (!((Nat.testBit v2 v0) == (Nat.testBit v2 v1))))))))))
def conclusion : Bool := (pts.all (fun v0 => (closedSets.contains (Nat.shiftLeft 1 v0))))
theorem certificate : (topology && premise && (!conclusion)) = true := by decide
#print axioms certificate
end MDAWitness

