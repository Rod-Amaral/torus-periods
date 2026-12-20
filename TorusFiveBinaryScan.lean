import TorusFiveBinaryFour

/-! Classify the completions of a fixed quadrangle over the field of seven elements. -/
namespace Torus.BinaryCases.Seven
abbrev K := ZMod 7
abbrev P := XY 7

def grid : List P := [(2,3),(2,4),(2,5),(2,6),(3,2),(3,4),(3,5),(3,6),(4,2),(4,3),
  (4,5),(4,6),(5,2),(5,3),(5,4),(5,6),(6,2),(6,3),(6,4),(6,5)]

def shapes : List (List P) :=
  [[(2,3),(3,2),(5,6),(6,5)],
   [(2,4),(4,6),(5,2),(6,3)],
   [(2,5),(3,6),(4,2),(6,4)],
   [(2,6),(3,5),(4,3),(5,4)],
   [(3,4),(4,5),(5,3),(6,2)]]

def allowed (a : P) := a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ a.1 ≠ 1 ∧ a.2 ≠ 1 ∧ a.1 ≠ a.2

instance (a : P) : Decidable (allowed a) := by unfold allowed; infer_instance

def edge (a b : P) := a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ a.1*b.2 ≠ a.2*b.1 ∧ det (1,1) a b ≠ 0
instance (a b : P) : Decidable (edge a b) := by unfold edge; infer_instance

theorem grid_complete : ∀ a : P, allowed a → a ∈ grid := by decide +kernel

def covers (T : List P) := shapes.any fun S => S.all fun x => T.contains x

def rowTest (a : P) : Bool :=
  grid.all fun b => !decide (edge a b) ||
    grid.all fun c => !(decide (edge a c) && decide (edge b c) && decide (det a b c ≠ 0)) ||
      grid.all fun d => !(decide (edge a d) && decide (edge b d) && decide (edge c d) &&
        decide (det a b d ≠ 0) && decide (det a c d ≠ 0) && decide (det b c d ≠ 0)) ||
          covers [a,b,c,d]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem rows : grid.all rowTest := by decide +kernel

def fits (S T : List P) :=
  S.all fun a => S.all fun b => decide (a=b) || T.all fun c => decide (det a b c ≠ 0)

theorem no_three : shapes.all (fun A => shapes.all fun B => shapes.all fun C =>
    !(fits A B && fits B A && fits A C && fits C A && fits B C && fits C B)) := by decide +kernel

#print axioms grid_complete
#print axioms rows
#print axioms no_three
end Torus.BinaryCases.Seven
