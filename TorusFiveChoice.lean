import TorusFiveSplit

/-! Two representative third digits in each block. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def solid (b x : K) := ∀ i, P.F x i=b

theorem activity (ht : Valid T) (f : P.solid b x) (no : ¬ P.solid b y) :
    P.active y := by
  by_contra h
  have g : ∀ i, P.F y i=P.F y 0 := fun i =>
    Classical.byContradiction fun e => h ⟨i,0,e⟩
  exact no (fun i => (g i).trans (P.agrees ht f g))

def many (b : K) := ∃ y z, ¬ P.solid b y ∧ ¬ P.solid b z ∧ y ≠ z

theorem firm_if_many (ht : Valid T) (f : P.solid b x) (two : P.many b)
    (no : ¬ P.solid b y) : (P.section1 y b).StableAt (P.A y) := by
  obtain ⟨r,s,nr,ns,rs⟩ := two
  have a := P.activity ht f no
  by_cases e : r=y
  · exact P.active_pair ht a (show s ≠ y by rw [← e];exact rs.symm) (P.activity ht f ns) b
  exact P.active_pair ht a e (P.activity ht f nr) b

structure Choice (b : K) (h l : K → K) : Prop where
  diff : ∀ u, h u ≠ l u
  pair : ∀ u z, Entry h l u z → P.found u b z
  order : ∀ u (f : P.solid b u), ∃ m, P.Binary f (h u) (l u) m

theorem choose_pair (ht : Valid T) (f : P.solid b x) (two : P.many b) :
    ∃ h l, P.Choice b h l := by
  have pick (u : K) : ∃ h l, h ≠ l ∧ P.found u b h ∧ P.found u b l ∧
      ∀ g : P.solid b u, ∃ m, P.Binary g h l m := by
    by_cases g : P.solid b u
    · obtain ⟨v,_,nv,_⟩ := two
      obtain ⟨i,hi⟩ := P.different (P.activity ht f nv) b
      obtain ⟨h,l,m,q⟩ := P.two_values ht g hi
      exact ⟨h,l,q.diff.symm,q.found.1,q.found.2,fun _ => ⟨m,q⟩⟩
    obtain ⟨h,l,ne,r,s⟩ := P.two_found ht (P.activity ht f g) (P.firm_if_many ht f two g) f
    exact ⟨h,l,ne,r,s,fun w => (g w).elim⟩
  choose h l d a z r using pick
  refine ⟨h,l,d,?_,r⟩
  intro u c e
  rcases e with rfl|rfl
  · exact a u
  exact z u

#print axioms choose_pair
end Torus.Five.Profile.Board
