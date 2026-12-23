import TorusFiveWingBanned
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def blocksAt (n:ℕ):List Vec:=
   match n with
   | 1 => [(2,4,7),(0,6,4),(0,2,11)]
   | 2 => [(1,4,4)]
   | 3 => [(4,6,2),(2,4,6)]
   | 4 => [(2,4,6),(4,6,2)]
   | 5 => [(1,3,7)]
   | 6 => [(4,4,7),(3,3,10)]
   | 7 => [(6,6,6)]
   | 8 => [(1,4,6)]
   | 9 => [(1,5,6)]
   | 10 => [(4,6,2)]
   | 11 => [(2,6,5)]
   | 12 => [(2,6,6)]
   | 13 => [(2,4,9),(5,9,4),(2,7,5),(4,6,5)]
   | 14 => [(4,6,5)]
   | 15 => [(1,4,2)]
   | 16 => [(1,5,3)]
   | 17 => [(0,5,5),(1,5,0),(0,4,6),(1,1,3)]
   | 18 => [(1,5,3),(5,5,0)]
   | 19 => [(0,6,5),(1,1,4)]
   | 20 => [(3,4,7),(0,6,0)]
   | 21 => [(4,4,4)]
   | 22 => [(4,4,0)]
   | 23 => [(1,4,0)]
   | 24 => [(5,5,4)]
   | 25 => [(0,4,0)]
   | 26 => [(0,7,0),(0,4,7)]
   | 27 => [(0,1,1)]
   | 28 => [(0,7,0),(1,4,7)]
   | _ => []

abbrev Book:=List (Vec×ℕ)
def rulebook:Book:=[
   ((3562,3562,3562),1),
   ((1779,1779,3557),2),
   ((1797,1797,1797),3),
   ((357,1797,1797),4),
   ((3559,3559,3562),5),
   ((3738,3738,3738),6),
   ((1794,1794,1797),3),
   ((357,1794,1794),3),
   ((0,1793,1793),7),
   ((0,353,1793),7),
   ((19,1953,1953),8),
   ((21,1793,1953),9),
   ((354,1794,1797),10),
   ((354,357,1794),11),
   ((354,354,1797),12),
   ((18,1793,1793),13),
   ((18,353,1793),14),
   ((21,1793,1793),14),
   ((21,353,1793),14),
   ((1953,1953,1953),15),
   ((1793,1793,1953),16),
   ((1952,1952,1952),17),
   ((1792,1792,1952),18),
   ((1792,1952,1952),19),
   ((890,3563,3563),20),
   ((0,1782,3557),21),
   ((886,1787,3559),22),
   ((887,3563,3563),20),
   ((886,1963,3559),23),
   ((0,1781,1957),24),
   ((886,3559,3562),23),
   ((886,3559,3559),25),
   ((0,719,719),26),
   ((0,0,711),27),
   ((79,79,719),28)]

def ruleId (s:Vec):Book→ℕ
  | []=>0
  | e::l=>if e.1=s then e.2 else ruleId s l

def safety (n a b c:ℕ):Prop :=
  ∀d∈blocksAt n, 3*d.1≤min a b+2 → 3*d.2.1≤max a b+2 → 3*d.2.2≤c+2 → False
instance (n a b c:ℕ):Decidable (safety n a b c):=by unfold safety;infer_instance

def Authenticated (l:Book):Prop :=
  ∀e∈l,∀d∈blocksAt e.2,Banned e.1 d.1 d.2.1 d.2.2

theorem authenticated_cons {s:Vec} {n:ℕ} {l:Book}
    (H:∀d∈blocksAt n,Banned s d.1 d.2.1 d.2.2) (T:Authenticated l):
    Authenticated ((s,n)::l):=by
  intro e E
  rcases List.mem_cons.mp E with rfl|W
  · exact H
  exact T e W

theorem Authenticated.safe {l:Book} {s:Vec} {a b c:ℕ} (H:Authenticated l) (G:avoids s a b c):
    safety (ruleId s l) a b c:=by
  induction l with
  | nil=>simp [safety,ruleId,blocksAt]
  | cons e l ih=>
    rw [ruleId]
    split
    next q=>
      intro d D
      rw [←q] at G
      exact G _ _ _ (H e List.mem_cons_self _ D)
    exact ih fun f W=>H f (List.mem_cons_of_mem _ W)

#print axioms Authenticated.safe

end Torus.Pencil.Fuse.Wing
