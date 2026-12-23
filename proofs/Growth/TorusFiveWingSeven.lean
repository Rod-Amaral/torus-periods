import TorusFiveWingStart
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def unitsFor (g:ℕ):ℕ:=
   match g with
   | 1=>1
   | 11=>2
   | 111=>3
   | 33 | 113=>4
   | 133=>5
   | 333 | 344=>6
   | 446=>7
   | 566=>8
   | 777=>9
   | _=>0

def shapeIndex (x y z:ℕ) : ℕ:=1000000*low3 x y z+1000*mid3 x y z+high3 x y z

def admissibleTriple (n:ℕ) : Bool:=
  match n with
  | 777 | 1566 | 11446 | 111333 | 113133 | 1011344 | 1033113 => true
  | _ => false

def initialTriple (f:K→ℕ):Bool:=admissibleTriple (shapeIndex (f 0) (f 1) (f 2))
def Recorded (M:Map') : Prop:= initialTriple (signature M)=true ∧
   ∀u:K,span M u=3*unitsFor (signature M u)
instance (M:Map'):Decidable (Recorded M):=by unfold Recorded;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem seven_shapes : ∀a b c d e f:K,GoodStart (panel a b c d e f) → Recorded (panel a b c d e f):=by
  decide +kernel

theorem seven (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h:K):
    Recorded (counts (trim z) h p 2):=by
  have cap:FitsSlots 3 4 4 (trim z):=Feasible.slots (b:=4) (by decide:0<4) H
  have W:=initial H E h
  have T (i:K):Listed (counts (trim z) h p 2 i):=
    listed cap (by decide:0≤4) (first_blocks cap.lip h i p) (E h i)
  obtain ⟨a,b,A⟩:=T 0
  obtain ⟨c,d,C⟩:=T 1
  obtain ⟨e,f,F⟩:=T 2
  have J:counts (trim z) h p 2=panel a b c d e f:=by
    funext j u
    rcases digits j with rfl|rfl|rfl
    · exact A u
    · exact C u
    exact F u
  rw [J] at W ⊢
  exact seven_shapes a b c d e f W

def design (z:ℕ→ℤ) (p:ℤ):Map':=fun h=>signature (counts z h p 2)
def populations (M:Map'):Map':=fun h u=>unitsFor (M h u)
theorem by_branch (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h u:K):
    strip (trim z) h p 2 u=3*unitsFor (design (trim z) p h u):=by
  rw [←total_strip]
  exact (seven H E h).2 u

theorem more_distant (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h u r:K):
    farther (trim z) h (augment p 2 u) 2 r=3*beam (populations (design (trim z) p)) h u r:=by
  unfold farther strip
  have P (g s:K):bulk (trim z) g (augment (augment p 2 u) 2 s) 3=strip (trim z) g p 2 (u+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus p 2 u s)
  rw [P,P,by_branch H E,by_branch H E,←mul_add,←sub_eq_add_neg]
  rfl

#print axioms seven
#print axioms more_distant

end Torus.Pencil.Fuse.Wing
