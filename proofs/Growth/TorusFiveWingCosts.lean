import TorusFiveWingSeven
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def ask (k x y:ℕ):ℕ:=later (k/100) (k/10%10) (k%10) x y
def loadMap (M:Map') : Map':=fun i u=>points (M i u)
def localCost (k s t w:ℕ):Prop :=
  0<points k → s≤9 ∧ t≤9 ∧ w+3*ask k (slot s) (slot t)≤45
instance (k s t w:ℕ):Decidable (localCost k s t w):=by unfold localCost;infer_instance

def within (M:Map') (x y:ℕ):Prop :=
  ∀i u:K,localCost (M i u) (x+beam (loadMap M) i u 1) (y+beam (loadMap M) i u 2)
    (18-x-y+beam (loadMap M) i u 0)
instance (M:Map') (x y:ℕ):Decidable (within M x y):=by unfold within;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem ask_case : ∀a b c:Type6,∀x y:Fin 4,ask (key a b c) x y=later a b c x y:=by
  decide +kernel

theorem quote_for (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u:K) (X:x≤3) (Y:y≤3):
    ask (future z h i p d u) x y=Demand (shapes (arr z h i p d)
      (left z h i p d 1) (left z h i p d 2) u) x y:=by
  let R:=shapes (arr z h i p d) (left z h i p d 1) (left z h i p d 2) u
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (small _ _
    (show arr z h i p d j u≤3 from (card_le_univ _).trans (ZMod.card 3).le))⟩
  exact ask_case (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩

theorem load_lines (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ):
    loadMap (lines z h p d)=counts z h p (d+2):=by
  funext i u
  exact future_size z h i p d u

theorem covered (cap:FitsSlots 3 4 4 z)
    (X:farther z h p 2 1=3*x) (Y:farther z h p 2 2=3*y)
    (Z:farther z h p 2 0=3*(18-x-y)):
    within (lines z h p 1) x y:=by
  intro i u
  rw [load_lines]
  unfold localCost lines
  rw [future_size]
  intro G
  have V:ActiveAt z h i (augment p 3 u) 2:=(active _ _ _ _ 2).mpr G
  have A:=cover_cost cap (by decide:2≤4) V 1 (.inl (by decide))
  have B:=cover_cost cap (by decide:2≤4) V 2 (.inl (by decide))
  have T:=summary cap h i p u V
  have val (r:K):left z h i (augment p 3 u) 2 r≤3:=by unfold left;omega
  have W:outside z h i (augment p 3 u) 2 0+9*ask (future z h i p 1 u)
      (left z h i (augment p 3 u) 2 1) (left z h i (augment p 3 u) 2 2)≤135:=by
    rw [quote_for _ _ _ _ _ _ (val 1) (val 2)]
    exact T
  simp only [left,at_digit z h i p 2 u,X,Y,Z,slot,mul_add,show (1:ℕ)+2=3 by decide] at A B W ⊢
  omega

theorem within_for (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h u:K):
    let N:=populations (design (trim z) p)
    within (lines (trim z) h (augment p 2 u) 1) (beam N h u 1) (beam N h u 2):=by
  intro N
  have cap:FitsSlots 3 4 4 (trim z):=Feasible.slots (b:=4) (by decide:0<4) H
  have X:=more_distant H E h u 1
  have Y:=more_distant H E h u 2
  apply covered cap X Y
  have V (g:K):bulk (trim z) g (augment p 2 u) 2=27:=packed_bulk (fun i=>E.fixed g i u)
  have D:=far_sum (trim z) h (augment p 2 u)
  rw [V,V,X,Y] at D
  omega

#print axioms covered
#print axioms within_for

end Torus.Pencil.Fuse.Wing
