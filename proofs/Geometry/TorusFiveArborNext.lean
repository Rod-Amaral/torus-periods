import TorusFiveArborDepth
import TorusFiveWingField
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def nextType (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K) :=
  childKey (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u

def layout (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) : Map' :=
  fun i u=>nextType z C h i p d u

theorem nextSize (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K):
    points (nextType z C h i p d u)=tag z h i p (d+2) u:=by
  exact (points_col (M:=arr z h i p d) (fun _ _=>(card_le_univ _).trans (ZMod.card 3).le)
    _ _ u).trans (col_count z h i p d u)

theorem layoutSize (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ):
    loadMap (layout z C h p d)=counts z h p (d+2):=by
  funext i u
  exact nextSize _ _ _ _ _ _ _

theorem refines (cap:Plan z B C) (g:d≤B) {S:K→ℕ}
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    Refines (shapes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u) S:=by
  intro j
  have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
  obtain ⟨a,A,D⟩:=H j
  refine ⟨small _ _ B,H.rows j,?_⟩
  rw [D]
  exact Envelope.picks _ _ _ (canPrice (d:=d) (p:=p) cap g A) B


theorem quoteAt (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K) (X:x≤3) (Y:y≤3):
    ask (nextType z C h i p d u) x y=Demand (shapes (arr z h i p d)
      (roomAt z C h i p d 1) (roomAt z C h i p d 2) u) x y:=by
  let R:=shapes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (small _ _
    (show arr z h i p d j u≤3 from (card_le_univ _).trans (ZMod.card 3).le))⟩
  exact ask_case (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩

theorem priceAt (cap:Plan z B C) (g:d+1<B) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) :
    let q:=addDigit p d u
    paid z C q (d+2)+outside z h i q (d+1) 0+
      9*ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2)≤297:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤B)
  have D:=after cap g P E
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤B) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=(decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  rw [show d+1+1=d+2 from rfl] at D
  omega

#print axioms priceAt

end Torus.Pencil.Fuse.Arbor
