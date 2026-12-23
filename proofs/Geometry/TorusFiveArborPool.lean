import TorusFiveArborBonus
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def pool (k:ℕ):List Vec := deck k ++ bonus k

theorem poolAt (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ) (u i:K):
    let R:=stepCode (layout z C h p d) (avail z C h p (d+1) 1) (avail z C h p (d+1) 2) u
    pool (R i)≠[] → encode (layout z C h (addDigit p d u) (d+1) i)∈pool (R i):=by
  intro R N
  by_cases E:deck (R i)=[]
  · have F:bonus (R i)≠[]:=by simpa only [pool,E,List.nil_append] using N
    apply List.mem_append_right
    dsimp only [R,stepCode] at F
    simp only [layoutSize,show d+2=d+1+1 from rfl,←nextRoom] at F
    obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) (by omega : d≤B)
    have D:=bonusRule P (refines (p:=p) (u:=u) cap (by omega : d≤B) P)
      (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _) (canPay cap h i _ g)
    dsimp only [R,stepCode]
    simp only [layoutSize,show d+2=d+1+1 from rfl,←nextRoom]
    exact D F
  exact List.mem_append_left _ (follows cap g h p u i E)

theorem relaxRow {m s t w:ℕ} (H:fitsRow (layout z C h p d) x y m id)
    (X:x≤s) (Y:y≤t) (S:s≤9) (T:t≤9) (W:m≤w):
    fitsRow (layout z C h p d) s t w id:=by
  intro i u E
  obtain ⟨A,D,F⟩:=H i u E
  refine ⟨A.trans X,D.trans Y,le_trans ?_ (F.trans W)⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simp only [roomFor,layout,id]
  have V (a b:ℕ) (g:a≤9):slack a b≤3:=by unfold slack;omega
  rw [quoteAt _ _ _ _ _ _ _ (V _ _ S) (V _ _ T),quoteAt _ _ _ _ _ _ _
    (V _ _ (X.trans S)) (V _ _ (Y.trans T))]
  apply relax _ _ _ (V _ _ S) (V _ _ T)
  · intro j
    exact small _ _ ((card_le_univ _).trans (ZMod.card 3).le)
  all_goals unfold slack;omega

def barred (v:Vec) (x y m:ℕ) : Prop :=
  pool v.1≠[] ∧ pool v.2.1≠[] ∧ pool v.2.2≠[] ∧
  ∀a∈pool v.1,∀b∈pool v.2.1,∀c∈pool v.2.2,
    ¬fitsRow (trio a b c) x y m id ∧ ¬fitsRow (trio a b c) y x m id
set_option synthInstance.maxSize 5000
instance (v:Vec) (x y m:ℕ):Decidable (barred v x y m):=by unfold barred;infer_instance

theorem barRule {R:K→ℕ} {m s t w:ℕ} (Q:barred (arrangementOf R) s t w)
    (H:∀i:K,pool (R i)≠[] → encode (M i)∈pool (R i))
    (W:fitsRow M x y m id) (X:x=s) (Y:y=t) (D:m=w):False:=by
  subst s t w
  have P {i:K} {a:ℕ} (U:R i=a) (V:pool a≠[]):encode (M i)∈pool a:=by
    subst a;exact H i V
  obtain ⟨A,B,C,T⟩:=Q
  obtain ⟨i,U,⟨V,Z⟩|⟨V,Z⟩⟩:=arrangementOf.order R _ rfl
  · have E:=T _ (P U A) _ (P V B) _ (P Z C)
    rw [in_order] at E
    exact E.1 (W.rotate i)
  have E:=T _ (P U A) _ (P V B) _ (P Z C)
  rw [reverse_order] at E
  exact E.2 (W.invert i)

#print axioms poolAt
#print axioms relaxRow
#print axioms barRule

end Torus.Pencil.Fuse.Arbor
