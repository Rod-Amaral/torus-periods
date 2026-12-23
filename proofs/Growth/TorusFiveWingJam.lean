import TorusFiveWingNarrow
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R S:K→ℕ}
theorem fixed_case : ∀a b c:Type6,∀x y:Fin 3,key a b c=112→
    x.val+y.val+later a b c x y≤6→
      x.val=0 ∧ y.val=0 ∧ later a b c x y=6:=by decide +kernel

theorem fixed_price (H:Cells M R) (N:narrow R)
    (X:x≤2) (Y:y≤2) (E:x+y+Demand R x y≤6):
    x=0 ∧ y=0 ∧ Demand R x y=6:=
  fixed_case ⟨R 0,Nat.lt_succ_iff.mpr (H.rows 0)⟩ ⟨R 1,Nat.lt_succ_iff.mpr (H.rows 1)⟩
    ⟨R 2,Nat.lt_succ_iff.mpr (H.rows 2)⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ N E

theorem jam (cap:FitsSlots 3 4 4 z) (H:Cells (arr z h i p 3) R) (N:narrow R)
    (V:ActiveAt z h i p 3) (T:81≤flow z h i p 3)
    (A:0<outside z h i p 3 1) (B:0<outside z h i p 3 2):
    outside z h i p 3 1=27 ∧ outside z h i p 3 2=27 ∧ outside z h i p 3 0=27:=by
  have P:=cover_cost cap (by decide:3≤4) V 1 (.inl (by decide))
  have Q:=cover_cost cap (by decide:3≤4) V 2 (.inl (by decide))
  have D:=distribute_sum z h i p (by decide:0<3)
  have E:=pending cap (by decide) H V
  have J:left z h i p 3 1≤2:=by unfold left;omega
  have L:left z h i p 3 2≤2:=by unfold left;omega
  have F:=fixed_price H N J L (by omega)
  omega

theorem pressure (cap:FitsSlots 3 4 4 z)
    (P:hits z h i p 4=9) (Q:81≤outside z h i p 2 0)
    (U:v=i+1 ∨ v=i-1) (T:hits z h v p 4=9) (W:81≤outside z h v p 2 0):
    ∃u:K,∃S,Cells (arr z h i (augment p 4 u) 3) S ∧ narrow S ∧
       outside z h i (augment p 4 u) 3 1=27 ∧ outside z h i (augment p 4 u) 3 2=27 ∧
       outside z h i (augment p 4 u) 3 0=27:=by
  obtain ⟨R,H⟩:=pack cap h i p (by decide:1≤4)
  obtain ⟨G,E⟩:=arranged cap Q
  obtain ⟨u,F⟩:=special_at H (full P) G E
  obtain ⟨S,A⟩:=pack cap h i (addDigit p 2 u) (by decide:2≤4)
  have N:narrow S:=narrow_of (loose (p:=p) cap A) F
  have V:ActiveAt z h i (augment p 4 u) 3:=(active _ _ _ _ 3).mpr ((crowded cap P Q).1 u)
  have M (r:K):0<outside z h i (augment p 4 u) 3 r:=by
    have B:=at_digit z h i p 3 u r
    change outside z h i (augment p 4 u) 3 r=farther z h p 3 r+3*beam (counts z h p 4) i u r at B
    rw [B,beam]
    have J:= (crowded cap T W).1
    unfold counts
    rcases U with rfl|rfl
    · have:=J (u+r);omega
    have:=J (u-r);omega
  exact ⟨u,S,A,N,jam cap A N V (Q.trans (next_flow z h i 2 (keep p 2 u))) (M 1) (M 2)⟩

#print axioms pressure

end Torus.Pencil.Fuse.Wing
