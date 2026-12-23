import TorusFiveWingShape
import TorusFiveWingBeam
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def spaceAt (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u j:K) :=
   holes (arr z h i p d) (left z h i p d 1) (left z h i p d 2) j u

theorem clear_dir (cap:FitsSlots 3 4 4 z) (g:d≤4) (n:r≠0)
    (H:k∈part z h i p d j u) (E:edge z h i j k l d r) :
    left z h i p d r=3 ∧ beam (arr z h i p d) j u r=0:=by
  have:=total_at H cap r l g (.inl n)
  unfold edge at E
  unfold left
  omega

theorem open_cost (cap:FitsSlots 3 4 4 z) (g:d≤4)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a)
    (A:kind a=3 ∨ kind a=5):qty a-1≤spaceAt z h i p d u j:=by
  obtain ⟨s,F⟩:=H
  obtain ⟨v,w,n,B,D⟩:=multi_form a s A
  rw [←F] at B D
  obtain ⟨k,X⟩:=card_pos.mp B
  by_cases L:1<qty a-1
  · obtain ⟨l,Y,m,Z,ne⟩:=one_lt_card.mp
      (D.symm ▸ L : 1<arr z h i (addDigit p d u) (d+1) j w)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    obtain ⟨c,V,Q⟩:=edge_split X Z (diff X Z n) n
    have T:=single cap ne P Q g U
    have W:=clear_dir cap g U (parent X) P
    have J:=clear_dir cap g V (parent X) Q
    have R:qty a≤3:=by unfold qty;split_ifs <;> omega
    unfold spaceAt holes
    rcases digits b with rfl|rfl|rfl <;> rcases digits c with rfl|rfl|rfl <;>
      first | contradiction | rw [ite_eq_left W,ite_eq_left J];omega
  · by_cases S:qty a-1=0
    · omega
    obtain ⟨l,Y⟩:=card_pos.mp (show 0<arr z h i (addDigit p d u) (d+1) j w by omega)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    have W:=clear_dir cap g U (parent X) P
    unfold spaceAt holes
    rcases digits b with rfl|rfl|rfl
    · contradiction
    · rw [ite_eq_left W];omega
    · rw [ite_eq_left W];omega

theorem many (H:Profile (arr z h i (addDigit p d u) (d+1)) j a):
    arr z h i p d j u=qty a:=by
  obtain ⟨s,F⟩:=H
  change #(take z h i (addDigit p d u) (d+1) j)=_
  rw [←total,F,F,F,form_size]

theorem priced (cap:FitsSlots 3 4 4 z) (g:d≤4)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a) :
    Eligible (arr z h i p d j u) (spaceAt z h i p d u j) (kind a):=by
  rw [many H]
  rcases allowed_form a with E|E
  · have U:=open_cost cap g H E
    obtain ⟨T,P⟩:=alternative a E
    simp [Eligible,alt,T,U,P];omega
  simp [Eligible,E]

#print axioms priced

end Torus.Pencil.Fuse.Wing
