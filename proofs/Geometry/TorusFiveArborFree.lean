import TorusFiveArborShape
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def vacant (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u j:K) :=
   holes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) j u

theorem freeDir (cap:Plan z B C) (g:d≤B) (n:r≠0)
    (H:k∈part z h i p d j u) (E:edge z h i j k l d r) :
    roomAt z C h i p d r=3 ∧ beam (arr z h i p d) j u r=0:=by
  have:=lineCap H cap r l g (.inl n)
  unfold edge at E
  have P:=low_fund z C p d r
  unfold roomAt
  omega

theorem vacantCount (cap:Plan z B C) (g:d≤B)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a)
    (A:kind a=3 ∨ kind a=5):qty a-1≤vacant z C h i p d u j:=by
  obtain ⟨s,F⟩:=H
  obtain ⟨v,w,n,B,D⟩:=multi_form a s A
  rw [←F] at B D
  obtain ⟨k,X⟩:=card_pos.mp B
  by_cases L:1<qty a-1
  · obtain ⟨l,Y,m,Z,ne⟩:=one_lt_card.mp
      (D.symm ▸ L : 1<arr z h i (addDigit p d u) (d+1) j w)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    obtain ⟨c,V,Q⟩:=edge_split X Z (diff X Z n) n
    have T:=separate cap ne P Q g (.inl U)
    have W:=freeDir cap g U (parent X) P
    have J:=freeDir cap g V (parent X) Q
    have R:qty a≤3:=by unfold qty;split_ifs <;> omega
    unfold vacant holes
    rcases digits b with rfl|rfl|rfl <;> rcases digits c with rfl|rfl|rfl <;>
      first | contradiction | rw [ite_eq_left W,ite_eq_left J];omega
  · by_cases S:qty a-1=0
    · omega
    obtain ⟨l,Y⟩:=card_pos.mp (show 0<arr z h i (addDigit p d u) (d+1) j w by omega)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    have W:=freeDir cap g U (parent X) P
    unfold vacant holes
    rcases digits b with rfl|rfl|rfl
    · contradiction
    · rw [ite_eq_left W];omega
    · rw [ite_eq_left W];omega

theorem canPrice (cap:Plan z B C) (g:d≤B)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a) :
    Eligible (arr z h i p d j u) (vacant z C h i p d u j) (kind a):=by
  rw [many H]
  rcases allowed_form a with E|E
  · have U:=vacantCount cap g H E
    obtain ⟨T,P⟩:=alternative a E
    simp [Eligible,alt,T,U,P];omega
  simp [Eligible,E]


#print axioms canPrice

end Torus.Pencil.Fuse.Arbor
