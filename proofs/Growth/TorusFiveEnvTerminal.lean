import TorusFiveEnvAdmit
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

theorem separate (h i j:K) (p:ℤ) (z:ℕ→ℤ) (n:u≠v):
    Disjoint (lastSet z h i p j u) (lastSet z h i p j v):=
  disjoint_left.mpr (fun _ x y=>unequal x y n rfl)

theorem row_size (h i j:K) (p:ℤ) (z:ℕ→ℤ) :
    matrix z h i p j 0+matrix z h i p j 1+matrix z h i p j 2≤3:=by
  unfold matrix
  rw [←card_union_of_disjoint (separate _ _ _ _ _ (by decide)),
    ←card_union_of_disjoint (disjoint_union_left.mpr
      ⟨separate _ _ _ _ _ (by decide),separate _ _ _ _ _ (by decide)⟩)]
  exact (card_le_univ _).trans (ZMod.card 3).le

theorem terminal (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ):
    let M:=matrix z h i p
    let C:=room z h i p
    ∃a b c:Letter,Profile M 0 a ∧ Profile M 1 b ∧ Profile M 2 c ∧
       fits a b c (C 0) (C 1) (C 2)=true:=by
  obtain ⟨a,A⟩:=profile _ _ (row_size h i 0 p z) (no_three cap h i 0 p)
  obtain ⟨b,B⟩:=profile _ _ (row_size h i 1 p z) (no_three cap h i 1 p)
  obtain ⟨c,D⟩:=profile _ _ (row_size h i 2 p z) (no_three cap h i 2 p)
  exact ⟨a,b,c,A,B,D,required (admissible cap h i p) A B D⟩

#print axioms terminal

end Torus.Pencil.Fuse.Envelope
