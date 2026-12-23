import TorusFiveWingCarry
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R S:K→ℕ}

theorem budget {p:ℤ} {d:ℕ} {R:K→ℕ} (cap:FitsSlots 3 4 4 z) (pos:0<d) (g:d≤4)
    (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    flow z h i p d+9*Price R≤81+54*(4-d):=by
  by_cases e:d=4
  · subst d
    exact last_price cap H V
  obtain ⟨u,T,U⟩:=carry cap g H V
  obtain ⟨S,P⟩:=pack cap h i (addDigit p d u) g
  have E:=budget (d:=d+1) cap (by omega) (by omega) P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  have W:=distribute_sum z h i p pos
  have A:=cover_cost cap g V 1 (.inl (by decide))
  have B:=cover_cost cap g V 2 (.inl (by decide))
  have D:=credit_for (R:=R) (x:=left z h i p d 1) (y:=left z h i p d 2)
    H.rows (by unfold left;omega) (by unfold left;omega)
  omega
termination_by 4-d
decreasing_by omega

theorem pending (cap:FitsSlots 3 4 4 z) (g:d<4) (H:Cells (arr z h i p d) R)
    (V:ActiveAt z h i p d):
    outside z h i p d 0+9*Demand R (left z h i p d 1) (left z h i p d 2)
    ≤81+54*(3-d):=by
  obtain ⟨u,T,U⟩:=carry cap g.le H V
  obtain ⟨S,P⟩:=pack cap h i (addDigit p d u) g.le
  have E:=budget (d:=d+1) cap (by omega) (by omega) P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  omega

theorem four_digits (cap:FitsSlots 3 4 4 z)
    (H:Cells (arr z h i p 2) R) (V:ActiveAt z h i p 2):
    outside z h i p 2 0+9*Demand R (left z h i p 2 1) (left z h i p 2 2)≤135:=
  pending cap (by decide) H V

#print axioms budget
#print axioms pending
#print axioms four_digits

end Torus.Pencil.Fuse.Wing
