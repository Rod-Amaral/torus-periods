import TorusFiveWingBill
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def toll (n a b c:ℕ):Prop :=
  0<n → b≤27 ∧ c≤27 ∧ (n=9 → b≤9 ∧ c≤9) ∧
    (n=6 → a≤72 ∧ (0<b+c → a≤54) ∧ (0<b → 0<c → a≤27)) ∧
    (n=3 → 0<b+c → a≤54)
instance (n a b c:ℕ):Decidable (toll n a b c):=by unfold toll;infer_instance

theorem toll_of {n a b c:ℕ} (X:b≤27) (Y:c≤27)
    (H:a+9*minBill n ((27-b)/9) ((27-c)/9)≤135):toll n a b c:=by
  unfold minBill at H
  unfold toll
  split_ifs at H <;> omega

theorem charge_bound (cap:FitsSlots 3 4 4 z) (B:blocks (arr z h i p 1))
    (L:hits z h i p 3=9 ∨ 0<outside z h i p 1 1 ∨ 0<outside z h i p 1 2)
    (u:K):
    let q:=augment p 3 u
    toll (tag z h i p 3 u) (outside z h i q 2 0) (outside z h i q 2 1) (outside z h i q 2 2):=by
  intro q G
  have V:ActiveAt z h i q 2:=(active _ _ _ _ 2).mpr G
  have X:=cover_cost cap (by decide:2≤4) V 1 (.inl (by decide))
  have Y:=cover_cost cap (by decide:2≤4) V 2 (.inl (by decide))
  have J:thick (arr z h i p 1) ∨ left z h i p 1 1<3 ∨ left z h i p 1 2<3:=by
    rcases L with L|L
    · exact .inl (full L)
    unfold left;omega
  have U (r:K):left z h i p 1 r≤3:=by unfold left;omega
  have T (r:K):left z h i q 2 r≤3:=by unfold left;omega
  have P:=bill B (line_size z h i p 1) J (U 1) (U 2) (T 1) (T 2) u
  rw [col_count] at P
  have D:outside z h i q 2 0+9*minBill (tag z h i p 3 u) (left z h i q 2 1) (left z h i q 2 2)≤135:=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 9 P) _).trans (summary cap h i p u V)
  exact toll_of (by omega) (by omega) D G

theorem at_two (cap:FitsSlots 3 4 4 z) (B:blocks (arr z h i p 1))
    (L:hits z h i p 3=9 ∨ 0<outside z h i p 1 1 ∨ 0<outside z h i p 1 2)
    (u:K):
    let e r:=farther z h p 2 r+3*beam (counts z h p 3) i u r
    toll (tag z h i p 3 u) (e 0) (e 1) (e 2):=by
  have H:=charge_bound cap B L u
  dsimp only at H
  rw [at_digit z h i p 2 u 0,at_digit z h i p 2 u 1,at_digit z h i p 2 u 2] at H
  exact H

#print axioms at_two

end Torus.Pencil.Fuse.Wing
