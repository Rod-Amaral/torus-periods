import TorusFiveTrioRay
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem projection (H:Label z) (u:Feasible 3 (a+2) (n+2) z)
    (flat:¬Active (root 3 z)) (i j r:T) (x:ℕ) :
    load (a+2) 1 r z (put i (put j x))=
      ray (frequent H) (single H) i (color z i j) r*3^a+
      3*load (a+1) 1 r (child z i) (put j x) := by
  rw [load_step u.lip,scale_cross u.lip flat,H.cross u.lip flat]

theorem maximum (H:Label z) (u:Feasible 3 (a+2) (n+2) z)
    (flat:¬Active (root 3 z)) (i j:T) (nr:r≠0) :
    ray (frequent H) (single H) i (color z i j) r≤3 := by
  have B:=load_any (d:=1) u.free (put_lt i (put_lt j (Nat.pow_pos (by decide:0<3) (n:=a)))) nr
  rw [projection H u flat,pow_succ'] at B
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) B) (Nat.pow_pos (by decide:0<3))

theorem Label.result (H:Label z) (u:Feasible 3 (a+2) (n+2) z)
    (flat:¬Active (root 3 z)) :
    let M:=frequent H
    let R:=single H
    (∃i:T,openRay M R i ∧ core M R i 1+core M R i 2≤4) ∧
    ((∃i:T,rich M R i) ∨ ∃i:T,pair M R i) := by
  exact test _ _ H.rare (fun i=>⟨maximum H u flat i (H.A i) (by decide),
    maximum H u flat i (H.A i) (by decide),maximum H u flat i (H.C i) (by decide),
    maximum H u flat i (H.C i) (by decide)⟩)

theorem direct (H:Label z) (u:Feasible 3 2 (n+2) z) (flat:¬Active (root 3 z))
    (nr:r≠0) (pos:0<ray (frequent H) (single H) i (color z i j) r) :
    load 2 1 r z (put i j.val)=ray (frequent H) (single H) i (color z i j) r := by
  have v:=load_any (d:=1) u.free (put_lt i (put_lt j (by decide:0<3^0))) nr
  rw [projection H u flat,put_zero,pow_zero,pow_one,Nat.zero_add] at v
  rw [load_step u.lip,H.cross u.lip flat]
  omega

#print axioms Label.result
#print axioms direct

end Torus.Pencil.Trio
