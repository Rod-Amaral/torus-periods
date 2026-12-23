import TorusFiveCodeScale
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem match_three (hz:Lip 3 z) (flat:¬Active (root 3 z)) (B:Prefix 3 3 2 z) (i j k l t u r:T) :
    matchAt 3 2 0 r ((put l (put t u.val):ℤ)-put i (put j k.val))
      (z (put l (put t u.val))-z (put i (put j k.val))) ↔
      color (child z l) t u=color (child z i) j k + r*(l-i) := by
  have E:root 3 z l=root 3 z i:=Classical.byContradiction fun v=>flat ⟨l,i,v⟩
  have F:root 3 (child z l) t=root 3 (child z i) j:=
    (low_two hz flat i j l t).mp (B _ (put_lt i (by have:=val_lt j;omega)) _
      (put_lt l (by have:=val_lt t;omega)))
  have g:z (put l (put t u.val))-z (put i (put j k.val))=(3:ℤ)^2*
      (child (child z l) t u.val-child (child z i) j k.val):=by
    rw [digit_div hz l,digit_div hz i,E,digit_div (Lip.sub hz l),digit_div (Lip.sub hz i),F]
    push_cast
    ring
  rw [matchAt,Nat.cast_ofNat,g,mul_assoc,show 0+1+2=2+1 by decide,pow_succ (3:ℤ) 2]
  have m {A B:ℤ}:(3:ℤ)^2*A≡(3:ℤ)^2*B [ZMOD (3:ℤ)^2*3] ↔ A≡B [ZMOD 3] :=
    ⟨fun h=>Int.ModEq.mul_left_cancel' (by decide:(3:ℤ)^2≠0) h,fun h=>h.mul_left'⟩
  rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val]
  have D (l t u:T):((child (child z l) t u.val):T)=color (child z l) t u:=by
    simpa [put_zero,color] using residue (Lip.sub (Lip.sub hz l) t) u 0
  rw [D,D]
  constructor <;> intro k <;> linear_combination k

theorem Label.size_color (H:Label z) (v:T) :
    (∑t:T,∑u:T,if color z t u=v then (1:ℕ) else 0)=quantity (frequent H) (single H) v := by
  have G (t:T):(∑u:T,if color z t u=v then (1:ℕ) else 0)=weight (frequent H t) (single H t) v:=by
    rw [H.sum t]
    simp only [H.same,weight,frequent,single]
    have :=H.rare t
    split_ifs with a b <;> simp_all
  simp_rw [G]
  rw [three 0 1 2 (by decide) (by decide) (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton,quantity,add_assoc]

#print axioms match_three

end Torus.Pencil.Trio
