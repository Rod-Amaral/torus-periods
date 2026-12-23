import TorusFiveBoxPaint
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


theorem Near.raise (h:Near m b d x y) (e:x/d≡y/d [MOD q]) : Near m b (d*q) x y := by
  refine ⟨h.room,?_⟩
  have E:x%d=y%d:=h.same
  have F:x/d%q=y/d%q:=e
  have A:=Nat.mod_add_div (x%(d*q)) d
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,E,F] at A
  have B:=Nat.mod_add_div (y%(d*q)) d
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at B
  exact A.symm.trans B

theorem Near.quot (h:Near m b d x y) : (y:ℤ)-x=d*((↑(y/d):ℤ)-↑(x/d)):=by
  have E:x%d=y%d:=h.same
  have A:=Nat.mod_add_div x d
  rw [E] at A
  have F:y+d*(x/d)=x+d*(y/d):=by
    have :=Nat.mod_add_div y d
    omega
  have v: (y:ℤ)+d*↑(x/d)=x+d*↑(y/d):=by exact_mod_cast F
  linear_combination v

theorem Near.divide (h:Near m b d x y) (g:Near m b d x z) (hd:0<d)
    (e:area x y z u v w=0) : area (x/d) (y/d) (z/d) u v w=0 := by
  rw [area,h.quot,g.quot] at e
  apply (mul_eq_zero.mp (show (d:ℤ)*area (x/d) (y/d) (z/d) u v w=0 from ?_)).resolve_left
    (by positivity)
  unfold area
  linear_combination e

theorem progress (hm:0<m) (hb:0<b) (hd:0<d) (co:Nat.Coprime d m)
    (hp:q.Prime) (cost:2*q≤b*d) (later:Clear m b (d*q) n) : Clear m b d (n+1) := by
  apply grow hm hb hd co (fun i=>paintQ q (i/d)) (fun _ => (paint_lt hp.pos).le.trans cost) _ later
  intro x y z xy xz yz v w A
  have e:=parabola hp (v.divide w hd A)
  have pair:paintQ q (x/d)=paintQ q (y/d) ∨ paintQ q (x/d)=paintQ q (z/d) ∨
      paintQ q (y/d)=paintQ q (z/d):=e.imp paint_mate (Or.imp paint_mate paint_mate)
  obtain ⟨i,j⟩ := zero_pair xy xz yz A (by exact_mod_cast pair)
  have f:paintQ q (x/d)=paintQ q (y/d):=by exact_mod_cast i
  have g:paintQ q (x/d)=paintQ q (z/d):=by exact_mod_cast j
  exact ⟨f,g,v.raise (paint_lock hp f),w.raise (paint_lock hp g)⟩

#print axioms progress
end Torus.Refine
