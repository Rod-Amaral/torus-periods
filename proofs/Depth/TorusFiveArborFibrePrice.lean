import TorusFiveArborFibreZoom
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {g:ℕ→ℤ}

theorem room_at (H:Free p (m+(a+1)) n z)
    (E:∀u v:ℕ,z (x+p^m*v)-z (x+p^m*u)=(p:ℤ)^m*(g v-g u))
    (X:x<p^m) (U:u<p^(a+1)) (Y:y<p^(m+(a+1)))
    (N:¬(p:ℤ)^m∣(y:ℤ)-x) (R:ρ≠0)
    (K:0<wt (m+(a+1)) d ρ ((y:ℤ)-(x+p^m*u:ℕ)) (z y-z (x+p^m*u))):
    load (a+1) d ρ g u<p^a:=by
  let f:ℕ→ℕ:=fun v=>x+p^m*v
  let cost:ℕ→ℕ:=fun v=>wt (m+(a+1)) d ρ ((v:ℤ)-f u) (z v-z (f u))
  have J:Function.Injective f:=fun r s D=>Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (prime p).pos) (Nat.add_left_cancel D)
  have L:y∉(range (p^(a+1))).image f:=by
    intro I
    obtain ⟨v,_,rfl⟩:=mem_image.mp I
    apply N
    exact ⟨v,by simp [f]⟩
  have P:insert y ((range (p^(a+1))).image f)⊆range (p^(m+(a+1))):=by
    apply insert_subset (mem_range.mpr Y)
    intro w W
    obtain ⟨v,V,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (in_range X (mem_range.mp V))
  have B:∑w∈insert y ((range (p^(a+1))).image f),cost w≤p^(m+a):=by
    apply (sum_le_sum_of_subset P).trans
    have V:=load_any (a:=m+a) (d:=d) H (in_range (a:=a+1) X U) R
    exact V
  rw [sum_insert L,sum_image J.injOn] at B
  have C:∑v∈range (p^(a+1)),cost (f v)=p^m*load (a+1) d ρ g u:=by
    rw [load,mul_sum]
    apply sum_congr rfl
    intro v _
    unfold cost f
    rw [E,offset,scale]
  rw [C,pow_add] at B
  change 0<cost y at K
  exact Nat.lt_of_mul_lt_mul_left (show p^m*load (a+1) d ρ g u<p^m*p^a by omega)

end Torus.Pencil.Arbor.Depth.Fibre
