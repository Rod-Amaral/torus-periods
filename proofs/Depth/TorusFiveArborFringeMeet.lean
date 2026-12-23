import TorusFiveArborFringeExposed
import TorusFiveArborConcordSparse
import TorusFiveArborBarrierPair
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {D K c : ℕ}
open Torus.Pencil.Arbor.Depth.Density

theorem budget (E:Barren p D b (a+b) n z) (J:d<D)
  (U₀:OpenLevels p (a+b) d D z f A) (P:PartialPrefix p (a+1+b) d z f A)
  (T:Settled p (a+1+b) (b+1) f A) (R:ρ≠0)
  (Y:0<groupSize p (a+1+b) f A)
  (U:∀x<p^(a+1+b),f x=A → w+p*load (a+1+b) d ρ z x≤p^(a+1+b)):
  p*groupSize p (a+1+b) f A+w≤p*p^(a+1+b) ∨
  p*groupSize p (a+1+b) f A+4*w≤(p+2)*p^(a+1+b):=by
  obtain ⟨x,X⟩:=card_pos.mp Y
  obtain ⟨V,C⟩:=mem_filter.mp X
  have B:w≤p^(a+1+b):=le_trans (Nat.le_add_right _ _) (U x (mem_range.mp V) C)
  let W:=(p^(a+1+b)-w)/p
  have M:=exposed E J U₀ P T R (w:=W) (by
    intro y Z D
    apply (Nat.le_div_iff_mul_le (prime p).pos).mpr
    rw [mul_comm]
    have := U y Z D
    omega)
  have S:p*W+w≤p^(a+1+b):=by have := Nat.mul_div_le (p^(a+1+b)-w) p;unfold W;omega
  have I:p^(a+1+b)=p*p^(a+b):=by rw [←pow_succ'];congr 1;omega
  rcases le_max_iff.mp M with Q|Q
  · left
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p Q) w)
    rw [mul_add,mul_left_comm p (p-1),←I,add_assoc]
    exact le_trans (Nat.add_le_add_left S _) (by
      rw [←Nat.succ_mul,show (p-1).succ=p by have:=(prime p).pos;omega])
  right
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p Q) (4*w))
  rw [mul_add,mul_left_comm p (p-2),mul_left_comm p 4,←I,add_assoc,←mul_add]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 S) _)
  rw [←add_mul,show p-2+4=p+2 by have:=(prime p).two_le;omega]

theorem meet (E:Barren p D (b+1) (a+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (d+1) z f)
    (J:d+1<D) (U₀:OpenLevels p (a+b+1) (d+1) D z f A)
    (Q:Settled p (a+1+b) (b+1) (f ∘ put i) A) (R:ρ≠0)
    (Y:0<groupSize p (a+1+b) (f ∘ put i) A):
    p*groupSize p (a+1+b) (f ∘ put i) A + outside (a+1+b) f i A ρ ≤ p*p^(a+1+b) ∨
    p*groupSize p (a+1+b) (f ∘ put i) A + 4*outside (a+1+b) f i A ρ ≤ (p+2)*p^(a+1+b):=by
  have H:=E.good
  rw [show a+b+1+1=a+1+b+1 by omega] at H
  have P:PartialPrefix p (a+1+b) (d+1) (child z i) (f ∘ put i) A:=by
    intro x X C y V E
    exact ((T.down H.lip i).diff X V).mp (C.trans E.symm)
  apply budget (E.down i) J (fun j L K=>(U₀ j L K).down H.lip i) P Q R Y
  intro x X C
  have L:=load_any (d:=d+1) H.free (put_lt i X) R
  rw [load_step H.lip] at L
  exact le_trans (Nat.add_le_add_right (Density.below T X (i:=i) C ρ) _) L

end Torus.Pencil.Arbor.Depth.Fringe
