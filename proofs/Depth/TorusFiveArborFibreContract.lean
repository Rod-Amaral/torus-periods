import TorusFiveArborFibreTwo
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Flat (p m k d:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∀v<p^k,(p:ℤ)^(m+d) ∣ z (x+p^m*v)-z x

theorem contract (H:Free p (m+k) n z) (R:(q:F)≠0) (S:U⊆range (p^m))
    (L:∀y∈U,fits p m d q ((y:ℤ)-x) (z y-z x))
    (T:∀y∈U,Flat p m k d z y):U.card≤2:=by
  let g:ℕ×ℕ→ℕ:=fun w=>w.1+p^m*w.2
  let B:=U ×ˢ range (p^k)
  have P:0<p^m:=Nat.pow_pos (prime p).pos
  have I:Set.InjOn g ↑B:=by
    rintro ⟨y,a⟩ Y ⟨u,b⟩ V E
    have X:=mem_range.mp (S (mem_product.mp Y).1)
    have W:=mem_range.mp (S (mem_product.mp V).1)
    change y+p^m*a=u+p^m*b at E
    have D:=congrArg (fun w:ℕ=>w%p^m) E
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt W] at D
    subst u
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left P (Nat.add_left_cancel E))
  have V:B.image g⊆range (p^(m+k)):=by
    intro w W
    obtain ⟨⟨y,a⟩,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y,A⟩:=mem_product.mp Y
    have E:=Nat.mul_le_mul_left (p^m) (show a+1≤p^k from mem_range.mp A)
    rw [Nat.mul_add,Nat.mul_one] at E
    refine mem_range.mpr ?_
    change y+p^m*a<p^(m+k)
    rw [pow_add]
    have :=mem_range.mp (S Y)
    omega
  have Q (w:ℕ) (W:w∈B.image g):(p:ℤ)^(m+d) ∣ residual p d q z w-residual p d q z x:=by
    obtain ⟨⟨y,a⟩,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y,A⟩:=mem_product.mp Y
    have D:=(T y Y) a (mem_range.mp A)
    have K:=align.mp (L y Y)
    rw [←sub_add_sub_cancel _ (residual p d q z y)]
    refine dvd_add ?_ K
    rw [residual,residual,sub_sub_sub_comm]
    refine dvd_sub D ?_
    change (p:ℤ)^(m+d) ∣ (p:ℤ)^d*q*↑(y+p^m*a)-(p:ℤ)^d*q*y
    rw [←mul_sub,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul,Nat.cast_pow,pow_add]
    exact ⟨(q:ℤ)*a,by ring⟩
  have Z:=capacity H R V Q
  rw [card_image_of_injOn I,card_product,card_range] at Z
  exact Nat.le_of_mul_le_mul_right Z (Nat.pow_pos (prime p).pos)

end Torus.Pencil.Arbor.Depth.Fibre
