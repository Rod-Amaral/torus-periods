import TorusFiveArborDensityDown
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

def Settled (p a b:ℕ) (f:ℕ→ZMod p) (A:ZMod p):Prop :=
  ∀x<p^a,∀y<p^a,(p:ℤ)^b ∣ (y:ℤ)-x → f x=A → f y=A

theorem Settled.down (T:Settled p (a+1) (b+1) f A) (i:F):
    Settled p a b (f ∘ put i) A:=by
  intro x X y Y V C
  apply T _ (put_lt i X) _ (put_lt i Y) _ C
  rw [dx,pow_succ']
  exact mul_dvd_mul_left _ V

theorem peak (f:ℕ→F) (A:F) (a:ℕ):
    ∃i:F,groupSize p (a+1) f A≤p*groupSize p a (f ∘ put i) A:=by
  let g (i:F):=groupSize p a (f ∘ put i) A
  obtain ⟨i,_,K⟩:=exists_max_image univ g univ_nonempty
  refine ⟨i,?_⟩
  rw [count]
  have H:=sum_le_sum (s:=univ) (f:=g) (g:=fun _=>g i) K
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul] using H

omit [Fact p.Prime] in
theorem scale {g:ℕ} (H:g≤p*k) (L:u*p^(a+1)+v*w<g) : u*p^a+v*(w/p)<k:=by
  suffices p*(u*p^a+v*(w/p))<p*k from Nat.lt_of_mul_lt_mul_left this
  apply lt_of_le_of_lt _ (L.trans_le H)
  rw [pow_succ',mul_add,mul_left_comm p u,mul_left_comm p v]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _

end Torus.Pencil.Arbor.Depth.Density
