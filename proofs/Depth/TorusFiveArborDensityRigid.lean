import TorusFiveArborDensitySlots
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem unique (S:F→Finset ℕ) (g:F→ℕ→F) (size:∀i,#(S i)≤u)
    (L:(p-1)*u+w<∑i:F,#(S i)) (D:(p-2)*u+4*w<∑i:F,#(S i))
    (low:∀i:F,∀x∈S i,(∑l:F,∑y∈S l,if l≠i ∧ g l y=g i x then 1 else 0:ℕ)≤w)
    (i:F) (x:ℕ) (X:x∈S i) (y:ℕ) (Y:y∈S i):g i y=g i x:=by
  have K (j:F):w<#(S j):=by
    have := single (fun j=>#(S j)) size j
    omega
  have E:2*w≤u:=by
    have Q:∑j:F,#(S j)≤p*u:=by
      have := sum_le_sum (s:=univ) (f:=fun i=>#(S i)) (g:=fun _=>u) (fun j _=>size j)
      simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul] using this
    have W:(p-2)*u+2*u=p*u:=by rw [←add_mul,Nat.sub_add_cancel (prime p).two_le]
    omega
  have R:=slots S g size E K D low
  choose v V using fun j=>card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (K j))
  let t (j:F):=g j (v j)
  have J:Function.Injective t:=by
    intro a b M
    exact R b a _ (V b) _ (V a) M
  have same (w:ℕ) (W:w∈S i):t i=g i w:=by
    obtain ⟨j,M⟩:=Finite.injective_iff_surjective.mp J (g i w)
    have B:=R i j _ W _ (V j) M
    exact B ▸ M
  exact (same y Y).symm.trans (same x X)

end Torus.Pencil.Arbor.Depth.Density
