import TorusFiveArborDensityPair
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

theorem envelope (O:2<p) (g:F→ℕ) (U:∀i,g i≤u)
    (K:∀i:F,0<g i → (∑j:F,g j)≤g i+u)
    (L:∀i:F,0<g i → p*g i+(∑j∈univ.erase i,g j)≤p*u ∨
      p*g i+4*(∑j∈univ.erase i,g j)≤(p+2)*u):
    (p+1)*(∑i:F,g i)≤2*p*u:=by
  let s:=∑i:F,g i
  by_contra! R
  change 2*p*u<(p+1)*s at R
  have B:3*u<2*s:=by
    by_contra! E
    have H:=Nat.mul_le_mul_left (p+1) E
    have D:=Nat.mul_le_mul_right u (show 3≤p by omega)
    nlinarith only [H,D,R]
  let S:=univ.filter fun i:F=>0<g i
  have E:∑i∈S,g i=s:=by
    unfold S s
    apply sum_subset (filter_subset _ _)
    intro i I M
    by_contra! N
    exact M (mem_filter.mpr ⟨I,Nat.pos_of_ne_zero N⟩)
  have D:#S≤2:=by
    by_contra! W
    have V:=(sum_le_sum (s:=S) (f:=fun _=>s-u) (g:=g) (by
      intro i I
      exact Nat.sub_le_iff_le_add.mpr (K i (mem_filter.mp I).2)))
    rw [E,sum_const,smul_eq_mul] at V
    have :=(Nat.mul_le_mul_right (s-u) (show 3≤#S by omega)).trans V
    omega
  obtain ⟨i,_,M⟩:=exists_max_image univ g univ_nonempty
  have G:s≤2*g i:=by
    rw [←E]
    have H:=sum_le_sum (s:=S) (f:=g) (g:=fun _=>g i) (fun j _=>M j (mem_univ j))
    rw [sum_const,smul_eq_mul] at H
    exact H.trans (Nat.mul_le_mul_right _ D)
  have W:0<g i:=by omega
  have T:s=g i+∑j∈univ.erase i,g j:=(add_sum_erase _ _ (mem_univ i)).symm
  rw [T] at G R
  exact R.not_ge (combined O (U i) (by omega) (L i W))

end Torus.Pencil.Arbor.Depth.Density
