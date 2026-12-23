import TorusFiveArborPanelCount
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}
variable {M:ZMod p→Finset (ZMod p)}

variable (G:Window p n t z) (P:Bundle t z a g M)
include G P

theorem priceAt (X:x∈M i) (J:i∈T) (U:∀j∈T,(M j).Nonempty)
    (Q:∀j∈T, j≠i → ∀k∈T,k≠i → j≠k →
      p < (M i).card + (M j).card ∨ p < (M i).card + (M k).card ∨ p < (M j).card + (M k).card) :
    (M i).card + T.card ≤ p+1 := by
  apply price G P X J U
  intro j Y k Z E
  obtain ⟨ji,jT⟩:=mem_erase.mp Y
  obtain ⟨ki,kT⟩:=mem_erase.mp Z
  obtain ⟨y,Y⟩:=U j jT
  obtain ⟨w,W⟩:=U k kT
  by_contra jk
  change j ≠ k at jk
  have B: shear g (slope g i k) j = shear g (slope g i k) i := (shear_slope ji).mpr E
  have C: shear g (slope g i k) k = shear g (slope g i k) i := (shear_slope ki).mpr rfl
  rcases Q j jT ji k kT ki jk with L|L|L
  · have F:slope g k i=slope g k j:=((shear_slope ki.symm).mp C.symm).trans
      ((shear_slope jk).mp (B.trans C.symm)).symm
    exact L.not_ge (clash G P ki.symm jk ji.symm W X F)
  · have F:slope g j i=slope g j k:=((shear_slope ji.symm).mp B.symm).trans
      ((shear_slope jk.symm).mp (C.trans B.symm)).symm
    exact L.not_ge (clash G P ji.symm jk.symm ki.symm Y X F)
  exact L.not_ge (clash G P ji ki jk X Y E)

theorem heavy_bound (U:∀j,(M j).Nonempty) (Y:∀j∈T,p<2*(M j).card) : 2*T.card < p := by
  by_contra! L
  have O:=G.odd
  obtain ⟨m,E⟩:= (prime p).odd_of_ne_two (by omega)
  obtain ⟨v,V⟩:=card_pos.mp (show T.card>0 by omega)
  obtain ⟨u,F⟩:=U v
  have R:=Y v V
  have D (k:ZMod p):(M v).card+(insert k T).card≤p+1:=by
    apply priceAt G P F (mem_insert_of_mem V) (fun j _=>U j)
    intro l LL _ w WW _ N
    rcases mem_insert.mp LL with rfl|Q
    · have C:=Y w ((mem_insert.mp WW).resolve_left N.symm)
      omega
    have C:=Y l Q
    omega
  by_cases C:T=univ
  · have K:=D 0
    rw [C,insert_eq_of_mem (mem_univ _),card_univ,ZMod.card] at K
    omega
  obtain ⟨k,_,Z⟩:=exists_of_ssubset (ssubset_univ_iff.mpr C)
  have K:=D k
  rw [card_insert_of_notMem Z] at K
  omega

end Torus.Chain.Panel
