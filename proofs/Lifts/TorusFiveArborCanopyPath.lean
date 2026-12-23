import TorusFiveArborPanelThree
import TorusFiveArborOrderClasses
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

def Together (p d:ℕ) (z:ℕ→ℤ) (S:Finset ℕ):Prop :=
  ∀x∈S,∀y∈S,(p:ℤ)^d ∣ z y-z x

def level (p d:ℕ) (z:ℕ→ℤ) (S:Finset ℕ) (x:ℕ) :=
  S.filter fun y=>(p:ℤ)^d ∣ z y-z x

theorem Together.next (K:Together p d z S) (N:S.Nonempty) :
    ∃T⊆S, S.card≤p*T.card ∧ Together p (d+1) z T := by
  let g:=fun x:ℕ=>((z x/(p:ℤ)^d:ℤ):ZMod p)
  obtain ⟨i,I⟩:=N
  obtain ⟨w,_,L⟩:=exists_max_image univ (fun b=>(S.filter (fun x=>g x=b)).card)
    ⟨g i,mem_univ _⟩
  refine ⟨_,filter_subset (fun x=>g x=w) S,?_,?_⟩
  · have R:=sum_le_sum L
    rw [←card_eq_sum_card_fiberwise (fun x (_:x∈S)=>mem_univ (g x)),sum_const,smul_eq_mul,
      card_univ,ZMod.card] at R
    exact R
  intro u U v V
  obtain ⟨h,E⟩:=K u (mem_filter.mp U).1 v (mem_filter.mp V).1
  have P:z v=z u+(p:ℤ)^d*h:=by linear_combination E
  have Q:g v=g u:=(mem_filter.mp V).2.trans (mem_filter.mp U).2.symm
  have Z: (p:ℤ)^d≠0:=pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  unfold g at Q
  rw [P,Int.add_mul_ediv_left _ _ Z,Int.cast_add,add_eq_left,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at Q
  rw [E,pow_succ]
  exact mul_dvd_mul_left _ Q

theorem path (K:Together p d z S) (N:S.Nonempty) (m:ℕ) :
    ∃x∈S, ∀j≤m,S.card≤p^j*(level p (j+d) z S x).card := by
  induction m generalizing S d with
  | zero =>
    obtain ⟨x,X⟩:=N
    refine ⟨x,X,?_⟩
    intro j J
    have B:level p d z S x=S:=filter_eq_self.mpr (K x X)
    rw [Nat.eq_zero_of_le_zero J,zero_add,B,pow_zero,one_mul]
  | succ m ih =>
    obtain ⟨T,U,C,B⟩:=K.next N
    have R:T.Nonempty:=by
      by_contra W
      rw [not_nonempty_iff_eq_empty.mp W,card_empty,mul_zero] at C
      exact (card_pos.mpr N).not_ge C
    obtain ⟨x,X,L⟩:=ih B R
    refine ⟨x,U X,?_⟩
    intro j J
    cases j with
    | zero =>
      have A:level p d z S x=S:=filter_eq_self.mpr (K x (U X))
      rw [zero_add,A,pow_zero,one_mul]
    | succ j =>
      rw [pow_succ',show j+1+d=j+(d+1) by omega,mul_assoc]
      exact C.trans (Nat.mul_le_mul_left _ ((L j (by omega)).trans
        (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ U)))))

end Torus.Chain.Canopy
