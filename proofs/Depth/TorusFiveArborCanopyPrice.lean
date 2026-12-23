import TorusFiveArborCanopyTree
namespace Torus.Pencil.Arbor.Depth.Canopy
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.PrimeBudget

theorem fullest (m:ℕ) (f:ℕ→F) (A:F) :
    ∃i:F,groupSize 3 (m+1) f A≤3*groupSize 3 m (f ∘ put i) A ∧
      groupSize 3 m (f ∘ put i) A≤groupSize 3 (m+1) f A:=by
  obtain ⟨i,I,M⟩:=exists_max_image (univ:Finset (ZMod 3))
    (fun l=>groupSize 3 m (f ∘ put l) A) univ_nonempty
  have E:=sum_le_sum M
  rw [←sizes,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  refine ⟨i,E,?_⟩
  rw [sizes]
  exact single_le_sum (f:=fun l=>groupSize 3 m (f ∘ put l) A) (fun _ _=>Nat.zero_le _) I

theorem pressure (L:Lip 3 z) (G:Gain m D z f A) (K:0<groupSize 3 m f A) (b:ℕ):
    ∃x<3^m, f x=A ∧ Torus.PrimeBudget.cost 3 m (groupSize 3 m f A-1)≤Duet.late m b D z x:=by
  induction m generalizing z f with
  | zero=>
    obtain ⟨x,X⟩:=card_pos.mp K
    obtain ⟨X,V⟩:=mem_filter.mp X
    refine ⟨x,mem_range.mp X,V,?_⟩
    have H:groupSize 3 0 f A≤3^0:=group_le
    rw [pow_zero] at H
    rw [Torus.PrimeBudget.cost,Nat.sub_eq_zero_of_le H]
    exact Nat.zero_le _
  | succ m ih=>
    obtain ⟨i,I,P⟩:=fullest m f A
    obtain ⟨x,X,C,V⟩:=ih (L.sub i) (G.down i) (by omega)
    refine ⟨put i x,put_lt i X,C,?_⟩
    have E:=late_charge L G.share (i:=i) X C b
    have :=Torus.PrimeBudget.step (by decide:0<3) m K I P
    omega
end Torus.Pencil.Arbor.Depth.Canopy
