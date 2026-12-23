import TorusFiveArborOrbitRayEmberRare
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

variable {α:Type} [Fintype α] {Γ:Net α} {U:Finset α}

def Clique (Γ:Net α) (U:Finset α):Prop:=
  ∀v∈U,∀w∈U,v≠w → Γ.edge v w

theorem lacking (L:Sparse Γ univ) (Z:5≤U.card):∃a∈U,∃b∈U,a≠b ∧ ¬Γ.edge a b:=by
  by_contra! H
  obtain ⟨v,V⟩:=card_pos.mp (show 0<U.card by omega)
  have J:U.erase v⊆near Γ univ v:=by
    intro w W
    obtain ⟨D,I⟩:=mem_erase.mp W
    exact neighbors.mpr ⟨mem_univ _,H _ V _ I D.symm⟩
  obtain ⟨a,A,b,B,D,N⟩:=L v (mem_univ v) (U.erase v) J (by rw [card_erase_of_mem V];omega)
  exact N (H _ (mem_erase.mp A).2 _ (mem_erase.mp B).2 D)

theorem sparse_of (R:∀U:Finset α,5≤U.card  →  ¬Clique Γ U):Sparse Γ univ:=by
  intro v _ W V L
  by_contra! H
  have K (a) (A:a∈W):Γ.edge v a:=(neighbors.mp (V A)).2
  have N:v∉W:=fun I=>Γ.no v (K _ I)
  apply R (insert v W) (by rw [card_insert_of_notMem N];omega)
  intro x X y Y D
  rcases mem_insert.mp X with rfl|X' <;> rcases mem_insert.mp Y with rfl|Y'
  · exact (D rfl).elim
  · exact K _ Y'
  · exact Γ.sym (K _ X')
  exact H _ X' _ Y' D

omit [Fintype α] in
theorem others [DecidableEq α] {v w:α} (V:v∈U) (W:w∈U) (E:v≠w) (L:5≤U.card):
    ∃A:Finset α,3≤A.card ∧ ∀x∈A,x∈U ∧ v≠x ∧ w≠x:=by
  refine ⟨(U.erase v).erase w,?_,?_⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨E.symm,W⟩),card_erase_of_mem V];omega
  intro x X
  obtain ⟨D,I⟩:=mem_erase.mp X
  obtain ⟨B,J⟩:=mem_erase.mp I
  exact ⟨J,B.symm,D.symm⟩

theorem old_pair {U:Finset F} (O:outside p) (L:3≤U.card)
    (K:Clique (graph (insert p S)) U):∃x∈U,∃y∈U,(graph S).edge x y:=by
  obtain ⟨x,X⟩:=card_pos.mp (show 0<U.card by omega)
  obtain ⟨y,Y,z,Z,N⟩:=one_lt_card.mp (show 1<(U.erase x).card by rw [card_erase_of_mem X];omega)
  obtain ⟨D,I⟩:=mem_erase.mp Y
  obtain ⟨E,J⟩:=mem_erase.mp Z
  rcases insert_edge.mp (K x X y I D.symm) with A|A
  · rcases insert_edge.mp (K x X z J E.symm) with B|B
    · exact (N (A.uniq B O)).elim
    exact ⟨x,X,z,J,B⟩
  exact ⟨x,X,y,I,A⟩

end
end Torus.Duplex.Dusk
