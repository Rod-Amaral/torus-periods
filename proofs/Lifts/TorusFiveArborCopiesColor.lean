import TorusFiveArborCopiesShort
namespace Torus.Mirror.Spin.Exchange
open Finset Parabola
open scoped Classical
variable {p d:ℕ} [Fact p.Prime] {S T:Finset (ZMod p)} {x y z:ZMod p} {f g:ZMod p→ZMod p}
variable {A B:ZMod p→Fin d} {i j:Fin d}

theorem pure (P:23≤p) (H:Arc (graph f)) (K:Arc (graph g))
    (N:f≠g) {A B:ZMod p→Fin 2} (L:ClosedColors f g A B) (R:ClosedColors g f B A)
    {i j:Fin 2} (D:i≠j)
    (M:(regular f g).card≤(classOf f g A i).card+(classOf g f B j).card):
    ∃k:Fin 2,∀x∈regular f g,A x=k ∧ B x=k:=by
  obtain ⟨_,C⟩:=chart (by omega) H K
  have E:=C.size N
  have U:=Duo.split_count f g A D
  have V:=Duo.split_count g f B D
  rw [symm_regular g f] at V
  have c {h k:ZMod p→ZMod p} {F:ZMod p→Fin 2} {t:Fin 2}
      (Y:(classOf h k F t).card=0) {x:ZMod p} (X:x∈regular h k):F x≠t:=by
    intro I
    have B:x∈classOf h k F t:=mem_filter.mpr ⟨X,I⟩
    rw [card_eq_zero.mp Y] at B
    exact notMem_empty _ B
  by_cases Z:(classOf f g A i).card=0
  · have Z₁:(classOf g f B i).card=0:=by omega
    refine ⟨j,fun x X=>?_⟩
    have:=c Z X
    have:=c Z₁ ((symm_regular f g) ▸ X)
    omega
  by_cases Y:(classOf g f B j).card=0
  · have Y₁:(classOf f g A j).card=0:=by omega
    refine ⟨i,fun x X=>?_⟩
    have:=c Y₁ X
    have:=c Y ((symm_regular f g) ▸ X)
    omega
  have:=short P H K (joined D L R H K) (card_pos.mp (Nat.pos_of_ne_zero Z))
    (card_pos.mp (Nat.pos_of_ne_zero Y))
  omega

theorem sufficient (P:23≤p):Duo.Sufficient 2 p:=by
  refine ⟨by omega,?_⟩
  intro f g A B H K N L R
  have U:=Duo.split_count f g A (by decide:(0:Fin 2)≠1)
  have V:=Duo.split_count g f B (by decide:(0:Fin 2)≠1)
  rw [symm_regular g f] at V
  by_cases M:(regular f g).card≤(classOf f g A 0).card+(classOf g f B 1).card
  · exact pure P H K N L R (by decide:(0:Fin 2)≠1) M
  exact pure P H K N L R (by decide:(1:Fin 2)≠0) (by omega)

#print axioms sufficient

end Torus.Mirror.Spin.Exchange
