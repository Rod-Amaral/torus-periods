import TorusFiveMeldPair
namespace Torus.Mirror.Spin.Meld
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

variable {A B:ZMod p→Fin 2} {i j:Fin 2}

open Parabola

def Split (f g:F→F) (A B:F→Fin 2) :=
  ¬∃i:Fin 2,∀x∈regular f g,A x=i ∧ B x=i

theorem Split.rev (h:Split f g A B) : Split g f B A:=by
  unfold Split
  rw [symm_regular]
  exact fun ⟨i,u⟩=>h ⟨i,fun x hx=>(u x hx).symm⟩

theorem proper (a:Chart D f g) (hp:8<p) (ne:f≠g) (l:ClosedColors f g A B)
    (miss:Split f g A B) (i:Fin 2) :
    (classOf f g A i).card < (regular f g).card:=by
  by_contra! h
  have t:regular f g⊆classOf f g A i :=
    (eq_of_subset_of_card_le (filter_subset _ _) h).symm.subset
  have sz:=a.size ne
  have u:=a.cover (by omega) (l.link i) (by omega)
  exact miss ⟨i,fun x hx=>⟨(mem_filter.mp (t hx)).2,(mem_filter.mp (u hx)).2⟩⟩

theorem left_out (a:Chart D f g) (hp:8<p) (ne:f≠g) (l:ClosedColors f g A B)
    (miss:Split f g A B) (i j:Fin 2) :
    ¬graph f⊆patch f g A i ∪ patch g f B j:=by
  intro sub
  have u:graph f⊆patch f g A i:=by
    intro x hx
    exact (mem_union.mp (sub hx)).resolve_right fun e=>away e hx
  have c:=card_le_card u
  rw [Parabola.card,patch_card] at c
  have w:=card_le_univ (regular f g)
  rw [ZMod.card] at w
  exact (proper a hp ne l miss i).not_ge (w.trans c)

theorem right_out (a:Chart D g f) (hp:8<p) (ne:g≠f) (r:ClosedColors g f B A)
    (miss:Split g f B A) (n:i≠j) :
    ¬patch f g A i ∪ patch g f B j⊆graph f:=by
  have s:=proper a hp ne r miss i
  have u:=Duo.split_count g f B n
  have v:0<(patch g f B j).card:=by rw [patch_card];omega
  obtain ⟨x,hx⟩:=card_pos.mp v
  exact fun sub=>away hx (sub (mem_union_right _ hx))

end
end Torus.Mirror.Spin.Meld
