import TorusFiveMeldMissing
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

theorem patch_bound (hp:8<p) (hf:Arc (graph f)) (hg:Arc (graph g))
    (ne:f≠g) (l:ClosedColors f g A B) (r:ClosedColors g f B A)
    (miss:Split f g A B) (n:i≠j)
    (enough:3≤(classOf f g A i).card+(classOf g f B j).card) :
    (classOf f g A i).card ≤
    2*(p+2-((classOf f g A i).card+(classOf g f B j).card))+2:=by
  obtain ⟨_,a⟩:=chart (by omega) hf hg
  obtain ⟨_,b⟩:=chart (by omega) hg hf
  have v:=pair_arc hf hg l r n
  have c:=BinaryCases.arc_bound (Tree.prime p) (by omega) v
  have w:=Parabola.overlap (by omega) hf v c (by rwa [pair_card])
    (right_out b hp ne.symm r miss.rev n) (left_out a hp ne l miss _ _)
  have incl:patch f g A i⊆graph f ∩ (patch f g A i ∪ patch g f B j):=by
    intro x hx
    exact mem_inter.mpr ⟨inside hx,mem_union_left _ hx⟩
  have u:=(card_le_card incl).trans w
  rwa [patch_card,pair_card] at u

theorem small (hp:8<p) (hf:Arc (graph f)) (hg:Arc (graph g))
    (ne:f≠g) (l:ClosedColors f g A B) (r:ClosedColors g f B A)
    (miss:Split f g A B) (n:i≠j) :
    5*((classOf f g A i).card+(classOf g f B j).card)≤4*p+12:=by
  by_cases w:3≤(classOf f g A i).card+(classOf g f B j).card
  · have u:=patch_bound hp hf hg ne l r miss n w
    have v:=patch_bound hp hg hf ne.symm r l miss.rev n.symm (by omega)
    have c:=BinaryCases.arc_bound (Tree.prime p) (by omega) (pair_arc hf hg l r n)
    rw [pair_card] at c
    omega
  omega

theorem threshold_rule (hp:8<p) (hf:Arc (graph f)) (hg:Arc (graph g))
    (ne:f≠g) (l:ClosedColors f g A B) (r:ClosedColors g f B A)
    (count:4*p+12<5*(regular f g).card) :
    ∃i:Fin 2,∀x∈regular f g,A x=i ∧ B x=i:=by
  by_contra miss
  have n:(0:Fin 2)≠1:=by decide
  have s:=Duo.split_count f g A n
  have t:=Duo.split_count g f B n
  rw [symm_regular] at t
  have u:=small hp hf hg ne l r miss n
  have v:=small hp hf hg ne l r miss n.symm
  omega

theorem sufficient (hp:23≤p) : Duo.Sufficient 2 p:=by
  refine ⟨by omega,?_⟩
  intro f g A B hf hg ne l r
  obtain ⟨_,a⟩:=chart (by omega) hf hg
  have w:=a.size ne
  exact threshold_rule (by omega) hf hg ne l r (by omega)

#print axioms sufficient

end
end Torus.Mirror.Spin.Meld
