import TorusFiveDuoClash
namespace Torus.Mirror.Spin.Duo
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

theorem apart (f g:F→F) (A:F→Fin 2) (n:i≠j) :
    Disjoint (classOf f g A i) (classOf f g A j):=by
  apply disjoint_left.mpr
  intro x a b
  exact n ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem split_count (f g:F→F) (A:F→Fin 2) (n:i≠j) :
    (regular f g).card=(classOf f g A i).card+(classOf f g A j).card:=by
  rw [←card_union_of_disjoint (apart _ _ _ n)]
  congr 1
  ext x
  simp only [mem_union,classOf,mem_filter]
  constructor
  · intro hx
    by_cases w:A x=i
    · exact Or.inl ⟨hx,w⟩
    exact Or.inr ⟨hx,by omega⟩
  rintro (⟨a,_⟩|⟨a,_⟩) <;> exact a

theorem balanced {E:Curve p} (a:Chart D f g) (b:Chart E g f) (ne:f≠g) (hp:89≤p)
    (l:ClosedColors f g A B) (r:ClosedColors g f B A)
    (miss:¬∃i:Fin 2,∀x∈regular f g,A x=i ∧ B x=i) (i:Fin 2) :
    2*(classOf f g A i).card≤p+3:=by
  by_contra! h
  have t:regular g f⊆classOf g f B i:=by
    intro x hx
    by_contra out
    rw [symm_regular] at hx
    exact h.not_ge (small (a.close (l.link i)) ((a.regular x).mpr (mem_regular.mp hx)) out)
  have size:=b.size (Ne.symm ne)
  have c:=card_le_card t
  have u:=b.cover (by omega) (r.link i) (by omega)
  rw [symm_regular g f] at u t
  exact miss ⟨i,fun x hx=>⟨(mem_filter.mp (u hx)).2,(mem_filter.mp (t hx)).2⟩⟩

theorem two_colors (hp:89≤p) (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (ne:f≠g) (l:ClosedColors f g A B) (r:ClosedColors g f B A) :
    ∃i:Fin 2,∀x∈regular f g,A x=i ∧ B x=i:=by
  obtain ⟨D,a⟩:=chart (by omega) hf hg
  obtain ⟨E,b⟩:=chart (by omega) hg hf
  by_contra h
  have z:¬∃i:Fin 2,∀x∈regular g f,B x=i ∧ A x=i:=by
    rw [symm_regular]
    exact fun ⟨i,u⟩=>h ⟨i,fun x hx=>(u x hx).symm⟩
  obtain ⟨i,j,n,u⟩:∃i j:Fin 2,i≠j ∧ (classOf f g A i).card≤(classOf f g A j).card:=by
    rcases le_total (classOf f g A 0).card (classOf f g A 1).card with v|v
    · exact ⟨0,1,by decide,v⟩
    exact ⟨1,0,by decide,v⟩
  have sz:=a.size ne
  have c:=split_count f g A n
  have w:=card_le_univ (regular f g)
  rw [ZMod.card] at w
  have :Odd p:=(Tree.prime p).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩:=this
  exact clash hp (a.close (l.link i)) (a.close (l.link j)) (apart f g A n)
    (apart g f B n) (by omega) u (balanced a b ne hp l r h j)
    (balanced b a (Ne.symm ne) hp r l z i) (by omega) (by omega)

#print axioms two_colors

end
end Torus.Mirror.Spin.Duo
