import TorusFiveCrossEdge
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

def roster (p:ℕ) [Fact p.Prime] (f:I→Point) (x:ZMod 3):Finset (ZMod p) :=
  univ.filter (fun m=>∃i:I,col 3 (f i)=x ∧ low p (f i)=m)

def uniqueTo (p:ℕ) [Fact p.Prime] (f:I→Point) (x:ZMod 3):Finset (ZMod p) :=
  (roster p f x).filter (fun m=>∀i:I,low p (f i)=m→col 3 (f i)=x)

def sharedByAll (p:ℕ) [Fact p.Prime] (f:I→Point):Finset (ZMod p) :=
  roster p f 0 ∩ (roster p f 1 ∩ roster p f 2)

theorem roster_iff {m:P} {x:T} :
    m ∈ roster p f x ↔ ∃i:I,col 3 (f i)=x ∧ low p (f i)=m := by
  simp [roster]

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.roster_size (x:T):2*q≤(roster p f x).card := by
  obtain ⟨S,sz,l⟩:=h.labels x
  rw [←sz]
  exact card_le_card (fun m hm=>roster_iff.mpr (l m hm))

theorem Stage.small_sum {x y z:T} (xy:x≠y) (xz:x≠z) (yz:y≠z) :
    (uniqueTo p f x).card+(uniqueTo p f y).card≤p-2*q := by
  have one {s t:T} (d:s≠t) : Disjoint (uniqueTo p f s) (roster p f t):=by
    apply disjoint_left.mpr
    intro m a b
    obtain ⟨i,u,v⟩:=roster_iff.mp b
    exact d (((mem_filter.mp a).2 i v).symm.trans u)
  have D:Disjoint (uniqueTo p f x) (uniqueTo p f y):=
    (one xy).mono_right (filter_subset _ _)
  have E:Disjoint (uniqueTo p f x ∪ uniqueTo p f y) (roster p f z):=
    disjoint_union_left.mpr ⟨one xz,one yz⟩
  have v:=card_le_univ ((uniqueTo p f x ∪ uniqueTo p f y) ∪ roster p f z)
  rw [card_union_of_disjoint E,card_union_of_disjoint D,ZMod.card] at v
  have:=h.roster_size z
  omega

theorem Stage.many_shared : 6*q≤(sharedByAll p f).card+2*p := by
  have A:=h.roster_size 0
  have B:=h.roster_size 1
  have D:=h.roster_size 2
  have v:=card_union_add_card_inter (roster p f 1) (roster p f 2)
  have w:=card_union_add_card_inter (roster p f 0) (roster p f 1 ∩ roster p f 2)
  have L:=card_le_univ (roster p f 1 ∪ roster p f 2)
  have R:=card_le_univ (roster p f 0 ∪ (roster p f 1 ∩ roster p f 2))
  rw [ZMod.card] at L R
  unfold sharedByAll
  omega

#print axioms Stage.many_shared

end
end Torus.Transversal
