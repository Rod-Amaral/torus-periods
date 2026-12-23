import TorusFivePairedDense

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {P Q D : Point}

theorem conflict (h : Range a p) {S T : Finset (ZMod p)}
    (hs : 5*S.card≤2*p+6) (ht : 5*T.card≤2*p+6) (big : p≤(S∪T).card+4) : False := by
  have large := h.large
  have := card_union_le S T
  have hp := Tree.prime p
  have no : p≠32 := by intro e;rw [e] at hp;exact (by decide : ¬Nat.Prime 32) hp
  by_cases eq : p=31
  · have x : S.card ≤ 13 := by omega
    have y : T.card ≤ 13 := by omega
    omega
  omega

theorem cover_size (B : Board a p) (h : Range a p) (z : ZMod p) (b c : ℤ)
    {U : Finset (ZMod p)} (on : ∀ i, i∉B.bad z b → i∉B.bad z c → i∈U) :
    p≤U.card+4 := by
  have sub : univ ⊆ U∪(B.bad z b ∪ B.bad z c) := by
    intro i _
    by_cases q : i∈B.bad z b ∪ B.bad z c
    · exact mem_union_right _ q
    exact mem_union_left _ (on i (fun e => q (mem_union_left _ e)) (fun e => q (mem_union_right _ e)))
  have big := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,ZMod.card] at big
  have one := B.bad_card h z b
  have two := B.bad_card h z c
  have := card_union_le (B.bad z b) (B.bad z c)
  omega

def moves (B : Board a p) (z : ZMod p) (b : ℤ) (F : ZMod p → Idx a p) (P Q D : Point) :=
  ∀ r, r∉B.bad z b → F r∈B.on P D ∨ F r∈B.on Q D

theorem Column.some_dense (f : Column B z b F) (h : Range a p) (d : short a D)
    (mv : moves B z b F P Q D) : B.dense z P D ∨ B.dense z Q D := by
  by_contra! e
  let S := univ.filter fun i => F i∈B.on P D
  let T := univ.filter fun i => F i∈B.on Q D
  apply conflict h (f.toTrack.sparse h.odd d e.1 (S:=S) (fun _ x => (mem_filter.mp x).2))
    (f.toTrack.sparse h.odd d e.2 (S:=T) (fun _ x => (mem_filter.mp x).2))
  apply cover_size B h z b b
  intro i hi _
  rcases mv i hi with a|a
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)

theorem Column.both_dense (f : Column B z b F) (g : Column B z c G)
    (h : Range a p) (d : short a D) (n : ¬Agree (a+1) b c)
    (mf : moves B z b F P Q D) (mg : moves B z c G P Q D) : B.dense z P D := by
  by_contra no
  have full := (f.some_dense h d mf).resolve_left no
  let S := univ.filter fun i => F i∈B.on P D
  let T := univ.filter fun i => G i∈B.on P D
  apply conflict h (f.toTrack.sparse h.odd d no (S:=S) (fun _ x => (mem_filter.mp x).2))
    (g.toTrack.sparse h.odd d no (S:=T) (fun _ x => (mem_filter.mp x).2))
  apply cover_size B h z b c
  intro i hi hj
  rcases mf i hi with x|x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x⟩)
  rcases mg i hj with y|y
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y⟩)
  exact (f.ne g n i i (inject (B.paired h.odd Q d) full.1 x y ((f.x i).trans (g.x i).symm)
    ((f.y i).trans (g.y i).symm))).elim

#print axioms Column.both_dense
end Torus.Paired
