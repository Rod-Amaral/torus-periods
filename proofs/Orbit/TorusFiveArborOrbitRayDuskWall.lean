import TorusFiveArborOrbitRayDuskColor
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable [Fintype α] {G:Net α} {H M T:Finset α}

def Alone (G:Net α) (U:Finset α):Prop:=∀x∈U,∀y∈U,¬G.edge x y

def fan (G:Net α) (U:Finset α):Finset α:=U.biUnion (near G univ)
def zone (G:Net α) (U:Finset α):Finset α:=U ∪ fan G U

structure Guarded (G:Net α) (H M:Finset α):Prop where
  separate:Disjoint H M
  leaves:Alone G M
  wall:Alone G (H ∪ fan G M)

theorem fan_member:x∈fan G U ↔ ∃y∈U,G.edge y x:=by simp [fan,mem_biUnion,neighbors]

theorem fan_size (D:Bound G univ n) (U:Finset α):(fan G U).card≤U.card*n:=by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=U) (fun x _=>D x (mem_univ x))

theorem zone_size (D:Bound G univ n) (U:Finset α):(zone G U).card≤U.card*(n+1):=by
  rw [mul_add,mul_one,add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (fan_size D U) _)

theorem home (G:Net α) (X:x∈U):x∈zone G U:=mem_union_left _ X

theorem link_zone (X:x∈U) (E:G.edge x y):y∈zone G U:=
  mem_union_right _ (fan_member.mpr ⟨x,X,E⟩)

theorem Guarded.more (C:Guarded G H M) (Y:Alone G (near G univ v))
    (O:v∉zone G (zone G (H ∪ fan G M))):Guarded G H (insert v M):=by
  have K:v∉H ∪ fan G M:=fun E=>O (home _ (home _ E))
  have L (x) (X:x∈M):¬G.edge x v:=fun E=>K (mem_union_right _ (fan_member.mpr ⟨x,X,E⟩))
  have A (x) (X:x∈H ∪ fan G M) (y) (Z:y∈near G univ v):¬G.edge x y:=
    fun E=>O (link_zone (link_zone X E) (G.sym (neighbors.mp Z).2))
  constructor
  · apply disjoint_left.mpr
    intro x X W
    rcases mem_insert.mp W with rfl|W
    · exact K (mem_union_left _ X)
    exact disjoint_left.mp C.separate X W
  · intro x X y Z
    rcases mem_insert.mp X with rfl|X' <;> rcases mem_insert.mp Z with rfl|Z'
    · exact G.no _
    · exact fun E=>L _ Z' (G.sym E)
    · exact L _ X'
    exact C.leaves _ X' _ Z'
  have J (x) (X:x∈H ∪ fan G (insert v M)):x∈H ∪ fan G M ∨ x∈near G univ v:=by
    rcases mem_union.mp X with V|V
    · exact .inl (mem_union_left _ V)
    obtain ⟨y,Z,E⟩:=fan_member.mp V
    rcases mem_insert.mp Z with rfl|Z
    · exact .inr (neighbors.mpr ⟨mem_univ _,E⟩)
    exact .inl (mem_union_right _ (fan_member.mpr ⟨y,Z,E⟩))
  intro x X y Z
  rcases J _ X with Q|Q <;> rcases J _ Z with W|W
  · exact C.wall _ Q _ W
  · exact A _ Q _ W
  · exact fun E=>A _ W _ Q (G.sym E)
  exact Y _ Q _ W

end
end Torus.Duplex.Dusk
