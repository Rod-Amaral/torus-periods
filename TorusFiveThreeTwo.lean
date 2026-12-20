import TorusFiveBins

/-! Three whole rows in one block and two in another cannot share
    a common three-digit prefix with a fourth digit fixed in each block. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G H : Cluster T 3 a} {i j k l r s : K}

theorem clean (ht : Valid T) (hi : i ∈ G.rows) : Clean (G.val i) := by
  let R : Slice T 2 univ := {
    le := by decide
    idx := G.idx i
    inj := G.inj i
    Z := G.Z i
    dx := G.horiz i
    dy := fun k _ l _ => G.vert hi k l
  }
  have p := R.partial_graph ht (E:=∅) (by simp) (by simp)
  exact fun k x y => p.clean k (mem_univ _) x (mem_univ _) y (mem_univ _)

def twins (G : Cluster T 3 a) (s i : K) := univ.filter (fun z => 2 ≤ G.pile s i z)

theorem twice (ht : Valid T) (hi : i ∈ G.rows) (hj : j ∈ G.rows) (hk : k ∈ G.rows)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s : K) :
    2 ≤ (G.twins s i).card := by
  have sm : Small (G.val i) := ⟨(clean ht hi).range,G.limited ht hi hj hk ij ik jk⟩
  obtain ⟨c,u,v,_,_,uv,_,hu,hv,_⟩ := partition sm
  apply one_lt_card.mpr
  refine ⟨u-s*i,?_,v-s*i,?_,fun e => uv (sub_left_inj.mp e)⟩
  · exact mem_filter.mpr ⟨mem_univ _,by simp [pile,hu]⟩
  exact mem_filter.mpr ⟨mem_univ _,by simp [pile,hv]⟩

theorem Join.twins_disjoint (p : Join G H s) (ht : Valid T) (hi : i ∈ G.rows)
    (hj : j ∈ G.rows) (ij : i ≠ j) (many : 3 ≤ (H.buckets s).card) :
    Disjoint (G.twins s i) (G.twins s j) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have x : 2 ≤ (fiber (G.val i) (s*i+z)).card := (mem_filter.mp hz).2
  have y : 2 ≤ (fiber (G.val j) (s*j+z)).card := (mem_filter.mp hz').2
  have := p.pair_bound (z:=z) ht hi hj ij (card_pos.mp (by omega)) (by omega) (by omega)
  omega

theorem Join.three_two (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (hk : k ∈ G.rows)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hl : l ∈ H.rows) (hr : r ∈ H.rows) (lr : l ≠ r) : False := by
  have vg : G.varying i := G.varies ht hi hj ij.symm
  have vl : H.varying l := H.varies ht hl hr lr.symm
  have vr : H.varying r := H.varies ht hr hl lr
  have many := p.swap.three ht hl hr lr vl vr (two hi vg s)
  have x := twice ht hi hj hk ij ik jk s
  have y := twice ht hj hi hk ij.symm jk ik s
  have z := twice ht hk hi hj ik.symm jk.symm ij s
  have xy := p.twins_disjoint ht hi hj ij many
  have xz := p.twins_disjoint ht hi hk ik many
  have yz := p.twins_disjoint ht hj hk jk many
  have ub := card_le_card (subset_univ (G.twins s i ∪ G.twins s j ∪ G.twins s k))
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    card_union_of_disjoint xy,card_univ,ZMod.card] at ub
  omega

theorem terminal_pair (ht : Valid T) (diff : H.x ≠ G.x)
    (g : 3 ≤ G.rows.card) (h : 2 ≤ H.rows.card) : False := by
  have p : Join G H ((H.b-G.b)/(H.x-G.x)) :=
    ⟨diff,(div_mul_cancel₀ _ (sub_ne_zero.mpr diff)).symm,Or.inr rfl⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Slice.get_three _ g
  obtain ⟨l,hl,r,hr,lr⟩ := one_lt_card.mp h
  exact p.three_two ht hi hj hk ij ik jk hl hr lr

#print axioms terminal_pair
end Torus.Five.Profile.Cluster
