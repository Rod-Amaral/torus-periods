import TorusFiveOther

/-! If two rows meet the same projected value, the two multiplicities and
    the number of projected values in the other block add up to at most six. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a} {i j k l s z h : K}

def marks (G : Cluster T d a) (s z i : K) :=
  (fiber (G.val i) (s*i+z)).image (fun k => (G.score s z i k:K))

theorem Join.compare (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows)
    (u : G.val i k=s*i+z) (w : G.val j l=s*j+z) (occ : h ∈ H.buckets s)
    (e : (G.score s z i k:K)-G.changeBy H s z h*i =
      (G.score s z j l:K)-G.changeBy H s z h*j) : G.idx i k = G.idx j l := by
  obtain ⟨r,hr,t,et⟩ := mem_buckets.mp occ
  let v := G.changeBy H s z h
  let V := G.field s z v
  obtain ⟨mx,x⟩ := G.same_col hi u v
  obtain ⟨my,y⟩ := G.same_col hj w v
  have inj := V.injective ht (G.reg p.ok z v) p.diff.symm ⟨_,p.other z hr et⟩
  apply inj mx my
  exact x.trans (e.trans y.symm)

theorem Join.preserve (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (occ : (H.buckets s).Nonempty) (z : K) :
    (G.marks s z i).card = (fiber (G.val i) (s*i+z)).card := by
  obtain ⟨h,hh⟩ := occ
  apply card_image_iff.mpr
  intro k hk l hl eq
  apply G.inj i
  exact p.compare ht hi hi (mem_filter.mp hk).2 (mem_filter.mp hl).2 hh (congrArg (· - _) eq)

theorem Join.pair_bound (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ij : i ≠ j)
    (occ : (H.buckets s).Nonempty)
    (u : 0 < (fiber (G.val i) (s*i+z)).card)
    (w : 0 < (fiber (G.val j) (s*j+z)).card) :
    (fiber (G.val i) (s*i+z)).card + (fiber (G.val j) (s*j+z)).card +
      (H.buckets s).card ≤ 6 := by
  let B := H.buckets s
  let D := B.image (fun h => G.changeBy H s z h*(j-i))
  have card : D.card = B.card := card_image_of_injective B
    (fun _ _ h => p.change_inj z (mul_right_cancel₀ (sub_ne_zero.mpr ij.symm) h))
  have sep (t : K) (m : t ∈ D) (x : K) (hx : x ∈ G.marks s z i)
      (y : K) (hy : y ∈ G.marks s z j) : x+t ≠ y := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp m
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    intro e
    apply G.disjoint ij (k:=k) (l:=l)
    exact p.compare ht hi hj (mem_filter.mp hk).2 (mem_filter.mp hl).2 hr
      (by linear_combination e)
  rw [← p.preserve ht hi occ z,← p.preserve ht hj occ z,← show D.card = (H.buckets s).card from card]
  exact translate _ _ _ (card_pos.mp (by rw [p.preserve ht hi occ];exact u))
    (card_pos.mp (by rw [p.preserve ht hj occ];exact w))
    (card_pos.mp (by rw [card];exact card_pos.mpr occ)) sep

#print axioms Join.pair_bound
end Torus.Five.Profile.Cluster
