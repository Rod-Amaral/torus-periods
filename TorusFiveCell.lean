import TorusFiveSlice
import TorusFiveExposure

/-! Any cell of size at least three has a common next digit unless some
    entire row of the block is of the chosen color. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n) {i k c : K}

def tail (i c k : K) := (G.Z i k-rep c)/5

theorem suffix (h : G.val i k=c) : G.Z i k = rep c+5*G.tail i c k := by
  have dv := five_dvd (G.Z i k-rep c) (by rw [Int.cast_sub,cast_rep];exact sub_eq_zero.mpr h)
  rw [tail,Int.mul_ediv_cancel' dv]
  ring

def slice (i c : K) : Slice T (n+1) (fiber (G.val i) c) where
  le := by have := G.le;omega
  idx := G.idx i
  inj := G.inj i
  Z := G.tail i c
  dx := G.horiz i
  dy := by
    intro k hk l hl
    have e : G.val i k=c := (mem_filter.mp hk).2
    have q : G.val i l=c := (mem_filter.mp hl).2
    rw [G.vert,G.suffix e,G.suffix q]
    ring

theorem tail_fixed (ht : Valid T) (w : ∀ j, ∃ l, G.val j l ≠ c)
    (rich : 3 ≤ (fiber (G.val i) c).card)
    (k : K) (hk : G.val i k=c) (l : K) (hl : G.val i l=c) :
    (G.tail i c k:K) = G.tail i c l := by
  let E := Test.directions G.val i c
  have nz : 0 ∉ E := fun h => (Test.member.mp h).1 rfl
  have mass : 6 ≤ (fiber (G.val i) c).card+E.card :=
    enough (G.clean ht) (fun s sn z => G.counts ht s z (Or.inl sn)) w rich
  have out (u : K) (hu : u ∈ fiber (G.val i) c) (s : K) (hs : s ∈ E) :
      Outside T (G.idx i u) (n+1) s := by
    obtain ⟨_,j,ji,v,hv⟩ := Test.member.mp hs
    have eq : G.val i u=c := (mem_filter.mp hu).2
    exact G.another (l:=v) ji (by rw [eq];exact hv)
  have p := (G.slice i c).partial_graph ht nz out
  exact p.fixed mass k (mem_filter.mpr ⟨mem_univ _,hk⟩) l (mem_filter.mpr ⟨mem_univ _,hl⟩)

theorem cell_fixed (ht : Valid T) (w : ∀ j, ∃ l, G.val j l ≠ c)
    (rich : 3 ≤ (fiber (G.val i) c).card)
    (k : K) (hk : G.val i k=c) (l : K) (hl : G.val i l=c) :
    G.Z i k ≡ G.Z i l [ZMOD 25] := by
  obtain ⟨q,hq⟩ := five_dvd (G.tail i c l-G.tail i c k)
    (by rw [Int.cast_sub,G.tail_fixed ht w rich k hk l hl,sub_self])
  rw [G.suffix hk,G.suffix hl]
  exact Int.modEq_iff_dvd.mpr ⟨q,by omega⟩

#print axioms cell_fixed
end Torus.Five.Profile.Band
