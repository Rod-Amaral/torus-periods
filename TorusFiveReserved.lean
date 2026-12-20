import TorusFiveLastBound

/-! A shared third digit reserves a terminal direction at every
    fourth digit. A pair of sufficiently large cells cannot join on it. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def supplied (c b s : K) := ∃ y : I, ∃ v : ℤ,
  (y.val:K) ≠ G.t ∧ ((T y).val:ℤ)=(G.a+25*rep c)+125*(rep b+v) ∧
  (v:K)=s*((y.val:K)-G.t)

theorem reserved (p : G.supplied c b s) (h : G.Uniform c i b) : s ∈ G.room c i := by
  obtain ⟨y,v,yt,hy,eq⟩ := p
  apply G.mem_room.mpr
  intro t ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  have E : G.val i k=c := (mem_filter.mp hk).2
  let u := (y.val:ℤ)-(G.idx i k).val
  have e : (u:K)=(y.val:K)-G.t := by
    unfold u
    rw [G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [e];exact sub_ne_zero.mpr yt
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨w,hw⟩
    exact un (by rw [hw];simp [show (25:K) = 0 by decide])
  apply cover (d:=3) (j:=0) (v:=v-5*G.nextTail c b i k) out (by simp [u]) _ un
  · rw [e]
    simpa [show (5:K) = 0 by decide] using eq
  rw [hy,G.code,G.suffix E,G.suffix2 h E]
  ring

theorem reserved_pair {u v : K} (ht : Valid T) (p : G.supplied c b s) (ij : i ≠ j)
    (hi : G.Uniform c i b) (hj : G.Uniform c j b)
    (a : G.Fifth c b i u) (d : G.Fifth c b j v)
    (e : v-u=s*(j-i)) : G.mass c i+G.mass c j ≤ 5 := by
  obtain ⟨y,r,yt,hy,eq⟩ := p
  let t := u-s*i
  obtain ⟨S,ub,yes⟩ := G.last_bound ht yt hy eq t
  have sub (j z : K) (f : G.Uniform c j b) (q : G.Fifth c b j z)
      (g : z=s*j+t) : G.batch c j ⊆ S := by
    intro w hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    have tmp : G.val j l=c := (mem_filter.mp hl).2
    exact yes j l _ tmp (G.suffix2 f tmp) ((q l tmp).trans g)
  have incl := union_subset (sub i u hi a (by unfold t;ring))
    (sub j v hj d (by unfold t;linear_combination e))
  have bound := (card_le_card incl).trans ub
  rwa [card_union_of_disjoint (G.batch_disjoint ij c),G.batch_card,G.batch_card] at bound

#print axioms reserved_pair
end Torus.Five.Profile.Band
