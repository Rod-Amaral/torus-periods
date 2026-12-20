import TorusFiveReserved

/-! A supplied terminal direction cannot be any of the directions
    joining large rows in a stack. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

variable {R : Stack T}

theorem difference {u v : K}
    (hi : G.Uniform c i b) (hj : G.Uniform c j b)
    (a : G.Fifth c b i u) (d : G.Fifth c b j v)
    (p : R.row i=G.batch c i) (q : R.row j=G.batch c j)
    (k l : K) (hk : G.val i k=c) (hl : G.val j l=c) :
    R.c j-R.c i=v-u := by
  have hx : G.idx i k ∈ R.row i := by
    rw [p];exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  have hy : G.idx j l ∈ R.row j := by
    rw [q];exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
  obtain ⟨r,er⟩ := R.code _ _ hx
  obtain ⟨t,et⟩ := R.code _ _ hy
  have ex := R.value _ (R.incl _ hx)
  have ey := R.value _ (R.incl _ hy)
  rw [R.last,er,G.code,G.suffix hk,G.suffix2 hi hk] at ex
  rw [R.last,et,G.code,G.suffix hl,G.suffix2 hj hl] at ey
  have eq : rep (R.c j)-rep (R.c i)=G.nextTail c b j l-G.nextTail c b i k+5*(r-t) := by
    norm_num at ex ey
    omega
  have e := congrArg (Int.cast (R:=K)) eq
  simpa [d l hl,a k hk,show (5:K) = 0 by decide] using e

theorem unused (ht : Valid T) (src : G.supplied c b s)
    (hi : G.Uniform c i b) (hj : G.Uniform c j b)
    (p : R.row i=G.batch c i) (q : R.row j=G.batch c j)
    (mi : 3 ≤ G.mass c i) (mj : 3 ≤ G.mass c j) (ij : i ≠ j)
    (sl : 3 ≤ (G.slants c).card) : sec R.c i j ≠ s := by
  intro e
  have ni : 0 < G.mass c i := by omega
  have nj : 0 < G.mass c j := by omega
  obtain ⟨u,a⟩ := G.fifth_at ht hi ni (by omega)
  obtain ⟨v,d⟩ := G.fifth_at ht hj nj (by omega)
  obtain ⟨k,hk⟩ := card_pos.mp ni
  obtain ⟨l,hl⟩ := card_pos.mp nj
  have eq := G.difference hi hj a d p q k l (mem_filter.mp hk).2 (mem_filter.mp hl).2
  rw [sec,div_eq_iff (sub_ne_zero.mpr ij.symm),eq] at e
  have := G.reserved_pair ht src ij hi hj a d e
  omega

#print axioms unused
end Torus.Five.Profile.Band
