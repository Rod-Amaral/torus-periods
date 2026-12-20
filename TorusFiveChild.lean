import TorusFiveRaise

/-! Selecting rows of one value shifts the calculation by one digit. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a}
variable {i j k l s z : K} {f : K → K}

def fixed.child (p : G.fixed f) (small : d ≤ 2) (c : K) :
    Cluster T (d+1) (a+5^d*rep G.b) where
  le := by omega
  x := G.x
  b := c
  rows := G.rows.filter (fun i => f i=c)
  Z := G.next f
  code := by
    intro i hi k
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    rw [G.code i hi,p.eq hi,eq]
    ring

theorem fixed.selected (p : G.fixed f) (small : d ≤ 2) (c : K) (h : G.StableAt f) :
    (p.child small c).fixed (G.nextValue f) :=
  fun i hi k => h i (mem_filter.mp hi).1 k

theorem fixed.raise_in (p : G.fixed f) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (e : f j ≠ f i) (k : K) :
    (G.next f i k:K)=G.nextValue f i := by
  have ji : j ≠ i := fun m => e (congrArg f m)
  let s := (f j-f i)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr ji)
  apply p.raise ht hi sn _ k
  intro l
  apply G.another (l:=0) hi hj ji
  rw [p j hj,p i hi]
  unfold s
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
  ring

theorem fixed.raise_all (p : G.fixed f) (ht : Valid T)
    (change : ∀ c, ∃ i ∈ G.rows, f i ≠ c) : G.StableAt f := by
  intro i hi
  obtain ⟨j,hj,e⟩ := change (f i)
  exact p.raise_in ht hi hj e

theorem join_exists (diff : H.x ≠ G.x) (ne : H.b ≠ G.b) :
    ∃ s, s ≠ 0 ∧ Join G H s :=
  ⟨_,div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr diff),diff,
    (div_mul_cancel₀ _ (sub_ne_zero.mpr diff)).symm,
    Or.inl (div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr diff))⟩

#print axioms fixed.raise_in
#print axioms fixed.selected
end Torus.Five.Profile.Cluster
