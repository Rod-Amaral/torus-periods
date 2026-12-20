import TorusFiveDecodePattern

/-! Reading the total and the numbers above fixed thresholds in the original coordinates. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}
open Test
variable {A : K}

def rowCode (b c A : K) := pattern G.val b c A 1

def colCode (b c A h : K) :=
  let f := G.rowCode b c A
  column (f 0) (f 1) (f 2) (f 3) (f 4) h

theorem col_read (an : A ≠ 0) (b c h : K) (U : ℕ → ℕ) :
    let r := G.colCode b c A h
    U r.a+U r.b+U r.c+U r.d+U r.e=∑ i, U (G.mass (c+A*h) i) := by
  dsimp only [colCode,rowCode,column]
  rw [← (shift b 1 one_ne_zero).sum_comp (fun i => U (G.mass (c+A*h) i)),expandN]
  simp only [Test.read G.val an]
  rfl

theorem col_total (an : A ≠ 0) (b c h : K) :
    totalV (G.colCode b c A h)=G.total (c+A*h) :=
  G.col_read an b c h id

theorem col_count (an : A ≠ 0) (b c h : K) (n : ℕ) :
    numAt (G.colCode b c A h) n=(univ.filter (fun i => n ≤ G.mass (c+A*h) i)).card := by
  have E := G.col_read an b c h (fun u => if n ≤ u then 1 else 0)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at E
  exact E

theorem short (ht : Valid T) (small : ∀ i c, G.mass c i ≤ 4)
    (an : A ≠ 0) (b c i : K) : G.rowCode b c A i ∈ shortRows := by
  apply List.mem_filter.mpr
  refine ⟨in_list (Test.clean (G.clean ht _) c an),?_⟩
  apply List.all_eq_true.mpr
  intro z _
  apply decide_eq_true
  rw [rowCode,Test.read G.val an]
  exact Nat.lt_succ_of_le (small _ _)

theorem winning (ht : Valid T) (small : ∀ i c, G.mass c i ≤ 4)
    (cap : ∀ c, G.total c ≤ 17)
    (b c : K) (big : 3 ≤ G.mass c b) {l : K} (e : G.val b l ≠ c) :
    ∃ h u, h ≠ u ∧ goodPair (G.colCode b c (G.val b l-c) h)
      (G.colCode b c (G.val b l-c) u) := by
  let A := G.val b l-c
  have an : A ≠ 0 := sub_ne_zero.mpr e
  let f := G.rowCode b c A
  have law : Legal f := Test.valid an one_ne_zero b c
    (fun s sn t => G.counts ht s t (Or.inl sn))
  have p : 3 ≤ (f 0).get 0 := by
    unfold f rowCode
    rw [Test.read G.val an,one_mul,add_zero,mul_zero,add_zero]
    exact big
  have q : 0 < (f 0).get 1 := by
    unfold f rowCode
    rw [Test.read G.val an,one_mul,add_zero,mul_one]
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,by unfold A;ring⟩⟩
  have ok := passed law (G.short ht small an b c) p q
  exact decode ok (fun h => (G.col_total an b c h).le.trans (cap _))
    (fun r => G.no_pattern ht (decoded_pattern an r.1 r.2))

#print axioms winning
end Torus.Five.Profile.Band
