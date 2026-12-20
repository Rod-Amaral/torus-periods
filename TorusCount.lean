import TorusSieve

/-!
# An integer sum detecting attainable sizes

The rows depend only on an index count and an lcm. The alternating sum
uses no maximum, point configurations or quantification over lattice lines.
-/
namespace Torus

variable {m n k L : ℕ}

private theorem flip12 {A B C : Point} (h : Line m n A B C) : Line m n B A C := by
  obtain ⟨i,j,u,v,a,b,c,d⟩ := h
  exact ⟨-i,j-i,u,v,by simpa using a.neg,by simpa using b.neg,
    by simpa [sub_mul] using c.sub a,by simpa [sub_mul] using d.sub b⟩

private theorem flip23 {A B C : Point} (h : Line m n A B C) : Line m n A C B := by
  obtain ⟨i,j,u,v,a,b,c,d⟩ := h
  exact ⟨j,i,u,v,c,d,a,b⟩

private theorem ordered_cap {f : Fin k → Point} :
    Cap m n f ↔ ∀ i j l, i < j → j < l → ¬Line m n (f i) (f j) (f l) := by
  constructor
  · exact fun h i j l hi hj => h i j l hi.ne (hi.trans hj).ne hj.ne
  intro h i j l ij il jl e
  rcases lt_or_gt_of_ne ij with hi|hi
  · rcases lt_or_gt_of_ne jl with hj|hj
    · exact h i j l hi hj e
    · rcases lt_or_gt_of_ne il with hl|hl
      · exact h i l j hl hj (flip23 e)
      · exact h l i j hl hi (flip12 (flip23 e))
  · rcases lt_or_gt_of_ne il with hl|hl
    · exact h j i l hi hl (flip12 e)
    · rcases lt_or_gt_of_ne jl with hj|hj
      · exact h j l i hj hl (flip23 (flip12 e))
      · exact h l j i hj hi (flip12 (flip23 (flip12 e)))

namespace Sieve
open Pivot Relations

def pairList (L : ℕ) : List (Fin L × Fin L) :=
  ((List.finRange L).flatMap fun i => (List.finRange L).map fun j => (i,j)).filter
    fun u => decide (Nat.gcd (Nat.gcd u.1.val u.2.val) L = 1)

theorem mem_pairList (u : Fin L × Fin L) : u ∈ pairList L ↔ u ∈ dirs L := by
  obtain ⟨i,j⟩ := u
  simp [pairList,dirs,List.mem_finRange]

def equation (i j l : Fin k) (u : Fin L × Fin L) : Row k :=
  scale u.1.val (coord l - coord i) - scale u.2.val (coord j - coord i)

theorem equation_zero (d : ℕ) (i j l : Fin k) (u : Fin L × Fin L) (x : Fin k → ℤ) :
    (d:ℤ) ∣ equation i j l u x ↔ rel d u (x i) (x j) (x l) := by
  simp only [equation,AddMonoidHom.sub_apply,scale_val,coord_val,rel,Int.modEq_iff_dvd]

def rows (k L : ℕ) : List (Row k) :=
  (List.finRange k).flatMap fun i =>
  (List.finRange k).flatMap fun j =>
  (List.finRange k).flatMap fun l =>
    if i < j ∧ j < l then (pairList L).map (equation i j l) else []

theorem mem_rows (f : Row k) : f ∈ rows k L ↔
    ∃ i j l : Fin k, i < j ∧ j < l ∧ ∃ u ∈ dirs L, equation i j l u = f := by
  simp only [rows,List.mem_flatMap,List.mem_finRange,true_and]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  apply exists_congr
  intro l
  by_cases h : i < j ∧ j < l
  · simp [h,List.mem_map,mem_pairList]
  · simp [h,← and_assoc]

theorem avoids_iff (hm : 0 < m) (hn : 0 < n) (x y : Fin k → ℤ) :
    Avoid m n (rows k (m.lcm n)) x y ↔ Cap m n (fun i => (x i,y i)) := by
  rw [ordered_cap]
  constructor
  · intro h i j l hi hj e
    obtain ⟨u,hu,hx,hy⟩ := (line_iff hm hn _ _ _).mp e
    exact h _ ((mem_rows _).mpr ⟨i,j,l,hi,hj,u,hu,rfl⟩)
      ⟨(equation_zero _ _ _ _ _ _).mpr hx,(equation_zero _ _ _ _ _ _).mpr hy⟩
  · intro h f hf e
    obtain ⟨i,j,l,hi,hj,u,hu,rfl⟩ := (mem_rows _).mp hf
    exact h i j l hi hj ((line_iff hm hn _ _ _).mpr
      ⟨u,hu,(equation_zero _ _ _ _ _ _).mp e.1,(equation_zero _ _ _ _ _ _).mp e.2⟩)

/-- An alternating sum of two products of integer gcd pivots per sublist. -/
def count (m n k : ℕ) : ℤ := alternating m n (rows k (m.lcm n)) []

theorem count_pos (hm : 0 < m) (hn : 0 < n) :
    0 < count m n k ↔ HasCap m n k := by
  rw [count,alternating_pos hm hn]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,(avoids_iff hm hn _ _).mp h⟩
  · rintro ⟨f,h⟩
    refine ⟨fun i => red hm (f i).1,fun i => red hn (f i).2,(avoids_iff hm hn _ _).mpr ?_⟩
    intro i j l ij il jl e
    exact h _ _ _ ij il jl (line_congr (red_eq hm _) (red_eq hn _) (red_eq hm _)
      (red_eq hn _) (red_eq hm _) (red_eq hn _) e)

theorem count_iff (hm : 0 < m) (hn : 0 < n) :
    0 < count m n k ↔ k ≤ tau m n := by
  rw [count_pos hm hn]
  refine ⟨le_tau hm, fun hk => ?_⟩
  obtain ⟨f,h⟩ := tau_spec hm hn
  let e := Fin.castLEEmb hk
  exact ⟨f ∘ e,fun _ _ _ a b c =>
    h _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)⟩

#print axioms count_iff
end Sieve
end Torus
