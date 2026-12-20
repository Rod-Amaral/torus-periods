import TorusFiveBinaryFour

/-! Four equally sized groups at the first binary level. -/
namespace Torus.BinaryCases
open Finset
variable {p : ℕ}

def cell {ι : Type} [Fintype ι] (f : ι → Point) (A : XY 2) :=
  Finset.univ.filter (fun i => xy 2 (f i) = A)

variable {ι : Type} [Fintype ι] {f : ι → Point} {A B : XY 2}

theorem mem_cell {i : ι} : i ∈ cell f A ↔ xy 2 (f i) = A := by simp [cell]

theorem single (hn : A ≠ B) : Disjoint (cell f A) (cell f B) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hn ((mem_cell.mp hi).symm.trans (mem_cell.mp hj))

variable [DecidableEq ι]

theorem pair_line {i j k : ι} (hi : i ∈ cell f A ∪ cell f B)
    (hj : j ∈ cell f A ∪ cell f B) (hk : k ∈ cell f A ∪ cell f B) :
    Line 2 2 (f i) (f j) (f k) := by
  rw [plane_det (by decide : Nat.Prime 2)]
  simp only [mem_union,mem_cell] at hi hj hk
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hk with hk|hk <;>
    rw [hi,hj,hk] <;> unfold det <;> ring

theorem pair_bound (hp : p.Prime) (ho : 2 < p)
    (cap : Cap (2*p) (2*p) f) (hn : A ≠ B) :
    (cell f A).card + (cell f B).card ≤ p+1 := by
  classical
  rw [← card_union_of_disjoint (single hn)]
  exact (slice_arc (q:=2) (k:=1) (by decide) hp ho (plane p hp ho).le f cap
    (cell f A ∪ cell f B) (fun _ hi _ hj _ hk => pair_line hi hj hk)).1

theorem two_groups (hp : p.Prime) (ho : 2 < p)
    (cap : Cap (2*p) (2*p) f)
    {i j k : ι} (hi : i ∈ cell f A ∪ cell f B)
    (hj : j ∈ cell f A ∪ cell f B) (hk : k ∈ cell f A ∪ cell f B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    det (xy p (f i)) (xy p (f j)) (xy p (f k)) ≠ 0 := by
  rw [Ne,← plane_det hp]
  exact fun h => cap _ _ _ ij ik jk
    ((split (split_aux (by decide : Nat.Prime 2) hp ho 1) _ _ _).mpr ⟨pair_line hi hj hk,h⟩)

omit [DecidableEq ι] in
theorem four_cells : (cell f (0,0)).card + (cell f (0,1)).card +
    (cell f (1,0)).card + (cell f (1,1)).card = Fintype.card ι := by
  have count := sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=fun i => xy 2 (f i)) (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  have cov : (Finset.univ : Finset (XY 2)) = {(0,0),(0,1),(1,0),(1,1)} := by decide
  rw [cov] at count
  simp only [cell,sum_const,smul_eq_mul,mul_one,card_univ] at count ⊢
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at count
  omega

theorem groups_seven {f : Fin 16 → Point} (cap : Cap 14 14 f) (A : XY 2) :
    (cell f A).card = 4 := by
  have bound {A B : XY 2} (ne : A ≠ B) := pair_bound (p:=7) (by decide) (by decide) cap ne
  have h := four_cells (f:=f)
  rw [Fintype.card_fin] at h
  have a := bound (A:=(0,0)) (B:=(0,1)) (by decide)
  have b := bound (A:=(0,0)) (B:=(1,0)) (by decide)
  have c := bound (A:=(0,0)) (B:=(1,1)) (by decide)
  have d := bound (A:=(0,1)) (B:=(1,0)) (by decide)
  have e := bound (A:=(0,1)) (B:=(1,1)) (by decide)
  have g := bound (A:=(1,0)) (B:=(1,1)) (by decide)
  have cases : ∀ a : XY 2, a=(0,0) ∨ a=(0,1) ∨ a=(1,0) ∨ a=(1,1) := by decide
  rcases cases A with rfl|rfl|rfl|rfl <;> omega

#print axioms groups_seven
end Torus.BinaryCases
