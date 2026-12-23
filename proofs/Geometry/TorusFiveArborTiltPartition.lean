import TorusFiveArborTiltFixed
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- Partition into k disjoint layers. -/
inductive Partition (p a:ℕ) (f:ι→Point):ℕ→Finset ι→Prop
  | empty:Partition p a f 0 ∅
  | add {k:ℕ} {V:Finset ι} {g:ℤ→ι}:Layer p a f V g →
      Partition p a f k (V \ selected V g) → Partition p a f (k+1) V

def Universal (p a k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀u:ℤ→ℤ, Compatible p a u → (V.filter (fun i=>Picks p a u (f i))).card=k

variable {g:ℤ→ι}

theorem Layer.remove (G:Layer p a f V g) {u:ℤ→ℤ} (U:Compatible p a u):
    ((V \ selected V g).filter (fun i=>Picks p a u (f i))).card+1=
      (V.filter (fun i=>Picks p a u (f i))).card:=by
  rw [←G.one U,card_filter,card_filter,card_filter]
  exact sum_sdiff (show selected V g⊆V from filter_subset _ _)

theorem Partition.universal (T:Partition p a f k V):Universal p a k f V:=by
  induction T with
  | empty=>intro u U;simp
  | add G _ ih=>
    intro u U
    rw [←G.remove U,ih u U]

theorem Universal.balanced (W:Universal p a k f V):Balanced (p^a) k f V:=by
  intro t y c
  let u (x:ℤ):=t*(x-y)+c
  have U:Compatible p a u:=by
    intro d hd x z E
    exact ((E.sub_right y).mul_left t).add_right c
  rw [←W u U,card_filter]
  apply sum_congr rfl
  intro i _
  have E:(f i).1-c ≡ t*((f i).2-y) [ZMOD ↑(p^a:ℕ)] ↔ Picks p a u (f i):=by
    rw [Picks,Nat.cast_pow]
    constructor
    · intro h
      simpa only [sub_add_cancel] using h.add_right c
    intro h
    simpa only [u,add_sub_cancel_right] using h.sub_right c
  simp only [E]

theorem Balanced.partition (hp:p.Prime) (B:Balanced (p^a) k f V):
    Partition p a f k V:=by
  induction k generalizing V with
  | zero=>
    by_cases M:V.Nonempty
    · obtain ⟨i,hi⟩:=M
      have W:=B 0 0 (f i).1
      rw [←card_filter,card_eq_zero] at W
      exact False.elim ((ne_empty_iff_nonempty.mpr ⟨i,mem_filter.mpr ⟨hi,by simp⟩⟩) W)
    rw [not_nonempty_iff_eq_empty.mp M]
    exact .empty
  | succ k ih=>
    have M:V.Nonempty:=by
      by_contra! h
      have W:=B 0 0 0
      simp [h] at W
    obtain ⟨g,G⟩:=B.layer hp M
    apply Partition.add G (ih ?_)
    have J:Universal p a 1 f (selected V g):=fun _ h=>G.one h
    intro t y c
    have H:=B t y c
    rw [←sum_sdiff (show selected V g⊆V from filter_subset _ _),J.balanced t y c] at H
    exact Nat.succ.inj H

theorem balanced_iff (hp:p.Prime):Balanced (p^a) k f V ↔ Universal p a k f V:=
  ⟨fun B=>(B.partition hp).universal,fun W=>W.balanced⟩

#print axioms Balanced.partition
#print axioms balanced_iff

end Torus.Projection
