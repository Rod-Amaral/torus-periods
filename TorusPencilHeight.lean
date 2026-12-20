import TorusPencilTree
import TorusTreeRays

/-! The load restriction for unit directions holds at arbitrary height. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a d n x : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {r : ZMod p}

def Free (p a n : ℕ) (z : ℕ → ℤ) :=
  ∀ i < p^a, ∀ j < p^a, ∀ k < p^a, i ≠ j → i ≠ k → j ≠ k →
    ¬Line (p^a) n (pt p z i) (pt p z j) (pt p z k)

theorem unique (hz : Free p a n z) (hx : x < p^a)
    {t : ℕ} (ht : (t:ZMod p) ≠ 0) :
    (∑ y ∈ range (p^a), if partner p a d t z x y then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,xi,fi⟩ := mem_filter.mp hi
  obtain ⟨hj,xj,fj⟩ := mem_filter.mp hj
  by_contra ne
  apply hz x hx i (mem_range.mp hi) j (mem_range.mp hj) xi xj ne
  · obtain ⟨u,hu⟩ := Torus.Tree.inv ht a
    have line {w : ℕ} (fw : fits p a d t ((w:ℤ)-x) (z w-z x)) :
        ∃ b : ℤ, (w:ℤ)-x ≡ b*u [ZMOD (p^a : ℕ)] ∧
          (p:ℤ)*z w-p*z x = b*(p:ℤ)^(d+1) := by
      obtain ⟨b,hb,eq⟩ := solve fw
      refine ⟨b,?_,?_⟩
      · rw [Nat.cast_pow]
        apply Int.ModEq.trans _ (eq.mul_right u).symm
        rw [mul_right_comm]
        simpa using hu.symm.mul_right ((w:ℤ)-x)
      · rw [← mul_sub,hb,pow_succ]; ring
    obtain ⟨b,bx,by'⟩ := line fi
    obtain ⟨c,cx,cy⟩ := line fj
    exact ⟨b,c,u,(p:ℤ)^(d+1),bx,by dsimp [pt]; rw [by'],cx,by dsimp [pt]; rw [cy]⟩

theorem load_any (hz : Free p (a+1) n z) (hx : x < p^(a+1))
    (h : r ≠ 0) : load (a+1) d r z x ≤ p^a := by
  unfold load
  apply le_trans (sum_le_sum (fun y hy => charged hx (mem_range.mp hy) d r z))
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun t _ => unique (d:=d) (t:=put r t) hz hx
    (by rw [put_cast]; exact h)))
  simp

theorem limited (hz : Free p (a+1) n z) : Limited p (a+1) z := by
  intro x hx r hr
  rw [Nat.add_sub_cancel]
  exact load_any hz hx (mem_units.mp hr)

theorem no_second (lip : Lip p z) (hz : Free p (a+1) n z)
    (act : Active (root p z)) (i : ZMod p) : Quiet p a (child z i) :=
  descend lip (limited hz) act i

#print axioms no_second
end Torus.Pencil
