import TorusFiveSinglePath
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem OneClass.excluded (c:OneClass a t f A)
    (h:Feasible 2 (a+1+t) n z)
    (v:∀ k, t=k+1 → Tint 2 (a+1+t) k z f) (le:t≤d)
    (small:∀ x<2^(a+1+t), f x=A →
      ∀ j, t≤j → j≤d → load (a+1+t) j bit z x<2^(a+t))
    (pos:∀ x<2^(a+1+t), f x=A → 0<load (a+1+t) d bit z x) :
    False := by
  induction t generalizing z f with
  | zero =>
    rw [OneClass] at c
    have can : CanCut 2 a (d+1) z := by
      intro j hj
      exact ⟨bit,one_ne_zero,fun x hx => small x hx (c x hx) _ (Nat.zero_le _) (by omega)⟩
    have hx : 0<2^(a+1) := by positivity
    exact (pos 0 hx (c _ hx)).ne' (can.binary_zero h hx)
  | succ t ih =>
    rw [OneClass] at c
    obtain ⟨i,l,li,c,off⟩ := c
    have u := v t rfl
    have ext (x:ℕ) (ex:(f ∘ put i) x=A) (r:ZMod 2) (ri:r≠i) (y:ℕ) (hy:y<2^(a+1+t)) :
        f (put r y)≠f (put i x) := by
      have rl := (by decide : ∀ i l r:ZMod 2,l≠i → r≠i → r=l) _ _ _ li ri
      rw [rl,show f (put i x)=A from ex]
      exact off y hy
    refine ih c ((h.raise_height (Nat.le_succ n)).restrict i) ?_ (by omega) ?_ ?_
    · intro k eq
      subst t
      exact u.down h.lip i
    · intro x hx ex j tj jd
      have lim := load_any (a:=a+1+t) (d:=j) h.free (put_lt i hx) (one_ne_zero:bit≠0)
      rw [load_step h.lip,show 2^(a+1+t)=2*2^(a+t) by rw [show a+1+t=a+t+1 by omega,pow_succ']] at lim
      rcases tj.eq_or_lt with rfl|e
      · have g : 0<cross (a+1+t) t bit z i x := by
          unfold cross
          apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
          have hy : 0<2^(a+1+t) := by positivity
          apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hy))
          rw [ite_eq_left ⟨li,(u.cross_bit (a:=a+1+t) li hx hy).mpr (ext x ex l li 0 hy)⟩];decide
        omega
      have b := small _ (put_lt i hx) ex j e jd
      rw [←Nat.add_assoc,load_step h.lip,←Nat.add_assoc,pow_succ'] at b
      omega
    · intro x hx ex
      have p := pos _ (put_lt i hx) ex
      rw [←Nat.add_assoc,load_step h.lip,u.cross_later (a:=a+1+t) hx (ext x ex) le] at p
      omega

#print axioms OneClass.excluded
end Torus.Pencil
