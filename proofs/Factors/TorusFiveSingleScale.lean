import TorusFiveSingleMain
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

def Patch (a t n:ℕ) (z:ℕ→ℤ) (f:ℕ→ZMod 2) (A:ZMod 2) :=
  ∃ r<2^t, (∀ x<2^(a+1),f (r+2^t*x)=A) ∧
    ∃ w, Feasible 2 (a+1) n w ∧
      Scaled 2 (a+1) (t+t) (fun x => z (r+2^t*x)) w

theorem OneClass.extract (c:OneClass a t f A)
    (h:Feasible 2 (a+1+t) (n+s+t) z)
    (v:∀ k, t=k+1 → Tint 2 (a+1+t) k z f)
    (small:∀ x<2^(a+1+t), f x=A →
      ∀ j, t≤j → j<s → load (a+1+t) j bit z x<2^(a+t)) :
    ∃ r<2^t, (∀ x<2^(a+1),f (r+2^t*x)=A) ∧
      ∃ w, Feasible 2 (a+1) n w ∧ Scaled 2 (a+1) (s+t) (fun x => z (r+2^t*x)) w := by
  induction t generalizing z f with
  | zero =>
    rw [OneClass] at c
    have can : CanCut 2 a s z := fun j hj =>
      ⟨bit,one_ne_zero,fun x hx => small x hx (c x hx) _ (Nat.zero_le _) hj⟩
    obtain ⟨w,ok,g⟩ := can.strip (n:=n) h
    refine ⟨0,by decide,fun x hx => by simpa using c x hx,w,ok,?_⟩
    simpa only [pow_zero,one_mul,zero_add,add_zero] using g
  | succ t ih =>
    rw [OneClass] at c
    obtain ⟨i,l,li,c,off⟩ := c
    have u := v t rfl
    have more (x:ℕ) (hx:x<2^(a+1+t)) (ex:(f ∘ put i) x=A) (j:ℕ) (tj:t≤j) (js:j<s) :
        load (a+1+t) j bit (child z i) x<2^(a+t) := by
      have lim := load_any (a:=a+1+t) (d:=j) h.free (put_lt i hx) (one_ne_zero:bit≠0)
      rw [load_step h.lip,show 2^(a+1+t)=2*2^(a+t) by rw [show a+1+t=a+t+1 by omega,pow_succ']] at lim
      rcases tj.eq_or_lt with rfl|e
      · have g : 0<cross (a+1+t) t bit z i x := by
          unfold cross
          apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
          have hy : 0<2^(a+1+t) := by positivity
          apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hy))
          rw [ite_eq_left ⟨li,(u.cross_bit (a:=a+1+t) li hx hy).mpr
            (fun he => off _ hy (he.trans ex))⟩];decide
        omega
      have b := small _ (put_lt i hx) ex j e js
      rw [←Nat.add_assoc,load_step h.lip,←Nat.add_assoc,pow_succ'] at b
      omega
    have col : ∀ k,t=k+1 → Tint 2 (a+1+t) k (child z i) (f ∘ put i) := by
      intro k eq
      subst t
      exact u.down h.lip i
    obtain ⟨r,hr,fix,w,ok,g⟩ := ih c (h.restrict i) col more
    have eq (x:ℕ) : put i r+2^(t+1)*x=put i (r+2^t*x) := by
      unfold put
      ring
    refine ⟨put i r,put_lt i hr,fun x hx => by rw [eq];exact fix x hx,w,ok,?_⟩
    intro x hx y hy
    dsimp only
    rw [eq,eq,dy h.lip,g x hx y hy,←Nat.add_assoc s t 1,pow_succ' _ (s+t),mul_assoc]

#print axioms OneClass.extract
end Torus.Pencil
