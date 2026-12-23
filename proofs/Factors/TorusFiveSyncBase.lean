import TorusFiveForestBound
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Feasible.tail_cap (h:Feasible 2 (a+1) n z)
    (small:n≤a+1+(s+b+1)) (hx:x<2^(a+1)) :
    massAbove 2 b s (a+1) z x≤(b+2)*2^a := by
  let L (w:ℕ×ZMod 2) := load (a+1) (s+w.1) w.2 z x
  have g : ∀ w∈Allowed 2 (b+1), L w≤2^a := by
    rintro ⟨j,l⟩ hj
    rcases (allowed_iff.mp hj).2 with nl|e
    · exact load_any h.free hx nl
    exact top_limit h.free (by omega) hx l
  have G := sum_le_card_nsmul _ _ _ g
  rw [smul_eq_mul,allowed_size (Nat.succ_pos b),show 2-1=1 by decide,mul_one] at G
  exact G

theorem CanCut.tail_min (h:Feasible 2 (a+1) (n+s) z) (v:CanCut 2 a s z)
    (hx:x<2^(a+1)) (b:ℕ) :
    (a+1)*2^a ≤ massAbove 2 b s (a+1) z x := by
  induction s generalizing z with
  | zero =>
    simpa only [massAbove,zero_add,show 2-1=1 by decide,mul_one] using atom_total h.lip a b x
  | succ s ih =>
    obtain ⟨r,nr,g⟩ := v 0 (Nat.succ_pos s)
    have q := spare h.lip (limited h.free) nr g
    have more : CanCut 2 a s (Torus.Tree.cut 2 (a+1) z) := by
      intro t ht
      obtain ⟨l,nl,u⟩ := v (t+1) (by omega)
      exact ⟨l,nl,fun x hx => by rw [←shift_load h.lip q _ _ hx];exact u x hx⟩
    apply (ih (h.cut q) more).trans_eq
    apply sum_congr rfl
    intro w _
    rw [show s+1+w.1=s+w.1+1 by omega,shift_load h.lip q _ _ hx]

theorem mass_step (lip:Lip 2 z) (i:ZMod 2) (a b s x:ℕ) :
    2*massAbove 2 b s a (child z i) x≤massAbove 2 b s (a+1) z (put i x) := by
  unfold massAbove
  simp only [load_step lip,sum_add_distrib,←mul_sum]
  omega

#print axioms CanCut.tail_min
#print axioms Feasible.tail_cap
end Torus.Pencil
