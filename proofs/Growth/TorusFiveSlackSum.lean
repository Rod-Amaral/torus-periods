import TorusFiveSlackStep
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


def waste (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) :=
  ∑ w∈Allowed p (b+1),gap a w.1 w.2 z x

theorem Feasible.waste_bound (u:Feasible p (a+1) n z) (le:n≤a+1+(b+1)) (hx:x<p^(a+1)) :
    (a+1)*(p-1)*p^a+waste p (a+1) b z x≤((b+1)*(p-1)+1)*p^a := by
  apply le_trans (Nat.add_le_add_right (atom_total u.lip a b x) _)
  rw [waste,←sum_add_distrib,←allowed_size (p:=p) (Nat.succ_pos b)]
  apply le_trans (sum_le_card_nsmul _ _ (p^a) _)
  · rw [smul_eq_mul]
  rintro ⟨d,r⟩ hw
  obtain ⟨lt,side⟩:=allowed_iff.mp hw
  have B (y:ℕ) (hy:y<p^(a+1)) : load (a+1) d r z y≤p^a:=by
    rcases side with v|v
    · exact load_any u.free hy v
    exact top_limit u.free (by omega) hy _
  have g : gap (a+1) d r z x≤p^a-load (a+1) d r z x :=
    gap_le (fun y hy _=>by have:=B y hy;omega)
  dsimp only
  have:=B x hx
  omega

theorem waste_branch (hz:Lip p z) (i:F) (a b x:ℕ) :
    p*waste p a b (child z i) x≤waste p (a+1) b z (put i x) := by
  rw [waste,waste,mul_sum]
  exact sum_le_sum (fun w _=>gap_branch hz i _ _ _ _)

theorem waste_shift (hz:Lip p z) (q:Quiet p a z) (hx:x<p^a) (b:ℕ) :
    waste p a b (Torus.Tree.cut p a z) x≤waste p a (b+1) z x := by
  let J (u:ℕ×F) : ℕ×F := (u.1+1,u.2)
  have incl:(Allowed p (b+1)).image J ⊆ Allowed p (b+1+1) := by
    intro w hw
    obtain ⟨⟨d,r⟩,v,rfl⟩:=mem_image.mp hw
    obtain ⟨lt,y⟩:=allowed_iff.mp v
    exact allowed_iff.mpr ⟨Nat.succ_lt_succ lt,y.imp_right (congrArg Nat.succ)⟩
  have inj:Function.Injective J:=by rintro ⟨d,r⟩ ⟨e,s⟩ eq;simpa [J] using eq
  unfold waste
  apply le_trans _ (sum_le_sum_of_subset incl)
  rw [sum_image inj.injOn]
  exact sum_le_sum (fun w _=>gap_shift hz q hx _ _)

theorem gap_zero (hz:Quiet p a z) (hr:r≠0) (x:ℕ) : gap a 0 r z x=0 := by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y hy _
  rw [hz y hy r (mem_units.mpr hr)];exact Nat.zero_le _

#print axioms Feasible.waste_bound
#print axioms waste_shift

end Torus.Pencil
