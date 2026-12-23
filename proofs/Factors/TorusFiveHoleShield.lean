import TorusFiveHoleBudget
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}

def Shield (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) (r:ZMod p) :=
  r≠0 ∧ load (a+1) d r z x=0 ∧
  ∃ y<p^(a+1), (p:ℤ)^d ∣ z y-z x ∧ load (a+1) d r z y=p^a

theorem identical_cross (lip:Lip p z) (u:(p:ℤ)^d ∣ child z i y-child z i x) (r:F) :
    cross a d r z i x=cross a d r z i y := by
  have g : z (put i x) ≡ z (put i y) [ZMOD (p:ℤ)^(d+1)] := by
    rw [Int.modEq_iff_dvd,dy lip,pow_succ']
    exact mul_dvd_mul_left _ u
  have cmp (l:F) (v:ℕ) :
      matchAt p d 0 r ((put l v:ℤ)-put i x) (z (put l v)-z (put i x)) ↔
      matchAt p d 0 r ((put l v:ℤ)-put i y) (z (put l v)-z (put i y)) := by
    have e : (put i x:ℤ) ≡ put i y [ZMOD (p:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,put_cast]
    have a1 := Int.ModEq.sub (Int.ModEq.refl (z (put l v))) g
    have a2 := Int.ModEq.mul_left' (c:=(p:ℤ)^d) (((Int.ModEq.refl (put l v:ℤ)).sub e).mul_left r.val)
    rw [matchAt,matchAt,show 0+1+d=d+1 by omega, mul_assoc,mul_assoc]
    rw [←pow_succ] at a2
    exact ⟨fun h => a1.symm.trans (h.trans a2), fun h => a1.trans (h.trans a2.symm)⟩
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro v _
  simp only [cmp l v]

theorem Shield.branch (h:Feasible p (a+2) n z)
    (g:Shield p a d (child z i) x r) : Shield p (a+1) d z (put i x) r := by
  obtain ⟨nr,v,y,hy,u,w⟩ := g
  have t := load_any (d:=d) h.free (put_lt i hy) nr
  rw [load_step h.lip,w,pow_succ'] at t
  refine ⟨nr,?_,_,put_lt i hy,?_,?_⟩
  · rw [load_step h.lip,identical_cross h.lip u,v]
    omega
  · rw [dy h.lip]
    exact dvd_mul_of_dvd_right u _
  rw [load_step h.lip,w,pow_succ']
  omega

theorem Shield.lift (lip:Lip p z) (q:Quiet p (a+1) z) (hx:x<p^(a+1))
    (g:Shield p a d (Torus.Tree.cut p (a+1) z) x r) : Shield p a (d+1) z x r := by
  obtain ⟨nr,v,y,hy,u,w⟩ := g
  refine ⟨nr,?_,y,hy,?_,?_⟩
  · rwa [shift_load lip q _ _ hx]
  · rw [cut_diff lip q hx hy,pow_succ']
    exact mul_dvd_mul_left _ u
  rwa [shift_load lip q _ _ hy]

#print axioms Shield.branch
#print axioms Shield.lift
end Torus.Pencil
