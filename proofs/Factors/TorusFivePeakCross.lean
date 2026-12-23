import TorusFivePeakCohort
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i l:ZMod p}

theorem Prefix.mod_put (lip:Lip p z) (b:Prefix p a d (child z i))
    {x v:ℕ} (hx:x<p^a) (hv:v<p^a) :
    z (put i x) ≡ z (put i v) [ZMOD (p:ℤ)^(d+1)] := by
  rw [Int.modEq_iff_dvd,dy lip,pow_succ']
  exact mul_dvd_mul_left _ (b x hx v hv)

theorem Prefix.cross_eq (lip:Lip p z) (b:Prefix p a d (child z i))
    {x v:ℕ} (hx:x<p^a) (hv:v<p^a) (r:F) :
    cross a d r z i x=cross a d r z i v := by
  have cmp (l:F) (y:ℕ) :
      matchAt p d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) ↔
      matchAt p d 0 r ((put l y:ℤ)-put i v) (z (put l y)-z (put i v)) := by
    have e : (put i x:ℤ) ≡ put i v [ZMOD (p:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,put_cast]
    have a1 := Int.ModEq.sub (Int.ModEq.refl (z (put l y))) (b.mod_put lip hx hv)
    have a2 := Int.ModEq.mul_left' (c:=(p:ℤ)^d) (((Int.ModEq.refl (put l y:ℤ)).sub e).mul_left r.val)
    rw [matchAt,matchAt,show 0+1+d=d+1 by omega, mul_assoc,mul_assoc]
    rw [←pow_succ] at a2
    exact ⟨fun h => a1.symm.trans (h.trans a2), fun h => a1.trans (h.trans a2.symm)⟩
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro y _
  simp only [cmp l y]

theorem Feasible.cross_half (ha:0<a)
    (h:Feasible p (a+2) (n+1) z) (tight:n≤heightIndex p (a+1)+d)
    (b:Prefix p (a+1) d (child z i)) (nr:r≠0) :
    2*cross (a+1) d r z i 0≤p^(a+1) :=
  h.external_limit ha tight b nr (fun _ hx =>
    (b.cross_eq h.lip (Nat.pow_pos (prime p).pos) hx r).le)

#print axioms Feasible.cross_half
end Torus.Pencil
