import TorusFiveSlackScale
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}

theorem match_swap (lip:Lip p z) (u:(p:ℤ)^d ∣ child z i y-child z i x) (r l:F) (v:ℕ) :
    matchAt p d 0 r ((put l v:ℤ)-put i x) (z (put l v)-z (put i x)) ↔
    matchAt p d 0 r ((put l v:ℤ)-put i y) (z (put l v)-z (put i y)) := by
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
  exact cmp l v

theorem swap_pair {X Z:ℤ} (d:ℕ) (r:F) :
    matchAt p d 0 r (-X) (-Z) ↔ matchAt p d 0 r X Z := by
  rw [matchAt,matchAt,mul_neg]
  exact ⟨fun h=>by simpa using h.neg,fun h=>h.neg⟩

theorem active_cross (hz:Lip p z) (u:∀l:F,Quiet p a (child z l)) (i r:F) (x:ℕ)
    (lt:cross a 1 r z i x<p^a) : cross a 1 r z i x=0 := by
  apply sum_eq_zero
  intro l hl
  by_contra v
  obtain ⟨y,hy,h⟩:=exists_ne_zero_of_sum_ne_zero v
  split at h
  next e=>
    obtain ⟨ne,g⟩:=e
    have H (t:ℕ) (ht:t∈range (p^a)) : matchAt p 1 0 r ((put l t:ℤ)-put i x)
        (z (put l t)-z (put i x)) := by
      have m (b:ℕ) : matchAt p 1 0 r ((put l b:ℤ)-put i x) (z (put l b)-z (put i x)) ↔
          matchAt p 1 0 r ((put i x:ℤ)-put l b) (z (put i x)-z (put l b)) := by
        rw [←neg_sub (put i x:ℤ),←neg_sub (z (put i x)),swap_pair]
      have d:=(u l).deep (Lip.sub hz l) (mem_range.mp hy) (mem_range.mp ht) (k:=0) (by simp)
      exact (m t).mpr ((match_swap hz d r i x).mp ((m y).mp g))
    apply lt.not_ge
    rw [cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) hl)
    rw [sum_congr rfl (g:=fun _=>1) (fun t ht=>ite_eq_left ⟨ne,H t ht⟩)]
    simp
  contradiction

#print axioms active_cross

end Torus.Pencil
