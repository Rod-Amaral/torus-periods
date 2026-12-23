import TorusFiveGainStrip
import TorusFiveHoleFinal
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

def Crowded (p a s:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∀ x<p^(a+1), ∀ r:ZMod p,r≠0 →
    ∃ y<p^(a+1), (p:ℤ)^s ∣ z y-z x ∧ load (a+1) s r z y=p^a

theorem CanCut.crowded (odd:2<p) (ha:0<a) (cut:CanCut p a s z)
    (h:Feasible p (a+1) (2*(a+1)+1+s) z) : Crowded p a s z := by
  obtain ⟨w,_,v⟩ := cut.strip h
  have g : ¬CanCut p a (s+1) z := by
    intro all
    have := Room.price ha h all
    have := odd_index (by omega : 1<a+1) odd
    omega
  intro x hx r nr
  obtain ⟨y,hy,full⟩ := cut.next g h nr
  exact ⟨y,hy,⟨_,v _ hx _ hy⟩,full⟩

theorem Crowded.up (h:Feasible p (a+2) n z) (all:∀ i:F,Crowded p a s (child z i)) :
    Crowded p (a+1) s z := by
  intro u hu r nr
  obtain ⟨i,x,hx,rfl⟩ := breakdown hu
  obtain ⟨y,hy,v,g⟩ := all i _ hx r nr
  refine ⟨put i y,put_lt i hy,?_,?_⟩
  · rw [dy h.lip];exact dvd_mul_of_dvd_right v _
  refine le_antisymm (load_any h.free (put_lt i hy) nr) ?_
  rw [load_step h.lip,g,pow_succ']
  omega

theorem Crowded.extra (h:Feasible p (a+2) n z) (all:Crowded p a s (child z i))
    (li:l≠i) (hx:x<p^(a+1)) (hy:y<p^(a+1))
    (same:(p:ℤ)^s ∣ z (put l y)-z (put i x)) :
    (p:ℤ)^(s+1) ∣ z (put l y)-z (put i x) := by
  obtain ⟨c,e⟩ := same
  rw [e,pow_succ]
  apply mul_dvd_mul_left
  rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
  by_contra nz
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nz (sub_ne_zero.mpr li)
  obtain ⟨v,hv,same,full⟩ := all x hx r nr
  have g := load_any (d:=s) h.free (put_lt i hv) nr
  rw [load_step h.lip,full,pow_succ',←identical_cross h.lip same] at g
  apply no_match li hy (show cross (a+1) s r z i x=0 by omega)
  rw [matchAt,e,show 0+1+s=s+1 by omega,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms CanCut.crowded
#print axioms Crowded.extra
end Torus.Pencil
