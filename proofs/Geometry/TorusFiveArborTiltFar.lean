import TorusFiveArborTiltNear
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

noncomputable def digit (p:ℕ) (f:ι→Point) (i:ι):ZMod p:=(f i).2

noncomputable def far (p:ℕ) (f:ι→Point) (V:Finset ι) (i:ι):Finset ι:=
  V.filter fun j=>digit p f j≠digit p f i

theorem different (p:ℕ) (f:ι→Point) (i j:ι):
    digit p f j≠digit p f i ↔ ¬ (p:ℤ) ∣ (f j).2-(f i).2:=by
  simp only [ne_eq,digit, ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,dvd_sub_comm]

theorem farHit (hp:p.Prime) (ha:0<a) (ne:digit p f j≠digit p f i):
    hits (p^a) ((f j).1-(f i).1) ((f j).2-(f i).2)=1:=by
  have E:=gcd_at hp ha (x:=(f j).2-(f i).2) (by simp)
    (by simpa using (different p f i j).mp ne)
  rw [hits_eq (Nat.pow_pos hp.pos),E]
  simp

theorem nearHit (hp:p.Prime) (ha:0<a) (eq:digit p f j=digit p f i)
    (no:¬Apart p a (f i) (f j)):
    p≤hits (p^a) ((f j).1-(f i).1) ((f j).2-(f i).2):=by
  have Z: hits (p^a) ((f j).1-(f i).1) ((f j).2-(f i).2)≠0:=fun v=>no (zeroApart hp v)
  have D:(p:ℤ)∣(f j).2-(f i).2:=not_not.mp (mt (different p f i j).mpr (not_not.mpr eq))
  have G:p ∣ ((f j).2-(f i).2).gcd (p^a:ℕ):=
    Int.dvd_gcd D (Int.ofNat_dvd.mpr (dvd_pow_self _ ha.ne'))
  rw [hits_eq (Nat.pow_pos hp.pos)] at Z ⊢
  split
  next v=>rw [ite_eq_left v] at Z;exact Nat.le_of_dvd (Nat.pos_of_ne_zero Z) G
  next v=>rw [ite_eq_right v] at Z;contradiction

theorem farBound (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V) (hi:i∈V):
    (far p f V i).card+
    (∑j∈(V.erase i) \ far p f V i,hits (p^a) ((f j).1-(f i).1) ((f j).2-(f i).2))≤p^a:=by
  have K:=H.mass (f i).1 (f i).2
  have S:far p f V i⊆V.erase i:=by
    intro j h
    obtain ⟨m,e⟩:=mem_filter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;contradiction,m⟩
  have E:(∑j∈far p f V i,hits (p^a) ((f j).1-(f i).1) ((f j).2-(f i).2))=
      (far p f V i).card:=by
    exact (sum_const_nat (m:=1) (fun j hj=>farHit hp ha (mem_filter.mp hj).2)).trans (mul_one _)
  rw [←sum_erase_add _ _ hi,←sum_sdiff S,E,sub_self,sub_self,hits_self (Nat.pow_pos hp.pos),
    ite_eq_left (dvd_zero _)] at K
  omega

#print axioms farBound

end Near

end Torus.Projection
