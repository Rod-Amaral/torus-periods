import TorusFiveStackSlice
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


theorem Uniform.flip (h:Uniform (a*c*p) (b*d*p^2) f) :
    Uniform (c*a*p) (d*b*p^2) f := by rwa [mul_comm c a,mul_comm d b]

theorem Uniform.restrict (h:Uniform (a*c*p) (b*d*p^2) f)
    (co:(a*b).Coprime (c*d)) (cp:(c*d).Coprime (p*p^2))
    (ha:0<a) (hc:0<c) (hp:0<p) (s:Rigid a b p) (t:ZMod c) :
    Rule a b p (fun i:portion f t => f i.val) := by
  rw [mul_right_comm a c p,mul_right_comm b d (p^2)] at h
  have cop: (a*p*(b*p^2)).Coprime (c*d) := by
    rw [mul_mul_mul_comm]
    exact co.mul_left cp.symm
  exact s (h.slice cop (Nat.mul_pos ha hp) hc t)

theorem Uniform.local_stable (h:Uniform (a*c*p) (b*d*p^2) f)
    (co:(a*b).Coprime (c*d)) (cp:(c*d).Coprime (p*p^2))
    (ha:0<a) (hc:0<c) (hp:0<p) (s:Rigid a b p) (i j:I)
    (x:(f i).1 ≡ (f j).1 [ZMOD (a*c:ℕ)]) (e:low p (f i)=low p (f j)) :
    (f i).2 ≡ (f j).2 [ZMOD b] ∧ (col p (f i)=col p (f j) → i=j) := by
  rw [Nat.cast_mul] at x
  let t:=col c (f j)
  let u:portion f t:=⟨i,part.mpr ((ZMod.intCast_eq_intCast_iff _ _ c).mpr (x.of_mul_left _))⟩
  let v:portion f t:=⟨j,part.mpr rfl⟩
  have r:=h.restrict co cp ha hc hp s t
  exact ⟨(r.stable u v (x.of_mul_right _) e).2,fun g =>
    congrArg Subtype.val (r.unique u v (x.of_mul_right _) e g)⟩

theorem Rigid.mul (s:Rigid a b p) (t:Rigid c d p) (ha:0<a) (hc:0<c) (hp:0<p)
    (co:(a*b).Coprime (c*d)) (ap:(a*b).Coprime (p*p^2)) (cp:(c*d).Coprime (p*p^2)) :
    Rigid (a*c) (b*d) p := by
  intro I _ f h
  constructor
  · intro i r
    let x:=col c (f i)
    let u:portion f x:=⟨i,part.mpr rfl⟩
    obtain ⟨k,y,z,w⟩:=(h.restrict co cp ha hc hp s x).copy u r
    exact ⟨k.val,merge (co.of_dvd (dvd_mul_right a b) (dvd_mul_right c d)) y
      ((ZMod.intCast_eq_intCast_iff _ _ c).mp (part.mp k.property)),z,w⟩
  · intro i j x e
    have r := (h.local_stable co cp ha hc hp s i j x e).1
    rw [mul_comm a c] at x
    have u := (h.flip.local_stable co.symm ap hc ha hp t i j x e).1
    rw [mul_comm c a] at x
    exact ⟨x,merge (co.of_dvd (dvd_mul_left b a) (dvd_mul_left d c)) r u⟩
  exact fun i j x e => (h.local_stable co cp ha hc hp s i j x e).2

#print axioms Rigid.mul
end Torus.Stack
