import TorusFiveArborOrbitRayDawnExtract
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q


abbrev Pt (q:ℕ):=Option (ZMod q)
abbrev Perm (q:ℕ):=Equiv.Perm (Pt q)

def top :Pt q→F
  | none=>1
  | some x=>x

def bot :Pt q→F
  | none=>0
  | some _=>1

def carries (g:Perm q) (a b c d:F):Prop:=
  ∀p:Pt q,∃s:F,s≠0 ∧
    a*top p+b*bot p=s*top (g p) ∧ c*top p+d*bot p=s*bot (g p)

def valid (g:Perm q):Prop:=
  ∃a b c d:F,a*d≠b*c ∧ carries g a b c d

variable {g f:Perm q} {a b c e:ZMod q}

theorem carries.eq (H:carries g a b c e) (p:Pt q):
    (a*top p+b*bot p)*bot (g p)=(c*top p+e*bot p)*top (g p):=by
  obtain ⟨s,_,L,R⟩:=H p
  rw [L,R]
  ring

theorem valid.one : valid (1:Perm q):=by
  refine ⟨1,0,0,1,by simp,?_⟩
  intro p
  exact ⟨1,one_ne_zero,by simp,by simp⟩

theorem valid.mul (L:valid g) (R:valid f):valid (g*f):=by
  obtain ⟨a,b,c,d,A,C⟩:=L
  obtain ⟨u,v,w,x,U,V⟩:=R
  refine ⟨a*u+b*w,a*v+b*x,c*u+d*w,c*v+d*x,?_,?_⟩
  · have H:=mul_ne_zero (sub_ne_zero.mpr A) (sub_ne_zero.mpr U)
    apply sub_ne_zero.mp
    convert H using 1
    ring
  intro p
  obtain ⟨s,S,J,K⟩:=V p
  obtain ⟨t,T,M,N⟩:=C (f p)
  refine ⟨s*t,mul_ne_zero S T,?_,?_⟩
  · change _=s*t*top (g (f p))
    linear_combination a*J+b*K+s*M
  change _=s*t*bot (g (f p))
  linear_combination c*J+d*K+s*N

theorem valid.inv (L:valid g):valid g⁻¹:=by
  obtain ⟨a,b,c,d,A,C⟩:=L
  refine ⟨d,-b,-c,a,by simpa [mul_comm d a] using A,?_⟩
  intro p
  obtain ⟨s,S,J,K⟩:=C (g⁻¹ p)
  rw [show g (g⁻¹ p)=p from g.apply_symm_apply p] at J K
  refine ⟨(a*d-b*c)/s,div_ne_zero (sub_ne_zero.mpr A) S,?_,?_⟩
  · field_simp
    linear_combination -d*J+b*K
  field_simp
  linear_combination c*J-a*K

def pgroup (q:ℕ) [Fact q.Prime]:Subgroup (Perm q) where
  carrier:={g|valid g}
  one_mem':=valid.one
  mul_mem':=fun L R=>valid.mul L R
  inv_mem':=fun H=>valid.inv H

abbrev G (q:ℕ) [Fact q.Prime]:=↥(pgroup q)

end
end Torus.Duplex.Ridge.Rivulet
