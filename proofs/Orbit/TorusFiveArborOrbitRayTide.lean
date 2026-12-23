import TorusFiveArborOrbitRayRivuletTriple
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


def size (q:ℕ):ℤ:=q+1

def dot (u v:Pt q→ℤ):ℤ:=∑p,u p*v p
def norm (u:Pt q→ℤ):ℤ:=dot u u
def corr (u:Pt q→ℤ) (g:G q):ℤ:=∑p,u (act g p)*u p
def cross (u:Pt q→ℤ) (p r:Pt q):ℤ:=∑g:G q,u (act g p)*u (act g r)

theorem sz (q:ℕ) [Fact q.Prime]:(Fintype.card (Pt q):ℤ)=size q:=by
  simp [Pt,size,ZMod.card]

theorem dot_cauchy (u v:Pt q→ℤ):(dot u v)^2≤norm u*norm v:=by
  simpa only [dot,norm,sq] using sum_mul_sq_le_sq_mul_sq univ u v

theorem action (g:G q) (u:Pt q→ℤ):∑p,u (act g p)=∑p,u p:=
  Equiv.sum_comp g.1 u

theorem translate (g:G q) (f:G q→ℤ):∑h,f (h*g)=∑h,f h:=
  Equiv.sum_comp (Equiv.mulRight g) f

theorem cross_act (u:Pt q→ℤ) (f:G q) (p r:Pt q):
    cross u (act f p) (act f r)=cross u p r:=by
  simpa only [cross,act_mul] using translate f (fun g=>u (act g p)*u (act g r))

theorem cross_diag (u:Pt q→ℤ) (p r:Pt q):cross u p p=cross u r r:=by
  obtain ⟨f,F₁⟩:=reaches p
  obtain ⟨g,G₁⟩:=reaches r
  have E:=cross_act u f p p
  have D:=cross_act u g r r
  rw [F₁] at E
  rw [G₁] at D
  exact E.symm.trans D

theorem cross_off (u:Pt q→ℤ) {z:Pt q} (A:p≠r) (B:s≠z):
    cross u p r=cross u s z:=by
  obtain ⟨g,I,J⟩:=ordered A B
  exact (cross_act u g p r).symm.trans (by rw [I,J])

theorem scale_diag (u:Pt q→ℤ) (p:Pt q):
    size q*cross u p p=Fintype.card (G q)*norm u:=by
  have E:∑r:Pt q,cross u r r=size q*cross u p p:=by
    rw [sum_congr rfl (g:=fun _=>cross u p p) (fun r _=>cross_diag u r p)]
    rw [sum_const,card_univ,nsmul_eq_mul,sz]
  rw [←E]
  unfold cross
  rw [sum_comm]
  change ∑g:G q,∑r:Pt q,u (act g r)*u (act g r)=_
  have V (g:G q):∑r,u (act g r)*u (act g r)=norm u:=action g (fun z=>u z*u z)
  simp_rw [V]
  rw [sum_const,card_univ,nsmul_eq_mul]

end
end Torus.Duplex.Ridge.Tide
