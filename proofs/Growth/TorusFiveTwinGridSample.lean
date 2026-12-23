import TorusFiveTwinGridRays
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
noncomputable section

abbrev shrink (v : Point) : Point := (v.1,v.2/2)

theorem compress {α : Type} (f : α → Point) (h : Cap 16 32 f)
    (all : ∀ i j, ((f i).2:F) = ((f j).2:F)) : Cap 16 16 (fun i => shrink (f i)) := by
  intro i j k ij ik jk line
  apply h i j k ij ik jk
  obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
  have move {v : α} {c : ℤ} (he : (f v).2/2 - (f i).2/2 ≡ c*u [ZMOD (16:ℕ)]) :
      (f v).2-(f i).2 ≡ c*(2*u) [ZMOD (32:ℕ)] := by
    have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
      have d := Int.emod_add_mul_ediv (f v).2 2
      have e : (f v).2 ≡ (f i).2 [ZMOD (2:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (all v i)
      rw [show (f v).2%2 = (f i).2%2 from e] at d
      linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
    rw [eq,mul_left_comm]
    exact he.mul_left' (c:=2)
  exact ⟨a,b,t,2*u,ax,move ay,bx,move by'⟩


def lift (b:F) (z:V):V:=(z.1,2*z.2+b.val)

theorem lift_xy (p:Point) : xy 16 p=lift (p.2:F) (xy 16 (shrink p)):=by
  refine Prod.ext rfl ?_
  change (p.2:H)=2*((p.2/2:ℤ):H)+((p.2:F).val:H)
  have e:(p.2:F).val=(p.2%2).toNat:=by
    have V:(((p.2:F).val):ℤ)=p.2%2:=ZMod.val_intCast p.2
    omega
  have E:p.2=2*(p.2/2)+↑(p.2%2).toNat:=by omega
  rw [e]
  exact_mod_cast congrArg (fun x:ℤ=>(x:H)) E

theorem oned (v:V) (b:F) : digit 1 (lift b v)=((digit 1 v).1,b):=
  (by decide +kernel:∀v:V,∀b:F,digit 1 (lift b v)=((digit 1 v).1,b)) v b
theorem twod (v:V) (b:F) : digit 2 (lift b v)=((digit 2 v).1,(digit 1 v).2):=
  (by decide +kernel:∀v:V,∀b:F,digit 2 (lift b v)=((digit 2 v).1,(digit 1 v).2)) v b
theorem threed (v:V) (b:F) : (digit 4 (lift b v)).2=(digit 2 v).2:=
  (by decide +kernel:∀v:V,∀b:F,(digit 4 (lift b v)).2=(digit 2 v).2) v b

structure Sample where
  point : J→Point
  cap : Cap 16 32 point

variable (A:Sample) (c:F)

def Sample.tag (i:J):F:=(A.point i).2
def Sample.low (c:F) := univ.filter (fun i=>A.tag i=c)
def Sample.len (c:F) := (A.low c).card
def Sample.pick (c:F) (j:Fin (A.len c)) : J:=((A.low c).equivFin.symm j).val
def Sample.reduced (c:F) (j:Fin (A.len c)) := shrink (A.point (A.pick c j))

theorem Sample.injective (c:F) : Function.Injective (A.pick c):=by
  intro i j e
  exact (A.low c).equivFin.symm.injective (Subtype.ext e)
theorem Sample.tag_pick (j:Fin (A.len c)) : A.tag (A.pick c j)=c:=
  (mem_filter.mp ((A.low c).equivFin.symm j).property).2
theorem Sample.onto (i:J) (h:A.tag i=c) : ∃j,A.pick c j=i:=by
  let t:(A.low c):=⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨(A.low c).equivFin t,congrArg Subtype.val ((A.low c).equivFin.symm_apply_apply t)⟩

theorem Sample.small : Cap 16 16 (A.reduced c):=by
  apply compress (fun j=>A.point (A.pick c j))
  · exact fun _ _ _ a b d=>A.cap _ _ _ ((A.injective c).ne a)
      ((A.injective c).ne b) ((A.injective c).ne d)
  intro i j;exact (A.tag_pick c i).trans (A.tag_pick c j).symm

theorem Sample.max : A.len c ≤ 14:=
  (le_tau (by decide) ⟨_,A.small c⟩).trans upper16

theorem Sample.sum : A.len 0+A.len 1=19:=by
  have e:=card_filter_add_card_filter_not (s:=univ) (fun i=>A.tag i=0)
  have q:∀a:F,a≠0↔a=1:=by decide
  simp only [q,card_univ,Fintype.card_fin,J] at e
  exact e

theorem Sample.min : 5≤A.len c:=by
  have h:=A.sum
  have p:=A.max 0
  have q:=A.max 1
  rcases (by decide:∀a:F,a=0∨a=1) c with rfl|rfl <;> omega

#print axioms Sample.min
end

end Torus.Weave
