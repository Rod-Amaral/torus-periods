import TorusFiveArborGlobeCross
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide

theorem credit_valid (L:Lip 3 z) (E:Account 3 3 b 2 z C)
    (X:x<81) (W:(d,r)∈Torus.Tree.Allowed 3 (b+2+1)):
    load 4 d r (pad z) x≤credit C x d r ∧ credit C x d r≤27:=by
  obtain ⟨i,x,Y,rfl⟩:=breakdown (p:=3) (a:=3) X
  obtain ⟨D,N⟩:=allowed_iff.mp W
  rw [load_step (pad_lip L)]
  by_cases J:d<2
  · have R:r≠0:=N.resolve_right (by omega)
    rw [sub_early L J R Y,mul_zero,add_zero]
    refine ⟨cross_early _ _ _ _ J R,?_⟩
    rw [credit_early C J]
    split <;> decide
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt J)
  rw [add_comm 2 s,cross_late,sub_shift L,credit,put_div,zero_add]
  obtain ⟨U,V⟩:=E.valid Y (d:=s) (r:=r)
    (allowed_iff.mpr ⟨by omega,N.imp_right (by omega)⟩)
  omega

theorem signs (b:ℕ) (g:ℕ→F→ℕ):
    (∑w∈Torus.Tree.Allowed 3 (b+1),g w.1 w.2)=g b 0+∑d∈range (b+1),(g d 1+g d 2):=by
  have E:Torus.Tree.Allowed 3 (b+1) = insert (b,0) (range (b+1) ×ˢ ({1,2}:Finset F)):=by
    ext ⟨s,t⟩
    rw [allowed_iff,mem_insert,mem_product,mem_range,Prod.mk.injEq]
    have V : t≠0 ↔ t∈({1,2}:Finset F) := (by decide : ∀u:F,u≠0 ↔ u∈({1,2}:Finset F)) t
    rw [←V]
    by_cases hr:t=0 <;> simp [hr]
    omega
  rw [E,sum_insert (by simp [show (0:F)≠2 by decide]),sum_product]
  simp_rw [sum_pair (by decide:(1:F)≠2)]

theorem padding (L:Lip 3 z) (E:Account 3 3 b 2 z C):
    Window.Plan (pad z) (b+2) (credit C):=by
  refine ⟨fun D=>local_credit E D,by intro x X d r W;exact credit_valid L E X W,?_⟩
  intro x X
  have K:=E.total (x:=x/3) (by omega)
  rw [signs] at K ⊢
  rw [show b+2+1=b+1+1+1 by omega,sum_range_succ',sum_range_succ']
  simp only [credit,ite_true,ite_eq_right (by decide:(2:F)≠1),←mul_add,←mul_sum]
  omega

end Torus.Pencil.Arbor.Depth.Globe
