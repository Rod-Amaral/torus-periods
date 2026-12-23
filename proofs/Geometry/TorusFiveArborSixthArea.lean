import TorusFiveArborSixthBin
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def room (a b:ℕ):Prop:=a≤26 ∧ b≤26 ∧ (0<a → b≤9) ∧ (9<a → b=0)

theorem Slice.room (D:Slice z r) (li:l≠i) (mi:m≠i) (ml:m≠l) (p:ℤ) (c:T):
    Sixth.room (population z p r i c) (population z p r l c+population z p r m c):=by
  have B:=D.cap p l c
  have C:=D.cap p m c
  have E:=D.joint (p:=p) (c:=c) li.symm ml mi
  have F:=D.joint (p:=p) (c:=c) mi.symm ml.symm li
  exact ⟨D.cap p i c,by omega,D.joint li mi ml,by omega⟩

theorem area {a b c d e f:ℕ} (X:room a d) (Y:room b e) (Z:room c f)
    (A:a+b+c=27):d+e+f≤35:=by
  unfold room at *
  omega

theorem Slice.outside (D:Slice z r) (li:l≠i) (mi:m≠i) (ml:m≠l)
    (A:sizeAt z p i=27):sizeAt z p l+sizeAt z p m≤35:=by
  rw [sizeEq z p r i] at A
  have K:=area (D.room li mi ml p 0) (D.room li mi ml p 1) (D.room li mi ml p 2) A
  rw [sizeEq z p r l,sizeEq z p r m]
  omega

theorem Slice.nine (D:Slice z r) (P:Prefix 3 3 1 (child z i)) (N:s≠0):
    cross 3 1 s z i 0≤9:=by
  have V:=D.few P N
  have K:cross 3 1 s z i 0=cross 1 1 s z i (0:T).val * 3^2:=by
    simpa [mul_comm,put_zero] using scale_cross (p:=3) D.H.lip D.flat (a:=2)
      (i:=i) (j:=(0:T)) (r:=s) (x:=0)
  rw [K] at V ⊢
  omega

#print axioms Slice.outside
#print axioms Slice.nine

end Sixth

end Torus.Pencil.Trio.Reach
