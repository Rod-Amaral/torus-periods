import TorusFiveArborApply
import TorusFiveArborCheckA0
import TorusFiveArborCheckA4
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Level.report (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=x) (Y:loss z C (augment p 2 u) 2=x)
    {Q:Map'→Prop} (V:verifies x Q) (J:invariant Q):
    Q (Plate z C p u):=by
  apply V.apply J (H.clear g P X Y)
  intro h
  have E:scene (design z p) u h=1:=by
    obtain ⟨A,D,E⟩:=ones P h
    rw [scene,A,D,E];rfl
  rw [←E]
  exact H.chartAt h u (by omega)

theorem Level.heavy (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=0) (Y:loss z C (augment p 2 u) 2=0):
    target0 (Plate z C p u):=H.report g P X Y check0 invar0

theorem Level.paired (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=4) (Y:loss z C (augment p 2 u) 2=4):
    target4 (Plate z C p u):=H.report g P X Y check4 invar4

#print axioms Level.heavy
#print axioms Level.paired

end Torus.Pencil.Fuse.Arbor
