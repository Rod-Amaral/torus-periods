import TorusFiveSpinArray
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

variable {Q:ZMod c→ZMod p→I}

def twin (x y:ZMod p) (e:Bool) := if e then y else x

theorem ArrayOn.uniform [NeZero c] (t:ArrayOn c p G Q) (h:Uniform (c*p) (c^k*p^2) G)
    (cp:(c*c^k).Coprime (p*p^2)) (ne:x≠y) :
    Uniform c (c^k) (fun u:Bool×ZMod c=>G (Q u.2 (twin x y u.1))) := by
  let R (u:Bool×ZMod c):=Q u.2 (twin x y u.1)
  have D:Function.Injective R:=by
    rintro ⟨e,u⟩ ⟨f,v⟩ eq
    change Q u (twin x y e)=Q v (twin x y f) at eq
    have l:=(t.left u (twin x y e)).symm.trans ((congrArg (fun i=>col c (G i)) eq).trans
      (t.left v (twin x y f)))
    have r:=(t.right u (twin x y e)).symm.trans ((congrArg (fun i=>col p (G i)) eq).trans
      (t.right v (twin x y f)))
    cases e <;> cases f <;> simp_all [twin]
  refine ⟨by simp [Fintype.card_prod,ZMod.card],?_⟩
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨d,w⟩ ab ad bd L
  apply h.2 _ _ _ (D.ne ab) (D.ne ad) (D.ne bd)
  apply (Torus.split cp _ _ _).mpr
  unfold R
  refine ⟨L,Chord.lift (t.mark _ _ _ _) (t.mark _ _ _ _) ?_⟩
  rw [t.right,t.right,t.right,t.top v u,t.top w u]
  cases a <;> cases b <;> cases d <;> simp [twin,det] <;> ring

#print axioms ArrayOn.uniform

end
end Torus.Mirror.Spin
