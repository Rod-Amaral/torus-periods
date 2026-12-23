import TorusFiveArborGlobeTest
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}

def Large (k:ℕ):Prop := k=222 ∨ k=122 ∨ k=233

theorem properties : ∀s:Fin 24,
    (s.val<18→∃u:F,5≤points (saved s u)) ∧
    (∀u:F,5≤points (saved s u)→Large (saved s u)) ∧
    (∀u:F,points (saved s u)+points (saved s (u+1))+points (saved s (u+2))=9) ∧
    (∀u:F,points (saved s u)+points (saved s (u-1))+points (saved s (u-2))=9):=by
  unfold Large
  decide +kernel

theorem eighteen (s:F→Fin 24) (D:M=fun i=>saved (s i)) (i u:F):
    beam (loadMap M) i u 0+beam (loadMap M) i u 1+beam (loadMap M) i u 2=18:=by
  subst M
  simp only [beam,loadMap,add_zero,sub_zero]
  have J:=(properties (s (i+1))).2.2.1 u
  have K:=(properties (s (i-1))).2.2.2 u
  omega

theorem large_ask (W:Large k) (U:x≤3) (V:y≤3):
    7≤x+y+ask k x y ∧
    (x≤2 → y≤2 → (7≤ask k x y ∨ 9≤x+y+ask k x y)):=by
  have H:∀x y:Fin 4,∀k∈([222,122,233]:List ℕ),
      7≤x.val+y.val+ask k x.val y.val ∧
      (x.val≤2 → y.val≤2 → (7≤ask k x.val y.val ∨ 9≤x.val+y.val+ask k x.val y.val)):=by
    decide +kernel
  exact H ⟨x,by omega⟩ ⟨y,by omega⟩ k (by simpa [Large] using W)

theorem medium_ask (U:x≤2) (V:y≤2):6≤ask 112 x y ∨ 7≤x+y+ask 112 x y:=by
  have H:∀x y:Fin 3,6≤ask 112 x.val y.val ∨ 7≤x.val+y.val+ask 112 x.val y.val:=by
    decide +kernel
  exact H ⟨x,by omega⟩ ⟨y,by omega⟩

theorem scalar (high:Bool) (L:if high then k=112 else Large k)
    (J:a+x+y=18) (D:x≤p) (E:y≤q) (U:p≤9) (V:q≤9) (R:0<x) (S:0<y)
    (K:12≤X+Y) (F₁:X+Y+p+q+a+3*ask k (slack p x) (slack q y)≤54)
    (T:if high then X+Y=18 else 15≤X+Y ∨ a+3*ask k (slack p x) (slack q y)≤27):
    a+p+q≤18 ∨ (high=false ∧ a≤6 ∧ a+p+q≤21):=by
  unfold slack at *
  cases high <;> simp only [Bool.false_eq_true,ite_false,ite_true] at L T
  · have H:=(large_ask L (by omega:(p-x)/3≤3) (by omega:(q-y)/3≤3)).2 (by omega) (by omega)
    simp only [true_and]
    omega
  subst k
  have H:=medium_ask (by omega:(p-x)/3≤2) (by omega:(q-y)/3≤2)
  omega

end Torus.Pencil.Arbor.Depth.Globe
