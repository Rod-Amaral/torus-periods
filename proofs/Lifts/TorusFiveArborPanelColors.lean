import TorusFiveArborPanelCrowd
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}
def cells (t:ℕ) (z:ℕ→ℤ) (a i:ZMod p) := univ.filter (fun x=>face t z i x=a)

def Common (t:ℕ) (z:ℕ→ℤ) (a:ZMod p) := ∀i, (cells t z a i).Nonempty

theorem Window.uniform (G:Window p n t z) (W:Common t z b) (A:a≠b)
    (X:x∈cells t z a i) (Y:y∈cells t z a i) :
    face (t+1) z i y = face (t+1) z i x := by
  by_contra D
  have N:=ne_of_apply_ne _ D
  let r:=slope (face (t+1) z i) x y
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr D) (sub_ne_zero.mpr N)
  let j:ZMod p:=i+(b-a)/r
  have J:j≠i:=by simpa only [j,ne_eq,add_eq_left] using div_ne_zero (sub_ne_zero.mpr A.symm) R
  obtain ⟨w,K⟩:=W j
  have F:Hits t (entry z j w-entry z i x) (r*(j-i)):=by
    apply (G.common _ _ _ _).along
    rw [(mem_filter.mp K).2,(mem_filter.mp X).2,show j-i=(b-a)/r by simp [j],
      mul_div_cancel₀ _ R]
  apply exclusive G.good R J N F
  have E:face t z i y=face t z i x:=(mem_filter.mp Y).2.trans (mem_filter.mp X).2.symm
  rw [show r*(y-x)=face (t+1) z i y-face (t+1) z i x from
    div_mul_cancel₀ _ (sub_ne_zero.mpr N)]
  exact ((G.common _ _ _ _).succ E).hits

theorem Window.popular (G:Window p n t z) (V:Common t z a) (W:Common t z b) (A:a≠b)
    (Y:∀j∈T,p<2*(cells t z a j).card) : 2*T.card<p := by
  choose x X using V
  have P:Bundle t z a (fun i=>face (t+1) z i (x i)) (cells t z a):=
    ⟨fun _ _ K=>(mem_filter.mp K).2, fun _ _ K=>G.uniform W A (X _) K⟩
  exact heavy_bound G P (fun i=>⟨x i,X i⟩) Y

end Torus.Chain.Panel
