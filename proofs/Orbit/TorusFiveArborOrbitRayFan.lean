import TorusFiveArborOrbitRayOmit
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


def spokes (c:Fin 3) (x:Fin 2):Point:=(x.val+1,c.val*(x.val+1))

theorem spokes_inj : ∀u:Fin 3,∀x y:Fin 2,((spokes u x).1:F)=((spokes u y).1:F)→x=y:=by
  decide +kernel

theorem spokes_sep : ∀u v:Fin 3,∀x y z:Fin 2,x≠y→u≠v→
    det (xy 3 (spokes u x)) (xy 3 (spokes u y)) (xy 3 (spokes v z))≠0:=by
  decide +kernel

theorem spokes_gap : ∀u:Fin 3,∀x y:Fin 2,x≠y→
    det (xy 3 (spokes u x)) (xy 3 (spokes u y)) (xy 3 (0,1))≠0:=by
  decide +kernel

theorem fan (T:3≤t):Form 0 t (t+3):=by
  let G:(Fin 3 × Fin 2) ⊕ Fin (t-3)→Point:=Sum.elim (fun i=>spokes i.1 i.2) (fun _=>(0,1))
  let W:(Fin 3 × Fin 2) ⊕ Fin (t-3)→Fin 3 ⊕ Fin (t-3):=Sum.map Prod.fst id
  apply form G W (by simp;omega) (by simp [Nat.add_sub_of_le T])
  · rintro (⟨u,x⟩|i) (⟨v,y⟩|j) E Q <;>simp [W] at E
    · subst v;rw [spokes_inj u x y Q]
    exact congrArg Sum.inr E
  rintro (⟨u,x⟩|i) (⟨v,y⟩|j) a ij il jl E H <;>simp [W] at E
  · subst v
    have X:x≠y:=fun R=>ij (by rw [R])
    have L:=(plane_det Nat.prime_three _ _ _).mp H
    rcases a with ⟨k,z⟩|l
    · have R:u≠k:=by rintro rfl;simp at il jl;omega
      exact spokes_sep _ _ _ _ _ X R L
    exact spokes_gap _ _ _ X L
  exact ij (congrArg Sum.inr E)

end Torus.Near.Trit
