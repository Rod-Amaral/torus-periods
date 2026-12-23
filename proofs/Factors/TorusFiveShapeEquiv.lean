import TorusFiveShapeJoin
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

variable (P:Layer (a+3))

def Layer.residue (i:ZMod 2) : Fin 4 := ⟨(P.z (put i 0)%4).toNat,by omega⟩

def Layer.signs : Sign := by
  refine ⟨P.residue,?_⟩
  have g:=P.ok.alternate (one_ne_zero:(1:ZMod 2)≠0) 0 0
  unfold residue
  simp only
  omega

theorem Layer.truncate (i:ZMod 2) (x:ℕ) :
    nextGraph 2 (a+2) P.z i x = P.z (put i (x%2^(a+2))) / 4 := by
  simp only [nextGraph,Torus.Tree.cut,child,Nat.cast_ofNat]
  omega

def Layer.branch (i:ZMod 2) : Layer (a+2) := by
  refine ⟨nextGraph 2 (a+2) P.z i,?_,?_,P.ok.descend_binary i⟩
  · intro x
    simp [P.truncate]
  intro x
  have b:=P.lim (put i (x%2^(a+2)))
  rw [P.truncate]
  rw [show 2*(a+3)-2=2+(2*(a+2)-2) by omega,pow_add (2:ℤ) 2 (2*(a+2)-2)] at b
  norm_num at b ⊢
  omega

theorem Layer.join : combine P.signs P.branch (by omega)=P := by
  apply Layer.ext
  intro x
  rw [←P.rep x,← (combine P.signs P.branch (by omega)).rep x]
  have bd:=Nat.mod_lt x (by positivity:0<2^(a+3))
  obtain ⟨i,y,hy,e⟩:=breakdown bd
  rw [e]
  change mix P.signs P.branch (put i y)=_
  rw [mix_read]
  have g:=P.ok.descend_diff i (by positivity:0<2^(a+2)) hy
  rw [P.truncate,P.truncate,Nat.mod_eq_of_lt hy,Nat.zero_mod] at g
  change ((P.z (put i 0)%4).toNat:ℤ)+4*nextGraph 2 (a+2) P.z i y=_
  rw [P.truncate,Nat.mod_eq_of_lt hy]
  omega

theorem combine_inj (ha:0<a) {v w:Sign} {f g:ZMod 2→Layer a}
    (h:combine v f ha=combine w g ha) : v=w ∧ f=g := by
  have r (i:ZMod 2) (x:ℕ) : (v.val i).val+4*(f i).z x=(w.val i).val+4*(g i).z x := by
    have e:mix v f (put i x)=mix w g (put i x):=congrArg (fun Q => Q.z (put i x)) h
    rwa [mix_read,mix_read] at e
  constructor
  · apply Subtype.ext
    funext i
    apply Fin.ext
    have := r i 0
    omega
  funext i
  apply Layer.ext
  intro x
  have := r i x
  omega

def branchEquiv (a:ℕ) : Sign × (ZMod 2→Layer (a+2)) ≃ Layer (a+3) where
  toFun p := combine p.1 p.2 (by omega)
  invFun P := ⟨P.signs,P.branch⟩
  left_inv p := by
    obtain ⟨r,s⟩:=combine_inj (by omega:0<a+2) (combine p.1 p.2 (by omega)).join
    exact Prod.ext r s
  right_inv P := P.join

#print axioms Layer.join
#print axioms branchEquiv
end Torus.Dyadic
