import TorusFiveNextGrid
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


structure Tiles (z:ℕ→ℤ) where
  A:T→T
  B:T→T
  C:T→T
  diff:∀i,B i≠A i
  ca:∀i,C i≠A i
  cb:∀i,C i≠B i
  same:∀i,color z i (B i)=color z i (A i)

def Tiles.m (H:Tiles z) (i:T) := color z i (H.A i)
def Tiles.r (H:Tiles z) (i:T) := color z i (H.C i)

theorem tiles_exist (u:Feasible 3 (a+2) (n+1) z) : Nonempty (Tiles z) := by
  have pick (i:T) : ∃j k m:T,k≠j ∧ m≠j ∧ m≠k ∧ color z i k=color z i j := by
    obtain ⟨j,k,d,e⟩:=(u.restrict i).duplicate (by decide)
    obtain ⟨m,mj,mk,_⟩:=unused d
    exact ⟨j,k,m,d,mj,mk,e⟩
  choose A B C x y w g using pick
  exact ⟨⟨A,B,C,x,y,w,g⟩⟩

theorem Tiles.two (H:Tiles z) (i j:T) : color z i j=H.m i ∨ color z i j=H.r i := by
  have w:=mem_univ j
  rw [three _ _ _ (H.diff i).symm (H.ca i).symm (H.cb i).symm] at w
  simp only [mem_insert,mem_singleton] at w
  rcases w with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inl (H.same _)
  exact .inr rfl

theorem Tiles.inactive (H:Tiles z) (e:H.m i=H.r i) : ¬Active (root 3 (child z i)) := by
  have w (j:T):color z i j=H.r i:=(H.two i j).elim (fun u=>u.trans e) id
  rintro ⟨j,t,d⟩
  exact d ((w j).trans (w t).symm)

theorem Tiles.count (H:Tiles z) (i t:T) : freq z i t=rwgt (H.m i) (H.r i) t := by
  have ab:=(H.diff i).symm
  have ac:=(H.ca i).symm
  have bc:=(H.cb i).symm
  rw [freq,three _ _ _ ab ac bc,sum_insert (by simp [ab,ac]),
    sum_insert (by simp [bc]),sum_singleton,H.same]
  unfold rwgt Tiles.m Tiles.r
  split_ifs <;> decide

theorem Tiles.cross (H:Tiles z) (hz:Lip 3 z) (flat:¬Active (root 3 z)) (i j s:T) :
    cross 1 1 s z i j.val=sight H.m H.r i (color z i j) s := by
  rw [hits hz flat (l:=i+1) (s:=i-1) (by simp) (by simp)
    ((by decide:∀i:T,i-1≠i+1) i),H.count,H.count]
  simp [sight,sub_eq_add_neg]

#print axioms Tiles.cross

end Torus.Pencil.Trio
